"""Exercise the linked mesh entry and sort assembly with a Darwin ABI caller and fault injection."""
import ctypes as ct
from pathlib import Path
import random
import signal
import subprocess
import sys
import tempfile


def wrapper():
    # Save the caller's own registers, then tag each with a distinct sentinel.
    pairs = [(i, i+1) for i in range(19, 31, 2)]
    lines = ['.text', '.globl _probe_sort', '.p2align 2', '_probe_sort:', 'sub sp, sp, #112']
    for i, (a, b) in enumerate(pairs):
        lines.append(f'stp x{a}, x{b}, [sp, #{16*i}]')
    lines.extend(['mov x8, sp', 'str x8, [sp, #96]'])
    for i in range(19, 30):
        lines.append(f'mov x{i}, #{0x3100+i}')
    lines.extend(['bl _sort', 'ldr x8, [sp, #96]', 'cmp sp, x8', 'b.ne Lprobe_fail'])
    for i in range(19, 30):
        lines.extend([f'mov x8, #{0x3100+i}', f'cmp x{i}, x8', 'b.ne Lprobe_fail'])
    lines.extend(['mov w0, #1', 'b Lprobe_done', 'Lprobe_fail:', 'mov w0, #0', 'Lprobe_done:'])
    for i, (a, b) in enumerate(pairs):
        lines.append(f'ldp x{a}, x{b}, [sp, #{16*i}]')
    lines.extend(['add sp, sp, #112', 'ret', 'Lprobe_null:', 'mov x0, #0', 'ret'])
    return '\n'.join(lines)+'\n'


def assemble(assembly, out, fail=None):
    prefix, body = assembly.split('_sort:', 1)
    body, suffix = body.split('.subsections_via_symbols', 1)
    if fail == 'edges':
        call = 'bl\t_malloc'
        if prefix.count(call) != 1:
            raise ValueError('expected a single edge allocation')
        prefix = prefix.replace(call, 'bl\tLprobe_null')
    elif fail:
        call = 'bl\t_'+fail
        if call not in body:
            raise ValueError('missing allocation call')
        body = body.replace(call, 'bl\tLprobe_null')
    text = prefix+'_sort:'+body+wrapper()+'.subsections_via_symbols'+suffix
    subprocess.run(['clang', '-arch', 'arm64', '-dynamiclib', '-x', 'assembler', '-', '-o', out],
                   input=text, text=True, check=True)


def probe(path):
    fn = ct.CDLL(str(path)).probe_sort
    fn.argtypes = [ct.POINTER(ct.c_uint64), ct.c_size_t]
    fn.restype = ct.c_int
    return fn


def check(fn, values):
    guard = [0xdeadbeef00ff1234, 0x1122334455667788]
    data = (ct.c_uint64 * (len(values)+4))(*guard, *values, *guard)
    start = ct.cast(ct.byref(data, 16), ct.POINTER(ct.c_uint64))
    if fn(start, len(values)) != 1 or list(data) != guard+sorted(values)+guard:
        raise AssertionError(f'ABI, guard or result mismatch at length {len(values)}')


def mesh_entry(path):
    fn = ct.CDLL(str(path)).rattle_entry
    fn.argtypes = [ct.c_void_p, ct.c_size_t, ct.c_uint32]
    fn.restype = ct.c_bool
    return fn


def check_mesh(path):
    fn = mesh_entry(path)
    if not fn(None, 0, 0):
        raise AssertionError('empty slice rejected')
    tetra = [0, 1, 2, 0, 3, 1, 1, 3, 2, 2, 3, 0]
    for offset in (0, 4):
        data = (ct.c_uint64 * 8)()
        addr = ct.addressof(data) + 8 + offset
        (ct.c_uint32 * 12).from_address(addr)[:] = tetra
        before = bytes(data)
        if not fn(addr, 4, 4) or fn(addr, 4, 3) or bytes(data) != before:
            raise AssertionError(('triangle layout or vertex count', offset))
    for mode in ('null', 'oversized'):
        result = subprocess.run([sys.executable, __file__, path, mode])
        if result.returncode != -signal.SIGTRAP:
            raise AssertionError((mode, result.returncode))
    print('mesh slice alignment, bounds, empty slice and both entry traps passed')


def run(path, work):
    check_mesh(path)
    asm = Path(str(path)+'.s').read_text()
    edge_fault = work/'edge_fault.dylib'
    assemble(asm, edge_fault, 'edges')
    for mode in ('empty', 'valid', 'range'):
        result = subprocess.run([sys.executable, __file__, edge_fault, mode])
        expected = 0 if mode == 'range' else -signal.SIGTRAP
        if result.returncode != expected:
            raise AssertionError(('mesh allocation', mode, result.returncode))
    print('edge allocation failure traps on empty and valid inputs, all range errors bypass malloc')
    lib = work/'probe.dylib'
    assemble(asm, lib)
    fn = probe(lib)
    rng = random.Random(187)
    count = 0
    for n in [*range(121), 511, 2048, 2049, 8192, 65537]:
        for mask in (0, 3, 0x300000003, 0xffffffff00000000, 2**64-1):
            fixed = rng.getrandbits(64) & ~mask
            check(fn, [fixed | (rng.getrandbits(64) & mask) for _ in range(n)])
            count += 1
    print(count, 'native sort ABI, array guard and result checks passed')
    for fail in ('malloc', 'calloc'):
        fault = work/(fail+'.dylib')
        assemble(asm, fault, fail)
        for values in ([], [7]):
            check(probe(fault), values)
        for mode in ('dense', 'sparse'):
            result = subprocess.run([sys.executable, __file__, fault, mode])
            if result.returncode != -signal.SIGTRAP:
                raise AssertionError((fail, mode, result.returncode))
        print(fail, 'failure traps on both paths and bypasses short inputs')


if __name__ == '__main__':
    if len(sys.argv) == 3 and sys.argv[2] in ('empty', 'valid', 'range'):
        fn = mesh_entry(sys.argv[1])
        data = (ct.c_uint32 * 6)(0, 1, 2, 2, 1, 0)
        if sys.argv[2] == 'range':
            for i in range(len(data)):
                saved, data[i] = data[i], 3
                if fn(data, 2, 3):
                    raise AssertionError(('invalid vertex accepted', i))
                data[i] = saved
        elif sys.argv[2] == 'empty':
            fn(None, 0, 0)
        else:
            fn(data, 2, 3)
    elif len(sys.argv) == 3 and sys.argv[2] in ('null', 'oversized'):
        # Use a non-null pointer for the length check to isolate the two guards.
        data = ct.c_uint32(0)
        args = (None, 1) if sys.argv[2] == 'null' else (ct.byref(data), (2**63-1)//24+1)
        mesh_entry(sys.argv[1])(*args, 0)
    elif len(sys.argv) == 3:
        check(probe(sys.argv[1]), [0, 1 if sys.argv[2] == 'dense' else 2**64-1]*8)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            run(Path(sys.argv[1]), Path(tmp))
