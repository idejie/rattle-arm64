// Storage adapter for the Rattle mesh checker. All indices are corner offsets.
#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <new>

struct Buffers {
    const uint32_t *corners;
    uint64_t *keys;
    size_t count;
};

static Buffers &checked(uintptr_t handle, size_t i) {
    auto &buffers = *reinterpret_cast<Buffers *>(handle);
    if (i >= buffers.count) std::abort();
    return buffers;
}

static __attribute__((always_inline)) uint32_t corner(uintptr_t handle, size_t i) {
    return checked(handle, i).corners[i];
}

static __attribute__((always_inline)) uint64_t write_key(uintptr_t handle, size_t i, uint64_t value) {
    return checked(handle, i).keys[i] = value;
}

static __attribute__((always_inline)) uint64_t key(uintptr_t handle, size_t i) {
    return checked(handle, i).keys[i];
}

extern "C" uint8_t rt6(uintptr_t, decltype(&corner), decltype(&write_key), size_t, uint32_t);
extern "C" uint8_t rt8(uintptr_t, decltype(&key), size_t);

// The caller supplies count readable uint32_t entries. A negative result
// indicates a malformed buffer or allocation failure.
extern "C" int mesh_closed(const uint32_t *data, size_t count, uint32_t vertices) {
    if (!count) return 1;
    if (!data || count % 3 || count > PTRDIFF_MAX / sizeof(uint64_t)) return -1;
    std::unique_ptr<uint64_t[]> keys(new (std::nothrow) uint64_t[count]);
    if (!keys) return -1;
    Buffers buffers{data, keys.get(), count};
    auto ctx = reinterpret_cast<uintptr_t>(&buffers);
    if (!rt6(ctx, corner, write_key, count, vertices)) return 0;
    std::sort(keys.get(), keys.get() + count);
    return rt8(ctx, key, count);
}
