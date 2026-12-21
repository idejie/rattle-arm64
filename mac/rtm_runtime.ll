; Private layout for monomorphized runtime values. Slice lengths count elements.
%slice = type { ptr, i64 }
%vec = type { ptr, i64, i64 }
%option = type { i32, ptr }
%result = type { i32, i64 }

declare void @llvm.trap()
declare void @llvm.memset.p0.i64(ptr, i8, i64, i1)
declare noalias ptr @malloc(i64)
declare void @free(ptr)

define internal ptr @alloc(i64 %bytes) {
  %empty = icmp eq i64 %bytes, 0
  %size = select i1 %empty, i64 1, i64 %bytes
  %p = call ptr @malloc(i64 %size)
  %failed = icmp eq ptr %p, null
  br i1 %failed, label %trap, label %ok
trap:
  call void @llvm.trap()
  unreachable
ok:
  ret ptr %p
}

define internal %vec @new(i64 %capacity) alwaysinline {
  %size = mul i64 %capacity, 8
  %p = call ptr @alloc(i64 %size)
  %a = insertvalue %vec zeroinitializer, ptr %p, 0
  %v = insertvalue %vec %a, i64 %capacity, 2
  ret %vec %v
}

declare ptr @realloc(ptr, i64)

define internal void @grow(ptr %v, i64 %capacity) noinline cold {
  %large = icmp ugt i64 %capacity, 576460752303423487
  br i1 %large, label %trap, label %resize
resize:
  %small = icmp ult i64 %capacity, 4
  %double = shl i64 %capacity, 1
  %next = select i1 %small, i64 8, i64 %double
  %size = shl i64 %next, 3
  %data = load ptr, ptr %v
  %fresh = call ptr @realloc(ptr %data, i64 %size)
  %failed = icmp eq ptr %fresh, null
  br i1 %failed, label %trap, label %save
save:
  store ptr %fresh, ptr %v
  %cp = getelementptr %vec, ptr %v, i32 0, i32 2
  store i64 %next, ptr %cp
  ret void
trap:
  call void @llvm.trap()
  unreachable
}

define internal i8 @push(ptr %v, i64 %key) alwaysinline {
  %np = getelementptr %vec, ptr %v, i32 0, i32 1
  %cp = getelementptr %vec, ptr %v, i32 0, i32 2
  %n = load i64, ptr %np
  %capacity = load i64, ptr %cp
  %full = icmp uge i64 %n, %capacity
  br i1 %full, label %grow, label %write
grow:
  call void @grow(ptr %v, i64 %capacity)
  br label %write
write:
  %data = load ptr, ptr %v
  %dest = getelementptr i64, ptr %data, i64 %n
  store i64 %key, ptr %dest
  %new = add i64 %n, 1
  store i64 %new, ptr %np
  ret i8 0
}

define internal i8 @release(ptr %v) alwaysinline {
  %p = load ptr, ptr %v
  call void @free(ptr %p)
  ret i8 0
}

define internal i64 @len(ptr %v) alwaysinline {
  %np = getelementptr %vec, ptr %v, i32 0, i32 1
  %n = load i64, ptr %np
  ret i64 %n
}

define internal %slice @borrow(ptr %v) alwaysinline {
  %p = load ptr, ptr %v
  %n = call i64 @len(ptr %v)
  %a = insertvalue %slice poison, ptr %p, 0
  %b = insertvalue %slice %a, i64 %n, 1
  ret %slice %b
}

define internal %option @next(ptr %it, i64 %stride) alwaysinline {
  %np = getelementptr %slice, ptr %it, i32 0, i32 1
  %n = load i64, ptr %np
  %empty = icmp eq i64 %n, 0
  br i1 %empty, label %done, label %more
done:
  ret %option zeroinitializer
more:
  %p = load ptr, ptr %it
  %end = getelementptr i8, ptr %p, i64 %stride
  %left = sub i64 %n, 1
  store ptr %end, ptr %it
  store i64 %left, ptr %np
  %item = insertvalue %option {i32 1, ptr null}, ptr %p, 1
  ret %option %item
}

define internal %result @search(%slice %s, ptr %needle) alwaysinline {
entry:
  %p = extractvalue %slice %s, 0
  %n = extractvalue %slice %s, 1
  %key = load i64, ptr %needle
  %empty = icmp eq i64 %n, 0
  br i1 %empty, label %miss, label %test
miss:
  ret %result {i32 1, i64 0}
test:
  %base = phi i64 [0, %entry], [%next, %loop]
  %size = phi i64 [%n, %entry], [%remain, %loop]
  %stop = icmp eq i64 %size, 1
  br i1 %stop, label %finish, label %loop
loop:
  %half = lshr i64 %size, 1
  %mid = add i64 %base, %half
  %at = getelementptr i64, ptr %p, i64 %mid
  %x = load i64, ptr %at
  %right = icmp ule i64 %x, %key
  %next = select i1 %right, i64 %mid, i64 %base
  %remain = sub i64 %size, %half
  br label %test
finish:
  %last = getelementptr i64, ptr %p, i64 %base
  %y = load i64, ptr %last
  %neq = icmp ne i64 %y, %key
  %tag = zext i1 %neq to i32
  %lt = icmp ult i64 %y, %key
  %inc = zext i1 %lt to i64
  %index = add i64 %base, %inc
  %a = insertvalue %result poison, i32 %tag, 0
  %r = insertvalue %result %a, i64 %index, 1
  ret %result %r
}

; Stable counting pass. Every input digit fits in [0,buckets).
define internal void @pass(ptr noalias %src, ptr noalias %dst, ptr noalias %hist,
                           i64 %n, i64 %buckets, i64 %mask, i64 %shift) alwaysinline {
entry:
  %bytes = shl i64 %buckets, 3
  call void @llvm.memset.p0.i64(ptr %hist, i8 0, i64 %bytes, i1 false)
  br label %count
count:
  %i = phi i64 [0,%entry], [%i1,%count]
  %p = getelementptr i64, ptr %src, i64 %i
  %x = load i64, ptr %p
  %u = lshr i64 %x, %shift
  %digit = and i64 %u, %mask
  %bin = getelementptr i64, ptr %hist, i64 %digit
  %freq = load i64, ptr %bin
  %freq1 = add i64 %freq, 1
  store i64 %freq1, ptr %bin
  %i1 = add i64 %i, 1
  %counted = icmp eq i64 %i1, %n
  br i1 %counted, label %scan, label %count
scan:
  %j = phi i64 [0,%count], [%j1,%scan]
  %offset = phi i64 [0,%count], [%sum,%scan]
  %h = getelementptr i64, ptr %hist, i64 %j
  %f = load i64, ptr %h
  %sum = add i64 %offset, %f
  store i64 %offset, ptr %h
  %j1 = add i64 %j, 1
  %scanned = icmp eq i64 %j1, %buckets
  br i1 %scanned, label %scatter, label %scan
scatter:
  %k = phi i64 [0,%scan], [%k1,%scatter]
  %q = getelementptr i64, ptr %src, i64 %k
  %v = load i64, ptr %q
  %shifted = lshr i64 %v, %shift
  %d = and i64 %shifted, %mask
  %b = getelementptr i64, ptr %hist, i64 %d
  %pos = load i64, ptr %b
  %out = getelementptr i64, ptr %dst, i64 %pos
  store i64 %v, ptr %out
  %pos1 = add i64 %pos, 1
  store i64 %pos1, ptr %b
  %k1 = add i64 %k, 1
  %done = icmp eq i64 %k1, %n
  br i1 %done, label %end, label %scatter
end:
  ret void
}

define internal i8 @sort(%slice %s) noinline {
entry:
  %p = extractvalue %slice %s, 0
  %n = extractvalue %slice %s, 1
  %small = icmp ult i64 %n, 2
  br i1 %small, label %end, label %measure
measure:
  %i = phi i64 [0,%entry], [%i1,%measure]
  %any = phi i64 [0,%entry], [%union,%measure]
  %all = phi i64 [-1,%entry], [%common,%measure]
  %at = getelementptr i64, ptr %p, i64 %i
  %x = load i64, ptr %at
  %union = or i64 %any, %x
  %common = and i64 %all, %x
  %i1 = add i64 %i, 1
  %stop = icmp eq i64 %i1, %n
  br i1 %stop, label %choose, label %measure
choose:
  %bytes = shl i64 %n, 3
  %tmp = call ptr @alloc(i64 %bytes)
  %vary = xor i64 %union, %common
  %lo = and i64 %vary, 4294967295
  %hi = lshr i64 %vary, 32
  %more = icmp ugt i64 %lo, %hi
  %max = select i1 %more, i64 %lo, i64 %hi
  %fits = icmp ult i64 %max, 65536
  %compact = icmp ult i64 %max, %n
  %dense = and i1 %fits, %compact
  br i1 %dense, label %pair, label %sparse
pair:
  %bins = add i64 %max, 1
  %space = shl i64 %bins, 3
  %counts = call ptr @alloc(i64 %space)
  call void @pass(ptr %p, ptr %tmp, ptr %counts, i64 %n, i64 %bins, i64 %lo, i64 0)
  call void @pass(ptr %tmp, ptr %p, ptr %counts, i64 %n, i64 %bins, i64 %hi, i64 32)
  call void @free(ptr %counts)
  br label %release
sparse:
  %h = call ptr @alloc(i64 16384)
  br label %digits
digits:
  %shift = phi i64 [0,%sparse], [%advance,%digits]
  %next = add i64 %shift, 11
  call void @pass(ptr %p, ptr %tmp, ptr %h, i64 %n, i64 2048, i64 2047, i64 %shift)
  call void @pass(ptr %tmp, ptr %p, ptr %h, i64 %n, i64 2048, i64 2047, i64 %next)
  %advance = add i64 %shift, 22
  %done = icmp eq i64 %advance, 66
  br i1 %done, label %finish, label %digits
finish:
  call void @free(ptr %h)
  br label %release
release:
  call void @free(ptr %tmp)
  br label %end
end:
  ret i8 0
}

define internal i8 @push_reserved(ptr %v, i64 %key) alwaysinline {
  %np = getelementptr %vec, ptr %v, i32 0, i32 1
  %cp = getelementptr %vec, ptr %v, i32 0, i32 2
  %n = load i64, ptr %np
  %capacity = load i64, ptr %cp
  %full = icmp uge i64 %n, %capacity
  br i1 %full, label %trap, label %write
write:
  %data = load ptr, ptr %v
  %dest = getelementptr i64, ptr %data, i64 %n
  store i64 %key, ptr %dest
  %new = add i64 %n, 1
  store i64 %new, ptr %np
  ret i8 0
trap:
  call void @llvm.trap()
  unreachable
}
