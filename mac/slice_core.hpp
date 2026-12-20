// Private runtime for the ARM64 slice library profile.
#pragma once
#include <algorithm>
#include <cstddef>
#include <cstdint>
#include <limits>
#include <vector>

namespace rt {
using u8 = uint8_t;
using u16 = uint16_t;
using u32 = uint32_t;
using u64 = uint64_t;
using usize = size_t;
static_assert(sizeof(usize) == 8 && sizeof(void*) == 8);

template<class T> T add(T a, T b) {
    T result;
    if (__builtin_add_overflow(a, b, &result)) __builtin_trap();
    return result;
}
template<class T> T sub(T a, T b) {
    T result;
    if (__builtin_sub_overflow(a, b, &result)) __builtin_trap();
    return result;
}
template<class T> T mul(T a, T b) {
    T result;
    if (__builtin_mul_overflow(a, b, &result)) __builtin_trap();
    return result;
}
template<class T> T quotient(T a, T b) {
    if (!b) __builtin_trap();
    return a / b;
}
template<class T> T remainder(T a, T b) {
    if (!b) __builtin_trap();
    return a % b;
}

// Rows are borrowed views over consecutive scalars. No array-object casts.
template<class T, usize N> struct Row {
    const T* data;
    T operator[](usize i) const {
        if (i >= N) __builtin_trap();
        return data[i];
    }
    constexpr usize len() const { return N; }
};

template<class T, usize N> struct Array {
    T data[N];
    T& operator[](usize i) {
        if (i >= N) __builtin_trap();
        return data[i];
    }
    const T& operator[](usize i) const {
        if (i >= N) __builtin_trap();
        return data[i];
    }
    constexpr usize len() const { return N; }
    Row<T,N> borrow() const { return {data}; }
};

struct Search {
    bool found;
    usize index;
};

template<class T, usize N = 0> struct Slice {
    const T* data;
    usize count;
    usize len() const { return count; }
    auto operator[](usize i) const {
        if (i >= count) __builtin_trap();
        if constexpr (N == 0) return data[i];
        else return Row<T,N>{data + i*N};
    }
    Search binary_search(T key) const {
        static_assert(N == 0);
        if (!count) return {false, 0};
        usize base = 0;
        for (usize size = count; size > 1; size -= size / 2) {
            const usize mid = base + size / 2;
            base = data[mid] <= key ? mid : base;
        }
        const T value = data[base];
        return {value == key, base + (value < key)};
    }
};

template<class T> struct Vec {
    std::vector<T> items;
    usize len() const { return items.size(); }
    void push(T value) { items.push_back(value); }
    T operator[](usize i) const {
        if (i >= len()) __builtin_trap();
        return items[i];
    }
    void sort_unstable() {
        // Use two stable counting passes for dense pairs of 32-bit indices.
        // Bound temporary storage independently of untrusted vertex IDs.
        if constexpr (sizeof(T) == 8) {
            if (len() >= 2048) {
                // Bits shared by every key cannot decide the ordering.
                T mask = 0, common = ~T(0);
                for (auto v : items) {
                    mask |= v;
                    common &= v;
                }
                mask &= ~common;
                const usize limit = std::max(u32(mask), u32(mask >> 32));
                if (limit < len() && limit < 65536 && len() <= UINT32_MAX) {
                    std::vector<u32> counts(limit+1);
                    std::vector<T> scratch(len());
                    auto pass = [&](const auto& from, auto& to, unsigned shift) {
                        std::fill(counts.begin(), counts.end(), 0);
                        for (auto v : from) ++counts[u32((v & mask) >> shift)];
                        u32 offset = 0;
                        for (auto& n : counts) {
                            const auto next = offset + n;
                            n = offset;
                            offset = next;
                        }
                        for (auto v : from) to[counts[u32((v & mask) >> shift)]++] = v;
                    };
                    pass(items, scratch, 0);
                    pass(scratch, items, 32);
                    return;
                }
            }
        }
        std::sort(items.begin(), items.end());
    }
    Slice<T> borrow() const { return {items.data(), len()}; }
};
}
