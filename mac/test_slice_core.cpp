// Differential tests for both sorting paths and duplicate search.
#include "slice_core.hpp"
#include <cassert>
#include <random>

int main() {
    std::mt19937_64 gen(419);
    for (size_t n : {0, 1, 2, 2047, 2048, 2049, 8192, 65537}) {
        for (int mode = 0; mode < 6; ++mode) {
            rt::Vec<uint64_t> v;
            for (size_t i = 0; i < n; ++i) {
                auto x = gen();
                if (mode == 1) x &= 0x3ff000003ffULL;
                if (mode == 2) x |= 0xfffffc00fffffc00ULL;
                if (mode == 3) x = UINT64_MAX;
                if (mode == 4) x = (x & 0x55000000aaULL) | 0xaaaa0000bbbb0000ULL;
                if (mode == 5) x = n - i;
                v.push(x);
            }
            auto reference = v.items;
            std::sort(reference.begin(), reference.end());
            v.sort_unstable();
            assert(reference == v.items);
            auto slice = v.borrow();
            for (size_t i = 0; i < 256; ++i) {
                auto key = (n && i % 2) ? reference[gen() % n] : gen();
                const auto hit = slice.binary_search(key);
                assert(hit.found == std::binary_search(reference.begin(), reference.end(), key));
                if (hit.found) assert(slice[hit.index] == key);
                else assert(hit.index == size_t(std::lower_bound(reference.begin(), reference.end(), key)
                                                - reference.begin()));
            }
        }
    }
}
