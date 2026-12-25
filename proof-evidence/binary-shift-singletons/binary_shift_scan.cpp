#include <algorithm>
#include <cstdint>
#include <exception>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;

Word fourth(Word x) { return x * x * x * x; }

Word shifted_word(const std::vector<Word>& words, Word index, unsigned offset) {
    Word value = words[index] << offset;
    if (offset != 0 && index != 0) {
        value |= words[index - 1] >> (64 - offset);
    }
    return value;
}

int main(int argc, char** argv) try {
    if (argc != 2) throw std::invalid_argument("usage: binary_shift_scan LIMIT");
    const Word limit = std::stoull(argv[1]);
    if (limit == 0 || limit > 100'000'000) {
        throw std::invalid_argument("LIMIT must be in [1, 100000000]");
    }

    const std::size_t blocks = (limit + 64) / 64;
    std::vector<Word> shift_once(blocks), shift_twice(blocks);
    for (Word shift : {11, 176}) {
        for (Word z = 0; z * z + shift <= 60 * limit; ++z) {
            const Word numerator = z * z + shift;
            if (numerator % 60 != 0) continue;
            const Word value = numerator / 60;
            const Word bit = Word{1} << (value % 64);
            shift_twice[value / 64] |= shift_once[value / 64] & bit;
            shift_once[value / 64] |= bit;
        }
    }

    std::vector<Word> left;
    for (Word x = 0; fourth(x) <= limit; ++x) {
        const Word part = fourth(x);
        for (Word y = 0; part + y * y <= limit; ++y) {
            left.push_back(part + y * y);
        }
    }
    std::sort(left.begin(), left.end());

    std::vector<Word> seen(blocks), repeated(blocks);
    // Omit zero and out-of-range bits from the saturation criterion.
    repeated.front() = 1;
    const unsigned tail = (limit + 1) % 64;
    if (tail != 0) repeated.back() |= (~Word{0}) << tail;
    std::vector<std::size_t> active;
    for (std::size_t i = 0; i < blocks; ++i) active.push_back(i);

    for (auto first = left.begin(); first != left.end() && !active.empty();) {
        const Word left_sum = *first;
        const auto next = std::upper_bound(first, left.end(), left_sum);
        const bool repeated_left = next - first > 1;
        first = next;

        const Word block_shift = left_sum / 64;
        const unsigned bit_shift = left_sum % 64;
        std::size_t kept = 0;
        for (const auto block : active) {
            if (block >= block_shift) {
                const Word index = block - block_shift;
                const Word from_current = shifted_word(shift_once, index, bit_shift);
                const Word multiple_right = repeated_left ? from_current :
                    shifted_word(shift_twice, index, bit_shift);
                repeated[block] |= multiple_right | (seen[block] & from_current);
                seen[block] |= from_current;
            }
            if (repeated[block] != ~Word{0}) active[kept++] = block;
        }
        active.resize(kept);
    }

    Word missing = 0;
    Word singleton_count = 0;
    std::cout << "singleton indices:";
    for (Word n = 1; n <= limit; ++n) {
        const Word bit = Word{1} << (n % 64);
        if ((seen[n / 64] & bit) == 0) {
            ++missing;
        } else if ((repeated[n / 64] & bit) == 0) {
            ++singleton_count;
            std::cout << ' ' << n;
        }
    }
    std::cout << "\nrange 1.." << limit << " missing=" << missing
              << " singleton_count=" << singleton_count << '\n';
} catch (const std::exception& error) {
    std::cerr << error.what() << '\n';
    return 2;
}
