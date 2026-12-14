#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

using U64 = std::uint64_t;
constexpr U64 block_words = 1U << 13;

std::vector<U64> small_primes(U64 bound) {
    std::vector<bool> composite(bound + 1);
    std::vector<U64> primes;
    for (U64 p = 2; p <= bound; ++p) {
        if (composite[p]) {
            continue;
        }
        if (p != 2) {
            primes.push_back(p);
        }
        for (U64 m = p * p; m <= bound; m += p) {
            composite[m] = true;
        }
    }
    return primes;
}

// Bit i stands for odd integer 2*i+1.
void prime_block(std::vector<U64>& prime, U64 start, U64 end,
                 const std::vector<U64>& base, std::vector<U64>& next_index) {
    // Only the live odd integers in this block are used.
    prime.resize(end, ~U64(0));
    if (start == 0) {
        prime[0] &= ~U64(1);
    }
    U64 first = 64 * start;
    U64 last = 64 * end;
    for (U64 i = 0; i < base.size() && base[i] * base[i] / 2 < last; ++i) {
        const U64 p = base[i];
        U64 m = next_index[i];
        if (m < first) {
            throw std::logic_error("sieve block skipped an odd multiple");
        }
        for (; m < last; m += p) {
            prime[m / 64] &= ~(U64(1) << (m % 64));
        }
        next_index[i] = m;
    }
}

// OR in the shifts by one positive power of 2, as well as the unchanged source.
// The odd-integer coordinate turns 2^a into the bit displacement 2^(a-1).
void dilate(const std::vector<U64>& source, U64 first, U64 end, U64* dest) {
    std::copy(source.begin() + first, source.begin() + end, dest);
    for (unsigned bits : {1U, 2U, 4U, 8U, 16U, 32U}) {
        U64 prev = first == 0 ? 0 : source[first - 1];
        for (U64 w = first; w < end; ++w) {
            U64 here = source[w];
            dest[w - first] |= (here << bits) | (prev >> (64 - bits));
            prev = here;
        }
    }
    for (U64 stride = 1; stride < end; stride *= 2) {
        for (U64 w = std::max(first, stride); w < end; ++w) {
            dest[w - first] |= source[w - stride];
        }
    }
}

bool odd_prime(U64 n, const std::vector<U64>& prime) {
    if (n < 3 || n % 2 == 0) {
        return false;
    }
    U64 bit = n / 2;
    return (prime[bit / 64] >> (bit % 64)) & 1;
}

bool odd_prime_within(U64 n, unsigned budget, const std::vector<U64>& prime, U64 least = 2) {
    if (odd_prime(n, prime)) {
        return true;
    }
    if (budget == 0 || n < 5) {
        return false;
    }
    for (U64 s = least; s <= n - 3; s *= 2) {
        if (odd_prime_within(n - s, budget - 1, prime, s * 2)) {
            return true;
        }
    }
    return false;
}

bool prime_two_within(U64 n, unsigned budget) {
    return n >= 2 && unsigned(std::popcount(n - 2)) <= budget;
}

bool verify_reference(U64 limit, const std::vector<U64>& prime,
                      const std::vector<U64>& once, const std::vector<U64>& twice,
                      const std::vector<U64>& base) {
    for (U64 n = 1; n <= limit; n += 2) {
        const auto divides = [n](U64 d) { return n % d == 0; };
        const auto end = std::upper_bound(base.begin(), base.end(), U64(std::sqrt(n)));
        bool independent_prime = n >= 3 && std::none_of(base.begin(), end, divides);
        if (odd_prime(n, prime) != independent_prime) {
            return false;
        }
        U64 bit = n / 2;
        if (bool((once[bit / 64] >> (bit % 64)) & 1) != odd_prime_within(n, 1, prime) ||
            bool((twice[bit / 64] >> (bit % 64)) & 1) != odd_prime_within(n, 2, prime)) {
            return false;
        }
    }
    return true;
}

int main(int argc, char** argv) {
    const U64 limit = argc > 1 ? std::stoull(argv[1]) : (U64(1) << 34);
    if (limit < 10 || limit > (U64(1) << 38)) {
        throw std::invalid_argument("limit must be in [10, 2^38]");
    }
    const U64 word_limit = (limit / 2 + 64) / 64;
    const auto base = small_primes(U64(std::sqrt(128 * word_limit)) + 1);
    std::vector<U64> next_index;
    for (U64 p : base) {
        next_index.push_back(p * p / 2);
    }

    const unsigned budget = argc > 2 ? unsigned(std::stoul(argv[2])) : 3;
    if (budget != 3 && budget != 4) {
        throw std::invalid_argument("budget must be three or four");
    }
    // For an odd prime, each even successor spends one term on the unit.
    const unsigned odd_budget = budget - 1;
    std::vector<std::vector<U64>> history(odd_budget);
    for (auto& stage : history) {
        stage.reserve(word_limit);
    }
    auto& prime = history[0];
    std::vector<U64> covered(block_words);

    for (U64 first = 0; first < word_limit; first += block_words) {
        const U64 end = std::min(word_limit, first + block_words);
        prime_block(prime, first, end, base, next_index);
        for (unsigned stage = 1; stage < odd_budget; ++stage) {
            history[stage].resize(end);
            dilate(history[stage - 1], first, end, history[stage].data() + first);
        }
        dilate(history.back(), first, end, covered.data());

        if (first == 0) {
            const auto& twice = odd_budget == 2 ? covered : history[2];
            if (!verify_reference(std::min<U64>(limit, 20001), prime, history[1], twice, base)) {
                throw std::logic_error("word-level computation disagrees with trial division or direct shifts");
            }
        }
        for (U64 w = first; w < end; ++w) {
            U64 missing = ~covered[w - first];
            while (missing != 0) {
                U64 odd = 2 * (64 * w + std::countr_zero(missing)) + 1;
                missing &= missing - 1;
                if (odd < 3 || odd > limit) {
                    continue;
                }
                if (!prime_two_within(odd, odd_budget)) {
                    std::cout << "odd_budget_" << odd_budget << "_exception=" << odd << '\n';
                }
                if (!prime_two_within(odd, budget) && !odd_prime_within(odd, budget, prime)) {
                    std::cout << "first_budget_" << budget << "_exception=" << odd << '\n';
                    return 0;
                }
                if (odd < limit && !prime_two_within(odd + 1, budget)) {
                    std::cout << "first_budget_" << budget << "_exception=" << odd + 1 << '\n';
                    return 0;
                }
            }
        }
        if (end % (block_words * 1024) == 0) {
            std::cerr << "checked_through=" << std::min(limit, 128 * end) << '\n';
        }
    }
    std::cout << "all_integers_2_through=" << limit << " represented_at_budget_" << budget << '\n';
}
