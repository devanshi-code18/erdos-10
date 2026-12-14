#include <bit>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <vector>

using Word = std::uint64_t;
constexpr Word claimed_odd = 1117175145;
constexpr Word witness_prime = 9874793;

void require(bool condition, const char* message) {
    if (!condition) {
        throw std::logic_error(message);
    }
}

bool bit(const std::vector<Word>& words, Word i) {
    return (words[i / 64] >> (i % 64)) & 1;
}

void include_shift(std::vector<Word>& covered, const std::vector<Word>& prime, Word offset) {
    Word base = offset / 64;
    unsigned carry = unsigned(offset % 64);
    if (carry == 0) {
        for (Word w = base; w < prime.size(); ++w) {
            covered[w] |= prime[w - base];
        }
        return;
    }
    if (base == prime.size()) {
        return;
    }
    covered[base] |= prime[0] << carry;
    for (Word w = base + 1; w < prime.size(); ++w) {
        covered[w] |= (prime[w - base] << carry) | (prime[w - base - 1] >> (64 - carry));
    }
}

int main() {
    Word top = (claimed_odd - 1) / 2;
    std::vector<Word> prime(top / 64 + 1, ~Word(0));
    prime[0] &= ~Word(1);
    for (Word p = 3; p * p <= claimed_odd; p += 2) {
        if (bit(prime, p / 2)) {
            for (Word m = p * p / 2; m <= top; m += p) {
                prime[m / 64] &= ~(Word(1) << (m % 64));
            }
        }
    }

    // Here we OR the original prime bits directly for every shift with one or two
    // distinct binary digits. There is no intermediate dilation or segmented sieve.
    auto covered = prime;
    for (Word a = 1; a <= top; a *= 2) {
        include_shift(covered, prime, a);
        for (Word b = 2 * a; a + b <= top; b *= 2) {
            include_shift(covered, prime, a + b);
        }
    }
    covered[0] |= 1;  // Ignore 1, which is outside the problem.
    for (Word w = 0; w < top / 64; ++w) {
        require(covered[w] == ~Word(0), "an earlier odd input fails at budget two");
    }
    Word last_bit = Word(1) << (top % 64);
    require((covered.back() & (last_bit - 1)) == last_bit - 1, "an earlier odd input fails");
    require((covered.back() & last_bit) == 0, "the claimed input has an odd-prime representation");
    require(std::popcount(claimed_odd - 2) > 2, "the prime 2 covers the claimed odd input");
    require(std::popcount(claimed_odd - 1) > 3, "the prime 2 covers the even successor at budget three");
    require(bit(prime, witness_prime / 2), "the claimed witness prime is composite");
    require(witness_prime + (Word(1) << 12) + (Word(1) << 25) + (Word(1) << 30) == claimed_odd,
            "the witness sum does not match");

    std::cout << "All odd inputs 3 through " << claimed_odd - 2 << " pass at budget two.\n"
              << claimed_odd << " needs exactly three powers.\n"
              << claimed_odd + 1 << " is the first input >= 2 to need four powers.\n";
}
