#include <array>
#include <cassert>
#include <iostream>
#include <numeric>
#include <vector>

int main() {
  constexpr int m = 1155;
  constexpr int ell = 60;
  using Histogram = std::array<long long, m>;

  std::vector<std::vector<int>> accepted(m);
  std::vector<int> representatives;
  for (int r = 0; r < m; ++r) {
    int doubled = 2 * r % m;
    while (doubled != r && doubled > r) doubled = 2 * doubled % m;
    if (doubled != r) continue;
    representatives.push_back(r);
    for (int x = 0; x < m; ++x) {
      if (std::gcd(x-r, m) == 1) accepted[r].push_back(x);
    }
  }
  for (int r : representatives) std::cout << r << ' ';
  std::cout << '\n';

  int p, order;
  while (std::cin >> p >> order) {
    const int d = order / std::gcd(order, ell);
    std::vector<int> group(d, 1);
    const int generator = (1LL << 30) % p * ((1LL << 30) % p) % p;
    for (int i = 1; i < d; ++i) {
      group[i] = (1LL * group[i-1] * generator) % p;
    }

    std::vector<int> class_of(p, -1), reps{0};
    class_of[0] = 0;
    for (int x = 1; x < p; ++x) {
      if (class_of[x] >= 0) continue;
      for (const int h : group) {
        int y = (1LL * x * h) % p;
        assert(class_of[y] == -1);
        class_of[y] = reps.size();
      }
      reps.push_back(x);
    }

    std::array<int, ell> modulo_small{};
    std::array<std::vector<int>, ell> power;
    for (int a = 0, base = 1; a < ell; ++a, base = (2 * base) % p) {
      modulo_small[a] = a == 0 ? 1 : (2 * modulo_small[a-1]) % m;
      for (const int h : group) {
        power[a].push_back((1LL * base * h) % p);
      }
    }

    std::vector<Histogram> pair(reps.size());
    for (int a = 0; a < ell; ++a) {
      for (int b = 0; b < ell; ++b) {
        const int small_sum = (modulo_small[a] + modulo_small[b]) % m;
        for (const int v : power[b]) {
          const int sum = (power[a].front() + v) % p;
          pair[class_of[sum]][small_sum] += (sum == 0 ? d : 1);
        }
      }
    }

    Histogram denominators{}, maxima{};
    for (size_t i = 0; i < reps.size(); ++i) {
      Histogram triple{};
      for (int c = 0; c < ell; ++c) {
        for (const int v : power[c]) {
          const auto& bin = pair[class_of[(p + reps[i] - v) % p]];
          const int offset = modulo_small[c];
          for (int r = 0; r < m - offset; ++r) {
            triple[r + offset] += bin[r];
          }
          for (int r = m - offset; r < m; ++r) {
            triple[r + offset - m] += bin[r];
          }
        }
      }
      for (int r : representatives) {
        long long count = 0;
        for (int k : accepted[r]) count += triple[k];
        denominators[r] += (i == 0 ? 1 : d) * count;
        if (count > maxima[r]) maxima[r] = count;
      }
    }
    std::cout << p;
    for (int r: representatives) {
      assert(denominators[r] > 0);
      std::cout << ' ' << maxima[r] << ' ' << denominators[r];
    }
    std::cout << '\n' << std::flush;
  }
}
