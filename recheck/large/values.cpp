// Values of the functions that feed the inequalities of section 22, computed from the article.
//
// Reads lines "function count arguments" from standard input and prints one line for each. The
// functions and the order of the arguments are those of checker/check/large; compare.py sends the
// arguments that the checker used, and walk.py asks for the values that it needs.
#include <iostream>
#include <string>
#include "centres.h"
#include "contacts.h"
#include "near.h"
#include "pivot.h"
#include "sites.h"
#include "triples.h"

vector<ll> value(const std::string& f, const vector<ll>& a) {
  auto tail = [&](size_t i) { return vector<ll>(a.begin() + i, a.end()); };
  auto lists = [&](size_t i) {
    vector<Block> v;
    for (; i + 2 < a.size(); i += 3) v.push_back({(int)a[i], (int)a[i + 1], (int)a[i + 2], (int)a[1]});
    return v;
  };
  if (f == "maxcorr") return {contact_sums(a[0], a[1])[1]};
  if (f == "rough") return {a[1] * (a[0] - 2) - choose2(a[1]) + rough_sums(a[2])[a[1]]};
  if (f == "ordinary_max") return {ordinary_max(a[0], a[1], a[2])};
  if (f == "nonunit_max") return {nonunit_max(a[0], a[1], a[2])};
  if (f == "stock") return {stock(a[0], a[1])};
  if (f == "genuine") return {nonunit(a[0], a[1])};
  if (f == "through") return {through(a[0], a[1], a[2])};
  if (f == "vertex") return {best_value(block_value(a[0], a[3], {0, 1, (int)a[2], (int)a[1]}))};
  if (f == "easy") return {rough_contacts(a[0], a[2], a[3], a[4], a[5])};
  if (f == "total") return {total(a[0], a[1], a[2], a[3], a[4], a[5], a[6])};
  if (f == "common") return {common(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7])};
  if (f == "lists") return {block_sum(a[0], a[2], lists(4), a[3], a[1])};
  if (f == "overlap") return {overlap(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], a[8])};
  if (f == "distinguished") return {distinguished(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7])};
  if (f == "near") {
    const auto [rows, labels] = Near{(int)a[0], (int)a[1], (int)a[3], (int)a[4], a[2]}.cap();
    return {rows, labels};
  }
  if (f == "root") {
    const auto r = root_bounds(a[0], a[1], a[2], a[3]);
    return {r.begin(), r.end()};
  }
  if (f == "site") return {site_bound(vector<ll>(a.begin(), a.begin() + 11), a[11], a[12], a[13], a[14])};
  if (f == "losses") return Centres(a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[8]).losses(a[7]);
  if (f == "vacant") return {Vacancies{(int)a[0], (int)a[1], a[2], a[3]}.least(a[4])};
  if (f == "pivot") return {Pivot{(int)a[0], a[1], (int)a[2], a[3], a[4], (int)a[5], a[6]}.cap()};
  if (f == "affine") return {affine(a[0], a[1], a[2], a[3])};
  if (f == "refund") return {refund(a[0], a[1], a[2])};
  if (f == "ceilings") {
    const vector<ll> U = tail(4);
    return {(U.empty() ? affine(a[0], a[1], a[2], a[3]) : affine_ceilings(a[0], a[1], a[2], a[3], U)) - intrinsic_max(a[0])};
  }
  std::cerr << "unknown function " << f << "\n";
  exit(2);
}

int main() {
  std::string f;
  size_t count;
  while (std::cin >> f >> count) {
    vector<ll> a(count);
    for (ll& x : a) std::cin >> x;
    for (ll x : value(f, a)) std::cout << x << " ";
    std::cout << std::endl;
  }
}
