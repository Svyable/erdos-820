# The transfer: `log H(n) > ω*(n)` is elementary

## Definitions

- `H(n)` = smallest `l` such that some `k < l` has `gcd (k^n - 1, l^n - 1) = 1`
  (with `k ≥ 2`).
- `ω*(n)` = number of primes `p` with `p - 1 ∣ n`.
- Fix `n ≥ 1`, let `S = {p prime : p - 1 ∣ n}` (so `|S| = ω*(n)`), and let
  `2 ≤ k < l` with `gcd (k^n - 1, l^n - 1) = 1` (so `l = H(n)` when `l` is
  minimal).

## Theorem (proved in `Erdos820/Transfer.lean`)

`2 ^ ω*(n) ≤ k * l < l ^ 2`, hence `ω*(n) * log 2 < 2 * log l`.

## Proof

**Step 1 (Fermat).** Let `p ∈ S`. Claim `p ∣ k * l`. Suppose not: `p ∤ k`
and `p ∤ l`. Since `p` is prime, `gcd (k, p) = 1`, so Fermat's little
theorem gives `k ^ (p-1) ≡ 1 (mod p)`. Since `p - 1 ∣ n`, write
`n = (p-1) * t`; then `k ^ n = (k ^ (p-1)) ^ t ≡ 1 (mod p)`, i.e.
`p ∣ k ^ n - 1`. Likewise `p ∣ l ^ n - 1`. But then
`p ∣ gcd (k^n - 1, l^n - 1) = 1`, contradicting `p ≥ 2`. Hence `p ∣ k`
or `p ∣ l`, so `p ∣ k * l`.

**Step 2 (product).** The `p ∈ S` are distinct primes, each dividing
`k * l`, so their product divides `k * l` (pairwise coprime). Each `p ≥ 2`,
so `∏ p ≥ 2 ^ |S|`. Hence `2 ^ ω*(n) ≤ k * l`. And `k * l < l * l = l ^ 2`
since `k < l`. Taking logs: `ω*(n) * log 2 < 2 * log l`. ∎

## Why no prime number theorem is needed

Van Doorn's sketch on erdosproblems.com/820 uses PNT for
`∏ p > e ^ (2m)`, giving `log H(n) > m = ω*(n)`. The trivial bound
`∏ p ≥ 2 ^ m` used here is weaker by a constant factor only
(`log 2 / 2 ≈ 0.347` instead of `1`). That constant is irrelevant for
the `c_H` exponent: Fan–Pollack give
`ω*(n) > n ^ ((log φ + o(1)) / log log n)` along a sequence, so
`log H(n) > (log 2 / 2) * n ^ ((log φ + o(1)) / log log n)`, and for any
fixed `ε > 0` and large `n` in the sequence,
`(log 2 / 2) * n ^ ((log φ - ε/2) / log log n) > n ^ ((log φ - ε) / log log n)`
because the ratio `(log 2 / 2) * n ^ ((ε/2) / log log n) → ∞`. Exponentiating,
`H(n) > exp (n ^ ((log φ - ε) / log log n))`. The `o(1)` slack absorbs
every constant factor — that is the absorption step left open in
`Solution.lean`.

## Provenance

The Fermat/product argument is Erdős [Er74b], as sketched by van Doorn
(erdosproblems.com/820, 17 July 2026) — who applied it only to Fan–Pollack's
*unconditional* constant (`0.6736 * log 2`). The `2 ^ m` weakening (no PNT)
is this scaffold's observation; it is what makes the transfer
pure-elementary and Lean-able today.
