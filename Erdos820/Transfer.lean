module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Associated
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The transfer: `log H(n) > ω*(n)` is elementary

For `n ≥ 1`, let `S` be a finite set of primes `p` with `p - 1 ∣ n`
(so `S.card = ω*(n)` when `S` is all of them), and let `2 ≤ k < l` with
`gcd (k^n - 1) (l^n - 1) = 1` (so `l = H(n)` when `l` is minimal).

The transfer is two elementary steps, both proved here — no prime number
theorem, no GRH:

1. **Fermat.** Every `p ∈ S` divides `k * l`: if `p ∤ k` then Fermat's
   little theorem gives `p ∣ k^(p-1) - 1`, hence `p ∣ k^n - 1` since
   `p - 1 ∣ n`; likewise for `l`. But `gcd (k^n-1) (l^n-1) = 1`, so `p`
   cannot divide both `k^n - 1` and `l^n - 1`; hence `p ∣ k` or `p ∣ l`.
2. **Product.** Distinct primes, so `∏ p ∈ S, p ∣ k * l`, and each `p ≥ 2`,
   so `2 ^ S.card ≤ k * l < l ^ 2`.

In particular `S.card * log 2 < 2 * log l`: the constant factor `log 2 / 2`
is absorbed by the `o(1)` slack in Fan–Pollack's bound, so this transfer
turns their `ω*(n) > n ^ ((log φ + o(1)) / log log n)` into
`H(n) > exp (n ^ ((log φ - ε) / log log n))` for every `ε > 0`.

This is the Fermat/product argument of Erdős [Er74b] as sketched by
van Doorn on erdosproblems.com/820 (17 July 2026). Van Doorn uses the prime
number theorem for `∏ p > e ^ (2m)`; the trivial bound `∏ p ≥ 2 ^ m` used
here is weaker by a constant factor only, which the `o(1)` absorbs —
so the transfer needs no PNT at all.
-/


@[expose] public section

namespace Erdos820

/-- Fermat's little theorem, divisibility form: if `p` is prime, `p ∤ a`,
and `p - 1 ∣ n`, then `p ∣ a ^ n - 1`. -/
theorem dvd_pow_sub_one_of_prime {p a n : ℕ} (hp : p.Prime) (hpa : ¬ p ∣ a)
    (hdvd : p - 1 ∣ n) (ha : 1 ≤ a) : p ∣ a ^ n - 1 := by
  have hcop : Nat.Coprime a p := ((hp.coprime_iff_not_dvd).2 hpa).symm
  have h1 : a ^ Nat.totient p ≡ 1 [MOD p] := Nat.ModEq.pow_totient hcop
  rw [Nat.totient_prime hp] at h1
  obtain ⟨t, ht⟩ := hdvd
  have h2 : a ^ n ≡ 1 [MOD p] := by
    rw [ht, pow_mul]
    simpa using h1.pow t
  have h3 : (1 : ℕ) ≤ a ^ n := one_le_pow₀ ha
  exact (Nat.modEq_iff_dvd' h3).1 h2.symm

/-- If `p - 1 ∣ n` and `gcd (k ^ n - 1) (l ^ n - 1) = 1`, then `p ∣ k * l`. -/
theorem prime_dvd_mul_of_coprime {p k l n : ℕ} (hp : p.Prime) (hdvd : p - 1 ∣ n)
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hcop : Nat.Coprime (k ^ n - 1) (l ^ n - 1)) :
    p ∣ k * l := by
  by_cases hpk : p ∣ k
  · exact dvd_mul_of_dvd_left hpk l
  by_cases hpl : p ∣ l
  · exact dvd_mul_of_dvd_right hpl k
  have hk1 : p ∣ k ^ n - 1 := dvd_pow_sub_one_of_prime hp hpk hdvd (by omega)
  have hl1 : p ∣ l ^ n - 1 := dvd_pow_sub_one_of_prime hp hpl hdvd (by omega)
  have hgcd : p ∣ Nat.gcd (k ^ n - 1) (l ^ n - 1) := Nat.dvd_gcd hk1 hl1
  have hgcd1 : Nat.gcd (k ^ n - 1) (l ^ n - 1) = 1 := hcop
  rw [hgcd1] at hgcd
  exact absurd (Nat.dvd_one.mp hgcd) hp.ne_one

/-- The transfer, integer form: `2 ^ ω*(n) ≤ k * l`. -/
theorem transfer {S : Finset ℕ} {n k l : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p - 1 ∣ n) (hk : 2 ≤ k) (hkl : k < l)
    (hcop : Nat.Coprime (k ^ n - 1) (l ^ n - 1)) : 2 ^ S.card ≤ k * l := by
  have hl : 2 ≤ l := by omega
  have hprod : ∏ p ∈ S, p ∣ k * l :=
    Finset.prod_primes_dvd _ (fun p hp => (hS p hp).1.prime)
      (fun p hp => prime_dvd_mul_of_coprime (hS p hp).1 (hS p hp).2 hk hl hcop)
  have h2 : ∏ _p ∈ S, (2 : ℕ) ≤ ∏ p ∈ S, p :=
    Finset.prod_le_prod (fun p hp => (hS p hp).1.two_le)
  rw [Finset.prod_const] at h2
  have hle : ∏ p ∈ S, p ≤ k * l :=
    Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) hprod
  exact le_trans h2 hle

/-- The transfer, squared form: `2 ^ ω*(n) < l ^ 2`. -/
theorem transfer_sq {S : Finset ℕ} {n k l : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p - 1 ∣ n) (hk : 2 ≤ k) (hkl : k < l)
    (hcop : Nat.Coprime (k ^ n - 1) (l ^ n - 1)) : 2 ^ S.card < l ^ 2 := by
  calc 2 ^ S.card ≤ k * l := transfer hS hk hkl hcop
    _ < l * l := mul_lt_mul_of_pos_right hkl (by omega)
    _ = l ^ 2 := (pow_two l).symm

/-- The transfer, logarithmic form: `ω*(n) * log 2 < 2 * log l`. -/
theorem transfer_log {S : Finset ℕ} {n k l : ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p - 1 ∣ n) (hk : 2 ≤ k) (hkl : k < l)
    (hcop : Nat.Coprime (k ^ n - 1) (l ^ n - 1)) :
    (S.card : ℝ) * Real.log 2 < 2 * Real.log l := by
  have h := transfer_sq hS hk hkl hcop
  have h2 : (2 : ℝ) ^ S.card < (l : ℝ) ^ 2 := by exact_mod_cast h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ S.card := by positivity
  have hlog := Real.log_lt_log hpos h2
  rw [Real.log_pow, Real.log_pow] at hlog
  simpa using hlog

end Erdos820
