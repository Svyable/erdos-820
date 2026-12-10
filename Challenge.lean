module public import Mathlib

/-! # Erdős Problem 820: the golden-ratio lower bound `c_H ≥ log φ`

Let `H(n)` be the smallest integer `l` such that there is some `k < l` with
`(k^n - 1, l^n - 1) = 1` (https://www.erdosproblems.com/820).
Erdős [Er74b] proved `H(n) > exp (n ^ (c / (log log n)^2))` for infinitely
many `n`, for some `c > 0`.

Fan & Pollack, *The maximal order of the shifted-prime divisor function*,
arXiv:2510.14167v1 (refereed: *Integers* 26A (2026), #A9), Theorem 1.1,
prove that under the generalized Riemann hypothesis for Dirichlet
`L`-functions, `ω*(n) > exp ((log φ + o(1)) * log n / log log n)` for
infinitely many `n`, where `ω*(n)` counts the primes `p` with `p - 1 ∣ n`
and `φ = (1 + √5) / 2`. That hypothesis is a theorem in Lean
(Alpöge's Nov 20, 2026 archive, machine-verified, certified Nov 21 by Lean
FRO + the Mathlib Initiative; Dirichlet `L`-functions only), and it enters
Fan–Pollack only through primes in progressions modulo `d ≤ x ^ (1/2) /
(log x)^3`. The transfer `log H(n) > ω*(n)` is elementary (proved in
`Erdos820/Transfer.lean`). Together they give the lower half of
`Erdos820.erdos_820.variants.log_log_exponent` with `c = log φ`,
i.e. `c_H ≥ log φ = 0.4812…`, upgrading the best unconditional constant
(`0.6736 * log 2 ≈ 0.4669`, Fan–Pollack's unconditional bound).

"Unconditional" here means: conditional only on the machine-verified
Dirichlet-GRH import. No human has read Alpöge's argument end-to-end, and
Clay still lists RH unsolved. The upper half (`c_H ≤ log 2`, Price's 2026
proof claim, unrefereed) is NOT covered here.

The combination (Fan–Pollack GRH bound + transfer) was first stated, as far
as the erdosproblems.ai card's Nov 25, 2026 search found, in Manan Gupta's
erdos-notes note (Nov 23, 2026, AI-assisted, unrefereed). No refereed
statement of the unconditional golden-ratio bound exists. The Nov 25 search
did not cover MathSciNet, zbMATH, books, or the survey literature — treat
the novelty as "appears new" until a human literature check confirms it.
-/

@[expose] public section

open Filter

namespace Erdos820

/-- `H(n)` is the smallest integer `l` such that there is some `k < l` with
`(k^n-1, l^n-1) = 1`. Copied from Formal Conjectures `820.lean` (Apache-2.0).

We take `k ≥ 2`, so that `k^n - 1 ≥ 1` for `n ≥ 1`. For `n ≥ 1` the set is
nonempty (see `H_spec`). For `n = 0` it is empty, and `H 0 = 0` by the
`sInf ∅` convention. -/
noncomputable def H (n : ℕ) : ℕ :=
  sInf {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}

/-- The set of shifted-prime divisors of `n`: primes `p` with `p - 1 ∣ n`.
Every such `p` satisfies `p ≤ n + 1` (for `n ≥ 1`), so the filter over
`range (n + 2)` captures all of them. -/
def omegaStarSet (n : ℕ) : Finset ℕ :=
  (Finset.range (n + 2)).filter (fun p => p.Prime ∧ p - 1 ∣ n)

/-- `ω*(n)`: the number of primes `p` with `p - 1 ∣ n`. -/
noncomputable def omegaStar (n : ℕ) : ℕ := (omegaStarSet n).card

/-- Every member of `omegaStarSet n` is prime with `p - 1 ∣ n`. -/
theorem omegaStarSet_spec {n : ℕ} {p : ℕ} (hp : p ∈ omegaStarSet n) :
    p.Prime ∧ p - 1 ∣ n := by
  simp only [omegaStarSet, Finset.mem_filter, Finset.mem_range] at hp
  exact hp.2

/-- Fan–Pollack Theorem 1.1, GRH-conditional part, as a hypothesis.
The `o(1)` is unpacked in the standard `ε` form: for every `ε > 0`,
infinitely many `n` satisfy `ω*(n) > n ^ ((log φ - ε) / log log n)`.
Formalizing this from the paper is the missing analytic input
(multi-thousand lines: primes in progressions, the `ω*` maximal order).
Its hypothesis — GRH for Dirichlet `L`-functions — is discharged by
Alpöge's machine-verified archive (`lsernau/grh-lean`,
`LFunction_ne_zero_of_half_lt_re`), not assumed here as an axiom. -/
theorem fan_pollack_grh : ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    (n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε) / Real.log (Real.log (n : ℝ)))
      < (omegaStar n : ℝ) := by
  sorry

/-- Main theorem: the lower half of `log_log_exponent` with `c = log φ`.
Equivalently, `c_H ≥ log φ`, where `c_H` is the limsup of
`log log H(n) * log log n / log n`. The upper half is NOT claimed. -/
theorem erdos_820_golden_ratio_lower : ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
    Real.exp ((n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε)
      / Real.log (Real.log (n : ℝ)))) < (H n : ℝ) := by
  sorry

end Erdos820
