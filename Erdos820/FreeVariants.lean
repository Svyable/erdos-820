module

public import Mathlib
public import Challenge
public import Erdos820.Transfer

/-! # Erdős Problem 820: free-variant reductions

Two free variants of 820, each reduced to exactly one analytic input, with
the reduction itself proved in Lean (0 sorry, standard axioms only).

## Target 1 — `erdos_820.variants.erdos_lower` (Erdős [Er74b])

`∃ c > 0`, infinitely often `exp (n ^ (c / (log log n)^2)) < H(n)`.
fc tags it `research solved` but the body is still `sorry`; no Palomar entry.

Bridge verdict (tested firsthand, see `research/FREE-VARIANTS.md`): the
bridge hypothesis HOLDS as mathematics but the unconditional input is NOT
available in Lean. Our conditional lower bound
`exp (n ^ ((log φ - ε) / log log n)) < H(n)` (via Fan–Pollack GRH) is
strictly stronger than `erdos_lower`, so `erdos_lower` follows from ANY
`ω*` lower bound of the shape `ω*(n) > n ^ (c / (log log n)^2)` i.o.
Two such unconditional inputs exist in the literature:

* Fan–Pollack Thm 1.1 (1.4), unconditional part:
  `ω*(n) > exp (0.6736 · log 2 · log n / log log n)` i.o. — far stronger
  than needed, but its proof needs Harman's zero-free-region / zero-density
  machinery (same explicit-formula core as the GRH route, plus more);
* Erdős's original proof via Prachar (1954): infinitely many `n` have
  `> exp (c · log n / (log log n)^2)` divisors of the form `p - 1`, i.e.
  `ω*(n) > n ^ (c / (log log n)^2)` — exactly what's needed, but Prachar's
  proof is Brun-sieve + PNT, neither of which is in Mathlib.

So GRH is NOT load-bearing for `erdos_lower` in principle, but in Lean
practice the replacement inputs are both major analytic formalizations.
What IS proved here is the reduction itself:
`erdos_lower_of_prachar` — Prachar's `ω*` bound (as a hypothesis) implies
`erdos_lower`, via the proved transfer (`transfer_log`) plus a proved
comparison lemma (`eventually_rpow_comparison`). The trivial product bound
`∏ p ≥ 2 ^ ω*` already suffices — no PNT is needed for the transfer step.

## Target 2 — upper half of `log_log_exponent`

`∀ ε > 0`, eventually `H(n) < exp (n ^ ((c + ε) / log log n))`.
Mira Leung registered PALOMAR-2026-12-08-000072 for the `K(n)` version
(`two_pow_upper`, `c = log 2`, proved via `K(n) ≤ exp (50 τ(n) (log n)^2)`
for `n ≥ 16` + Wigert). Bridge verdict: the bridge is a ONE-LINE reduction.
For `n ≥ 2`, `H(n) ≤ K(n)`: the pair `(k, l) = (2, K(n))` witnesses `H(n)`
by `K`'s defining coprimality, since `K(n) ≥ 3`. Hence Mira's bound implies
the `H(n)` upper half with the SAME constant `c = log 2` — proved here as
`upper_half_of_two_pow_upper`, taking her theorem as a hypothesis. Note this
does NOT close `log_log_exponent` as a whole: that needs ONE constant `c`
for both halves, and the lower half is only known with `c = log φ`
(conditional) while the upper half comes with `c = log 2`.

The remaining gap for target 2 is therefore exactly: formalize Mira's
`K`-bound (1546-line `Proof.lean` in `miraleung/formal-conjectures-proofs`,
`erdos-820-two-pow-upper`, 0 sorry) in this repo, or import her repo.
The remaining gap for target 1 is exactly: formalize Prachar's theorem
(or Fan–Pollack (1.4)) in Lean.

`K` is copied from `FormalConjectures/ErdosProblems/820.lean` (Apache-2.0);
`H_spec` is transplanted verbatim from `Solution.lean` (same proof as fc).
-/

@[expose] public section

open Filter Real Asymptotics

namespace Erdos820

/-- `H_spec`, transplanted verbatim from `Solution.lean` (proved there; same
proof as `FormalConjectures/ErdosProblems/820.lean`, Apache-2.0). -/
theorem H_spec {n : ℕ} (hn : 1 ≤ n) :
    ∃ k : ℕ, 2 ≤ k ∧ k < H n ∧ Nat.Coprime (k ^ n - 1) (H n ^ n - 1) := by
  have hne : {l : ℕ | ∃ k : ℕ, 2 ≤ k ∧ k < l ∧ Nat.Coprime (k ^ n - 1) (l ^ n - 1)}.Nonempty := by
    obtain rfl | hn2 := hn.eq_or_lt
    · exact ⟨3, 2, le_rfl, by norm_num, by decide⟩
    · have h4 : 4 ≤ 2 ^ n :=
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn2
      refine ⟨2 ^ n - 1, 2, le_rfl, by omega, ?_⟩
      have h1 : 1 ≤ (2 ^ n - 1) ^ n := Nat.one_le_pow _ _ (by omega)
      exact Nat.Coprime.coprime_dvd_left (dvd_pow_self _ (by omega))
        ((Nat.coprime_self_sub_right h1).2 (Nat.coprime_one_right _))
  exact Nat.sInf_mem hne

/-- `K(n)` is the smallest integer `k ≥ 2` such that `(k^n-1, 2^n-1) = 1`.
Copied from `FormalConjectures/ErdosProblems/820.lean` (Apache-2.0). -/
noncomputable def K (n : ℕ) : ℕ :=
  sInf {k : ℕ | 2 ≤ k ∧ Nat.Coprime (k ^ n - 1) (2 ^ n - 1)}

/-- For `n ≥ 2` the minimum defining `K(n)` is attained. The witness
`k = 2^n - 1` always works: `(2^n-1)^n - 1` is coprime to `2^n - 1`
(same argument as `H_spec`, with the two sides swapped). -/
theorem K_spec {n : ℕ} (hn : 2 ≤ n) :
    2 ≤ K n ∧ Nat.Coprime ((K n) ^ n - 1) (2 ^ n - 1) := by
  have h4 : 4 ≤ 2 ^ n :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hne : {k : ℕ | 2 ≤ k ∧ Nat.Coprime (k ^ n - 1) (2 ^ n - 1)}.Nonempty := by
    refine ⟨2 ^ n - 1, by omega, ?_⟩
    · have h1 : 1 ≤ (2 ^ n - 1) ^ n := Nat.one_le_pow _ _ (by omega)
      have hcop : Nat.Coprime (2 ^ n - 1) ((2 ^ n - 1) ^ n - 1) :=
        Nat.Coprime.coprime_dvd_left (dvd_pow_self _ (by omega))
          ((Nat.coprime_self_sub_right h1).2 (Nat.coprime_one_right _))
      exact hcop.symm
  exact Nat.sInf_mem hne

/-- For `n ≥ 2`, `K(n) ≥ 3`: `k = 2` never works, since
`gcd (2^n - 1, 2^n - 1) = 2^n - 1 > 1`. -/
theorem three_le_K {n : ℕ} (hn : 2 ≤ n) : 3 ≤ K n := by
  obtain ⟨hK2, hKcop⟩ := K_spec hn
  have hne : K n ≠ 2 := by
    intro h
    rw [h] at hKcop
    have h1 : 2 ^ n - 1 = 1 := by
      simpa using Nat.coprime_iff_gcd_eq_one.mp hKcop
    have h4 : 4 ≤ 2 ^ n :=
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  omega

/-- The bridge for target 2: for `n ≥ 2`, `H(n) ≤ K(n)`. The pair
`(k, l) = (2, K(n))` witnesses `H(n)`: `2 < K(n)` by `three_le_K`, and
`gcd (2^n - 1, K(n)^n - 1) = 1` is `K_spec`'s coprimality, swapped. -/
theorem H_le_K {n : ℕ} (hn : 2 ≤ n) : H n ≤ K n := by
  apply Nat.sInf_le
  exact ⟨2, le_rfl, three_le_K hn, (K_spec hn).2.symm⟩

/-- Target 2, reduced: Mira Leung's `K(n)` upper bound (her theorem, taken
as a hypothesis) implies the `H(n)` upper half of `log_log_exponent` with
the SAME constant `c` — by `H_le_K`. -/
theorem upper_half_of_two_pow_upper
    (hK : ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (K n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ))))) :
    ∃ c > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (H n : ℝ) < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) := by
  obtain ⟨c, hc, hK⟩ := hK
  refine ⟨c, hc, fun ε hε => ?_⟩
  filter_upwards [hK ε hε, eventually_ge_atTop 2] with n hKn hn2
  calc (H n : ℝ) ≤ (K n : ℝ) := by exact_mod_cast H_le_K hn2
    _ < Real.exp ((n : ℝ) ^ ((c + ε) / Real.log (Real.log (n : ℝ)))) := hKn

/-- `log x / (log log x)^2 → ∞`. Same `log =o (·^(1/4))` pattern as
`tendsto_log_div_log_log_atTop` in `Absorption.lean`, with the exponent
split `1/4 + 1/4 = 1/2` instead of `1/2 + 1/2 = 1`. -/
theorem tendsto_log_div_log_log_sq_atTop :
    Tendsto (fun x : ℝ => Real.log x / Real.log (Real.log x) ^ 2) atTop atTop := by
  have h1 : (fun x : ℝ => Real.log (Real.log x)) =o[atTop]
      (fun x : ℝ => (Real.log x) ^ (1 / 4 : ℝ)) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 4 by norm_num)).comp_tendsto
      Real.tendsto_log_atTop
  have h2 : ∀ᶠ x : ℝ in atTop,
      Real.log (Real.log x) ≤ (1 / 2) * (Real.log x) ^ (1 / 4 : ℝ) := by
    have h := h1.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h, eventually_gt_atTop (Real.exp 1)] with x hx hx1
    have hlogx : 1 < Real.log x := by
      have hlt := Real.log_lt_log (Real.exp_pos 1) hx1
      rwa [Real.log_exp] at hlt
    have hllog : 0 < Real.log (Real.log x) := Real.log_pos hlogx
    have hrpow : 0 < (Real.log x) ^ (1 / 4 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_of_nonneg hllog.le, Real.norm_of_nonneg hrpow.le] at hx
    exact hx
  have h3 : Tendsto (fun x : ℝ => 4 * (Real.log x) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      Real.tendsto_log_atTop |>.const_mul_atTop (show (0 : ℝ) < 4 by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h3
  filter_upwards [h2, eventually_gt_atTop (Real.exp 1)] with x hx hx1
  have hlogx : 1 < Real.log x := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hx1
    rwa [Real.log_exp] at hlt
  have hlogx0 : (0 : ℝ) < Real.log x := by linarith
  have hllog : 0 < Real.log (Real.log x) := Real.log_pos hlogx
  have hrpow4 : 0 < (Real.log x) ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hlogx0 _
  have hrpow2 : 0 < (Real.log x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlogx0 _
  have hsq : ((Real.log x) ^ (1 / 4 : ℝ)) ^ 2 = (Real.log x) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlogx0.le]
    congr 1
    norm_num
  -- `log x / (log log x)^2 ≥ log x / ((1/2) (log x)^{1/4})^2 = 4 (log x)^{1/2}`
  have hdiv : Real.log x / Real.log (Real.log x) ^ 2
      ≥ Real.log x / ((1 / 2) * (Real.log x) ^ (1 / 4 : ℝ)) ^ 2 := by
    apply div_le_div_of_nonneg_left hlogx0.le (by positivity : (0:ℝ) < Real.log (Real.log x) ^ 2) _
    exact pow_le_pow_left₀ hllog.le hx 2
  have heq : Real.log x / ((1 / 2) * (Real.log x) ^ (1 / 4 : ℝ)) ^ 2
      = 4 * (Real.log x) ^ (1 / 2 : ℝ) := by
    have hden : ((1 / 2) * (Real.log x) ^ (1 / 4 : ℝ)) ^ 2
        = (1 / 4) * (Real.log x) ^ (1 / 2 : ℝ) := by
      rw [mul_pow, hsq]
      norm_num
    have hsplit : Real.log x = (Real.log x) ^ (1 / 2 : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hlogx0]
      norm_num
    rw [hden, div_eq_iff (mul_pos (by norm_num : (0 : ℝ) < 1 / 4) hrpow2).ne']
    conv_lhs => rw [hsplit]
    ring
  rw [← heq]
  exact hdiv

/-- The same, over `ℕ`. -/
theorem tendsto_log_div_log_log_sq_nat :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)
      atTop atTop :=
  tendsto_log_div_log_log_sq_atTop.comp tendsto_natCast_atTop_atTop

/-- The comparison that turns a `ω*` bound into `erdos_lower`: for any
`c > 0`, eventually `n ^ ((c/2) / (log log n)^2) < (log 2 / 2) * n ^ (c / (log log n)^2)`.
Equivalently (after taking logs) `-(c/2) · log n / (log log n)^2 → -∞`,
which is `tendsto_log_div_log_log_sq_nat`. -/
theorem eventually_rpow_comparison {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((c / 2) / Real.log (Real.log (n : ℝ)) ^ 2)
        < (Real.log 2 / 2) * (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2) := by
  have hL := tendsto_log_div_log_log_sq_nat
  have hneg : Tendsto
      (fun n : ℕ => -(c / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2))
      atTop atBot :=
    (tendsto_const_mul_atBot_of_neg (show -(c / 2) < 0 by linarith)).mpr hL
  have hev := hneg.eventually (eventually_lt_atBot (Real.log (Real.log 2 / 2)))
  have hlog1ev : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop 1)
  filter_upwards [hev, eventually_ge_atTop 17, hlog1ev] with n hn hn17 hlog1
  have hnR : (17 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn17
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hllog : (0 : ℝ) < Real.log (Real.log (n : ℝ)) := Real.log_pos hlog1
  have hlog2pos : (0 : ℝ) < Real.log 2 / 2 :=
    div_pos (Real.log_pos (by norm_num)) (by norm_num)
  rw [Real.rpow_def_of_pos hn0, Real.rpow_def_of_pos hn0]
  have hkey : Real.log (n : ℝ) * ((c / 2) / Real.log (Real.log (n : ℝ)) ^ 2)
      = (c / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2) := by ring
  have hkey2 : Real.log (n : ℝ) * (c / Real.log (Real.log (n : ℝ)) ^ 2)
      = c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2) := by ring
  rw [hkey, hkey2]
  have hsplit : Real.exp ((c / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2))
      = Real.exp (-(c / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2))
        * Real.exp (c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hsplit]
  have hexp : (0 : ℝ) < Real.exp (c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)) :=
    Real.exp_pos _
  have hlt : Real.exp (-(c / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2))
      < Real.log 2 / 2 := by
    have h := Real.exp_lt_exp.mpr hn
    rwa [Real.exp_log hlog2pos] at h
  calc Real.exp (-(c / 2) * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2))
        * Real.exp (c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2))
      < (Real.log 2 / 2) * Real.exp (c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)) :=
        mul_lt_mul_of_pos_right hlt hexp
    _ = (Real.log 2 / 2) * Real.exp (c * (Real.log (n : ℝ) / Real.log (Real.log (n : ℝ)) ^ 2)) :=
        rfl

/-- Target 1, reduced: Prachar's theorem — infinitely many `n` with
`ω*(n) > n ^ (c / (log log n)^2)` — implies `erdos_lower`
(`∃ c > 0`, infinitely often `exp (n ^ (c / (log log n)^2)) < H(n)`),
via the proved transfer `transfer_log` and `eventually_rpow_comparison`.
The constant halves (`c/2`) to absorb the `log 2 / 2` transfer factor.
Erdős's original argument needed PNT for `∏ p > exp ((1-o(1)) s log s)`;
the trivial `∏ p ≥ 2 ^ s` already suffices here, so no PNT is used. -/
theorem erdos_lower_of_prachar
    (hP : ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2) < (omegaStar n : ℝ)) :
    ∃ c > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2)) < (H n : ℝ) := by
  obtain ⟨c, hc, hP⟩ := hP
  refine ⟨c / 2, by linarith, ?_⟩
  have hcomp := eventually_rpow_comparison hc
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (((n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2) < (omegaStar n : ℝ))
        ∧ ((n : ℝ) ^ ((c / 2) / Real.log (Real.log (n : ℝ)) ^ 2)
          < (Real.log 2 / 2) * (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2)))
        ∧ 1 ≤ n :=
    (hP.and_eventually hcomp).and_eventually (eventually_ge_atTop 1)
  refine hfreq.mono fun n hn => ?_
  obtain ⟨⟨hp, hcmp⟩, hn1⟩ := hn
  obtain ⟨k, hk2, hkH, hcop⟩ := H_spec hn1
  have htr := transfer_log (S := omegaStarSet n) (fun p hp => omegaStarSet_spec hp)
    hk2 hkH hcop
  have h1 : (omegaStar n : ℝ) * Real.log 2 < 2 * Real.log (H n) := htr
  have hHpos : (0 : ℝ) < (H n : ℝ) := by
    have hpos : 0 < H n := by omega
    exact_mod_cast hpos
  have hlog : (n : ℝ) ^ ((c / 2) / Real.log (Real.log (n : ℝ)) ^ 2)
      < Real.log (H n) := by
    have h2 : (Real.log 2 / 2) * (omegaStar n : ℝ) < Real.log (H n) := by linarith
    have hlog2pos : (0 : ℝ) < Real.log 2 / 2 :=
      div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have h3 : (Real.log 2 / 2) * (n : ℝ) ^ (c / Real.log (Real.log (n : ℝ)) ^ 2)
        < (Real.log 2 / 2) * (omegaStar n : ℝ) :=
      mul_lt_mul_of_pos_left hp hlog2pos
    linarith
  calc Real.exp ((n : ℝ) ^ ((c / 2) / Real.log (Real.log (n : ℝ)) ^ 2))
      < Real.exp (Real.log (H n)) := Real.exp_lt_exp.mpr hlog
    _ = (H n : ℝ) := Real.exp_log hHpos

end Erdos820

#print axioms Erdos820.H_spec
#print axioms Erdos820.K_spec
#print axioms Erdos820.three_le_K
#print axioms Erdos820.H_le_K
#print axioms Erdos820.upper_half_of_two_pow_upper
#print axioms Erdos820.tendsto_log_div_log_log_sq_atTop
#print axioms Erdos820.tendsto_log_div_log_log_sq_nat
#print axioms Erdos820.eventually_rpow_comparison
#print axioms Erdos820.erdos_lower_of_prachar
