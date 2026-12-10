module

public import Mathlib
public import Challenge
public import Erdos820.Transfer
public import Erdos820.Absorption

/-! # Erdős Problem 820: assembly

The proof of `c_H ≥ log φ` is the assembly of two pieces:

1. **Fan–Pollack** (`fan_pollack_grh` in `Challenge.lean`, sorry-marked):
   for every `ε > 0`, infinitely many `n` satisfy
   `ω*(n) > n ^ ((log φ - ε) / log log n)`. Formalizing this from the
   paper is the missing analytic input (multi-thousand lines: the
   explicit-formula / zero-counting core; see
   `research/FAN-POLLACK-DECOMPOSITION.md`).
2. **Transfer** (`Erdos820.transfer_log`, PROVED in `Erdos820/Transfer.lean`,
   axiom-clean): at any `n` with attaining pair `(k, H n)`,
   `ω*(n) * log 2 < 2 * log H(n)`.

The third piece, the **absorption**, is PROVED in
`Erdos820/Absorption.lean` (`eventually_absorption_nat`, axiom-clean):
the constant factor `log 2 / 2` is absorbed by the `o(1)` slack, i.e. for
large `n`,
`(log 2 / 2) * n ^ ((log φ - ε/2) / log log n) > n ^ ((log φ - ε) / log log n)`,
and `exp` is monotone. `golden_ratio_lower_of_fan_pollack` below is
WRITTEN from these proved pieces, so 820 is reduced to exactly one
hypothesis, `fan_pollack_grh` — but this file's own elaboration is NOT
yet verified (the olean-chain check starved on a loaded cell, Dec 8;
re-run on a quiet cell before claiming the assembly).
-/

@[expose] public section

open Filter

namespace Erdos820

/-- For `n ≥ 1` the minimum defining `H(n)` is attained.
Transplanted verbatim from Formal Conjectures `820.lean` (Apache-2.0),
where it is proved. -/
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

/-- Assembly: Fan–Pollack plus the transfer give `c_H ≥ log φ`.
The hypothesis is exactly `fan_pollack_grh` from `Challenge.lean`.
Written from the proved absorption (`eventually_absorption_nat` in
`Erdos820/Absorption.lean`), so 820 is reduced to exactly this one
hypothesis. This file's elaboration is NOT yet verified (olean-chain
check starved Dec 8; re-run on a quiet cell). -/
theorem golden_ratio_lower_of_fan_pollack
    (hFP : ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      (n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε) / Real.log (Real.log (n : ℝ)))
        < (omegaStar n : ℝ)) :
    ∀ ε > (0 : ℝ), ∃ᶠ n : ℕ in atTop,
      Real.exp ((n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε)
        / Real.log (Real.log (n : ℝ)))) < (H n : ℝ) := by
  intro ε hε
  -- Step 1: Fan–Pollack at `ε / 2` gives infinitely many `n` with
  -- `ω*(n) > n ^ ((log φ - ε/2) / log log n)`.
  have hFP' := hFP (ε / 2) (by linarith)
  -- Step 2: absorption, eventually in `n` (proved in `Absorption.lean`).
  have habs := eventually_absorption_nat hε
  -- Step 3: intersect the Fan–Pollack sequence with the absorption
  -- range and with `n ≥ 1`.
  have hfreq : ∃ᶠ n : ℕ in atTop,
      (((n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2)
          / Real.log (Real.log (n : ℝ))) < (omegaStar n : ℝ))
        ∧ ((n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε)
          / Real.log (Real.log (n : ℝ)))
          < (Real.log 2 / 2) * (n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2)
            / Real.log (Real.log (n : ℝ)))))
        ∧ 1 ≤ n :=
    (hFP'.and_eventually habs).and_eventually (eventually_ge_atTop 1)
  refine hfreq.mono fun n hn => ?_
  obtain ⟨⟨hfp, hab⟩, hn1⟩ := hn
  -- Step 4: at such an `n`, `H_spec` gives `k` with `2 ≤ k < H n` and
  -- `gcd (k^n - 1) (H n)^n - 1) = 1`; `transfer_log` with
  -- `S = omegaStarSet n` gives `ω*(n) * log 2 < 2 * log (H n)`.
  obtain ⟨k, hk2, hkH, hcop⟩ := H_spec hn1
  have htr := transfer_log (S := omegaStarSet n) (fun p hp => omegaStarSet_spec hp)
    hk2 hkH hcop
  have hHpos : (0 : ℝ) < (H n : ℝ) := by
    have hpos : 0 < H n := by omega
    exact_mod_cast hpos
  have hlog : (n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε)
        / Real.log (Real.log (n : ℝ))) < Real.log (H n) := by
    have h1 : (omegaStar n : ℝ) * Real.log 2 < 2 * Real.log (H n) := htr
    have h2 : (Real.log 2 / 2) * (omegaStar n : ℝ) < Real.log (H n) := by linarith
    have hlog2pos : (0 : ℝ) < Real.log 2 / 2 :=
      div_pos (Real.log_pos (by norm_num)) (by norm_num)
    have h3 : (Real.log 2 / 2) * (n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2)
          / Real.log (Real.log (n : ℝ)))
        < (Real.log 2 / 2) * (omegaStar n : ℝ) :=
      mul_lt_mul_of_pos_left hfp hlog2pos
    linarith
  -- Step 5: `exp` is monotone, and `exp (log (H n)) = H n`.
  calc Real.exp ((n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε)
        / Real.log (Real.log (n : ℝ))))
      < Real.exp (Real.log (H n)) := Real.exp_lt_exp.mpr hlog
    _ = (H n : ℝ) := Real.exp_log hHpos

end Erdos820
