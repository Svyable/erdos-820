module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Absorption: the constant factor is absorbed by the `o(1)` slack

For `ε > 0`, eventually in `x`,
  `x ^ ((log φ - ε) / log log x) < (log 2 / 2) * x ^ ((log φ - ε/2) / log log x)`,
where `φ = (1 + √5) / 2`. The point is that the ratio of the two sides is
`(log 2 / 2) * x ^ ((ε/2) / log log x)`, and `x ^ ((ε/2) / log log x) → ∞`
because `log x / log log x → ∞`. This is the bookkeeping that turns
Fan–Pollack's `ω*` bound into the `H(n)` bound via the transfer
(`Erdos820.transfer_log`): the `log 2 / 2` constant is irrelevant, absorbed
by the `o(1)` slack. Pure real analysis — no GRH, no number theory.
-/

open Filter Real Asymptotics

@[expose] public section

namespace Erdos820

/-- `log x / log log x → ∞`. From `log =o (· ^ (1/2))`, eventually
`log log x ≤ (1/2) * (log x) ^ (1/2)`, so the ratio is `≥ 2 * (log x)^(1/2) → ∞`. -/
theorem tendsto_log_div_log_log_atTop :
    Tendsto (fun x : ℝ => Real.log x / Real.log (Real.log x)) atTop atTop := by
  have h1 : (fun x : ℝ => Real.log (Real.log x)) =o[atTop]
      (fun x : ℝ => (Real.log x) ^ (1 / 2 : ℝ)) :=
    (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp_tendsto
      Real.tendsto_log_atTop
  have h2 : ∀ᶠ x : ℝ in atTop,
      Real.log (Real.log x) ≤ (1 / 2) * (Real.log x) ^ (1 / 2 : ℝ) := by
    have h := h1.bound (show (0 : ℝ) < 1 / 2 by norm_num)
    filter_upwards [h, eventually_gt_atTop (Real.exp 1)] with x hx hx1
    have hlogx : 1 < Real.log x := by
      have hlt := Real.log_lt_log (Real.exp_pos 1) hx1
      rwa [Real.log_exp] at hlt
    have hllog : 0 < Real.log (Real.log x) := Real.log_pos hlogx
    have hrpow : 0 < (Real.log x) ^ (1 / 2 : ℝ) :=
      Real.rpow_pos_of_pos (by linarith) _
    rw [Real.norm_of_nonneg hllog.le, Real.norm_of_nonneg hrpow.le] at hx
    exact hx
  have h3 : Tendsto (fun x : ℝ => 2 * (Real.log x) ^ (1 / 2 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).comp
      Real.tendsto_log_atTop |>.const_mul_atTop (show (0 : ℝ) < 2 by norm_num)
  refine tendsto_atTop_mono' atTop ?_ h3
  filter_upwards [h2, eventually_gt_atTop (Real.exp 1)] with x hx hx1
  have hlogx : 1 < Real.log x := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hx1
    rwa [Real.log_exp] at hlt
  have hlogx0 : (0 : ℝ) < Real.log x := by linarith
  have hllog : 0 < Real.log (Real.log x) := Real.log_pos hlogx
  have hrpow : 0 < (Real.log x) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hlogx0 _
  -- `log x / log log x ≥ log x / ((1/2) * (log x)^(1/2)) = 2 * (log x)^(1/2)`
  have hdiv : Real.log x / Real.log (Real.log x)
      ≥ Real.log x / ((1 / 2) * (Real.log x) ^ (1 / 2 : ℝ)) := by
    apply div_le_div_of_nonneg_left hlogx0.le hllog _
    exact hx
  have heq : Real.log x / ((1 / 2) * (Real.log x) ^ (1 / 2 : ℝ))
      = 2 * (Real.log x) ^ (1 / 2 : ℝ) := by
    have hden : (0 : ℝ) < (1 / 2) * (Real.log x) ^ (1 / 2 : ℝ) :=
      mul_pos (by norm_num) hrpow
    rw [div_eq_iff hden.ne']
    have hsplit : Real.log x = (Real.log x) ^ (1 / 2 : ℝ) * (Real.log x) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hlogx0]
      norm_num
    conv_lhs => rw [hsplit]
    ring
  rw [← heq]
  exact hdiv

/-- For any `c > 0`, `x ^ (c / log log x) → ∞`. -/
theorem tendsto_rpow_div_log_log_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun x : ℝ => x ^ (c / Real.log (Real.log x))) atTop atTop := by
  have h : Tendsto (fun x : ℝ => c * (Real.log x / Real.log (Real.log x))) atTop atTop :=
    tendsto_log_div_log_log_atTop.const_mul_atTop hc
  have h2 : Tendsto (fun x : ℝ => Real.exp (c * (Real.log x / Real.log (Real.log x))))
      atTop atTop := Real.tendsto_exp_atTop.comp h
  apply h2.congr'
  filter_upwards [eventually_gt_atTop (Real.exp 1)] with x hx
  have hx0 : (0 : ℝ) < x := by linarith [Real.exp_pos 1]
  have hlogx : 1 < Real.log x := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hx
    rwa [Real.log_exp] at hlt
  have hllog : (0 : ℝ) < Real.log (Real.log x) := Real.log_pos hlogx
  rw [Real.rpow_def_of_pos hx0]
  congr 1
  field_simp

/-- The absorption inequality: eventually,
`x ^ ((log φ - ε) / log log x) < (log 2 / 2) * x ^ ((log φ - ε/2) / log log x)`. -/
theorem eventually_absorption {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (x : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε) / Real.log (Real.log x))
        < (Real.log 2 / 2) * x ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2)
          / Real.log (Real.log x)) := by
  have h2 : ∀ᶠ x : ℝ in atTop,
      (2 / Real.log 2 : ℝ) < x ^ ((ε / 2) / Real.log (Real.log x)) :=
    (tendsto_rpow_div_log_log_atTop (by linarith : (0 : ℝ) < ε / 2)).eventually_gt_atTop _
  filter_upwards [h2, eventually_gt_atTop (Real.exp 1)] with x hx hx1
  have hx0 : (0 : ℝ) < x := by linarith [Real.exp_pos 1]
  have hlogx : 1 < Real.log x := by
    have hlt := Real.log_lt_log (Real.exp_pos 1) hx1
    rwa [Real.log_exp] at hlt
  have hllog : (0 : ℝ) < Real.log (Real.log x) := Real.log_pos hlogx
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hA : (0 : ℝ) < x ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2)
      / Real.log (Real.log x)) := Real.rpow_pos_of_pos hx0 _
  have hB : (0 : ℝ) < x ^ ((ε / 2) / Real.log (Real.log x)) :=
    Real.rpow_pos_of_pos hx0 _
  have hsplit : (x : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε) / Real.log (Real.log x))
      = (x : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2) / Real.log (Real.log x))
        / x ^ ((ε / 2) / Real.log (Real.log x)) := by
    rw [← Real.rpow_sub hx0]
    congr 1
    field_simp
    ring
  rw [hsplit, div_lt_iff₀ hB]
  have h1 : (1 : ℝ) < (Real.log 2 / 2) * x ^ ((ε / 2) / Real.log (Real.log x)) := by
    have hlt : (Real.log 2 / 2) * (2 / Real.log 2 : ℝ)
        < (Real.log 2 / 2) * x ^ ((ε / 2) / Real.log (Real.log x)) :=
      mul_lt_mul_of_pos_left hx (by positivity)
    have heq : (Real.log 2 / 2) * (2 / Real.log 2 : ℝ) = 1 := by
      field_simp
    rwa [heq] at hlt
  calc x ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2) / Real.log (Real.log x))
      = x ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2) / Real.log (Real.log x)) * 1 :=
        (mul_one _).symm
    _ < x ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2) / Real.log (Real.log x))
        * ((Real.log 2 / 2) * x ^ ((ε / 2) / Real.log (Real.log x))) :=
        mul_lt_mul_of_pos_left h1 hA
    _ = (Real.log 2 / 2) * x ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2)
        / Real.log (Real.log x)) * x ^ ((ε / 2) / Real.log (Real.log x)) := by ring

/-- The absorption inequality along natural numbers. -/
theorem eventually_absorption_nat {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop,
      ((n : ℝ)) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε) / Real.log (Real.log (n : ℝ)))
        < (Real.log 2 / 2) * (n : ℝ) ^ ((Real.log ((1 + Real.sqrt 5) / 2) - ε / 2)
          / Real.log (Real.log (n : ℝ))) :=
  tendsto_natCast_atTop_atTop.eventually (eventually_absorption hε)

end Erdos820
