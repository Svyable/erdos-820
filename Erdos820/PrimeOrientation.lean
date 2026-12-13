import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement

namespace Erdos820.Orientation

lemma less_first_impossible {a b c d : ℕ}
    (h : (2:ℕ)^a * 3^b = 2^c * 3^d) (hac : a < c) : False := by
  have hc : c = a+(c-a) := by omega
  rw [hc, pow_add, mul_assoc] at h
  have he := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a) h
  have hdiv : 2 ∣ (2:ℕ)^(c-a) := dvd_pow_self 2 (by omega)
  have hd := dvd_mul_of_dvd_left hdiv (3^d)
  rw [← he] at hd
  have hbad := Nat.prime_two.dvd_of_dvd_pow hd
  omega

lemma product_injective :
    Function.Injective (fun a : ℕ × ℕ => (2:ℕ)^a.1 * 3^a.2) := by
  intro a b h
  have he : a.1 = b.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with e | e
    · exact less_first_impossible h e
    · exact less_first_impossible h.symm e
  apply Prod.ext he
  change (2:ℕ)^a.1 * 3^a.2 = 2^b.1 * 3^b.2 at h
  rw [← he] at h
  exact Nat.pow_right_injective (by decide : 2 ≤ 3)
    (Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos a.1) h)

lemma pow_reduce {n d : ℕ} (h : (2:ℕ)^n ≡ 1 [MOD d]) (t : ℕ) :
    (2:ℕ)^t ≡ (2:ℕ)^(t%n) [MOD d] := by
  have hsplit : (2:ℕ)^t = 2^(t%n)*(2^n)^(t/n) := by
    rw [← pow_mul, ← pow_add, Nat.mod_add_div]
  rw [hsplit]
  simpa using (Nat.ModEq.refl ((2:ℕ)^(t%n))).mul (h.pow (t/n))

/-- A common orientation limits the whole modulus, not just each prime factor. -/
theorem modulus_lt_pow_of_orientation {d n r : ℕ} (hn : 0 < n)
    (h2 : (2:ℕ)^n ≡ 1 [MOD d]) (h3 : 3 ≡ (2:ℕ)^r [MOD d]) :
    d < (6:ℕ)^(Nat.sqrt n) := by
  let s := Nat.sqrt n
  let f : Fin (s+1) × Fin (s+1) → Fin n :=
    fun u => ⟨(u.1.val+r*u.2.val)%n, Nat.mod_lt _ hn⟩
  let g : Fin (s+1) × Fin (s+1) → ℕ :=
    fun u => (2:ℕ)^u.1.val * 3^u.2.val
  have hg (u : Fin (s+1) × Fin (s+1)) : g u ≡ (2:ℕ)^(f u).val [MOD d] := by
    change 2^u.1.val * 3^u.2.val ≡ 2^((u.1.val+r*u.2.val)%n) [MOD d]
    have h := (Nat.ModEq.refl ((2:ℕ)^u.1.val)).mul (h3.pow u.2.val)
    rw [← pow_mul, ← pow_add] at h
    exact h.trans (pow_reduce h2 _)
  have hgl (u : Fin (s+1) × Fin (s+1)) : g u ≤ (6:ℕ)^s := by
    change 2^u.1.val * 3^u.2.val ≤ 6^s
    rw [show (6:ℕ) = 2*3 by decide, mul_pow]
    exact Nat.mul_le_mul
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ u.1.isLt))
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ u.2.isLt))
  have hgp (u : Fin (s+1) × Fin (s+1)) : 0 < g u :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
  by_contra hlarge
  have hlarge' : (6:ℕ)^s ≤ d := Nat.le_of_not_gt hlarge
  have hf : Function.Injective f := by
    intro a b hab
    have he : g a ≡ g b [MOD d] := (hg a).trans (hab ▸ (hg b).symm)
    have ge : g a = g b := by
      rcases lt_trichotomy (g a) (g b) with ha | ha | ha
      · have h := he.add_le_of_lt ha
        have hpa := hgp a
        have hb := hgl b
        omega
      · exact ha
      · have h := he.symm.add_le_of_lt ha
        have hpb := hgp b
        have ha' := hgl a
        omega
    have hp : ((a.1.val,a.2.val) : ℕ × ℕ) = (b.1.val,b.2.val) :=
      product_injective ge
    exact Prod.ext (Fin.ext (congrArg Prod.fst hp)) (Fin.ext (congrArg Prod.snd hp))
  have hc := Fintype.card_le_of_injective f hf
  simp only [Fintype.card_prod, Fintype.card_fin] at hc
  have hl := Nat.lt_succ_sqrt n
  change n < (s+1)*(s+1) at hl
  omega

lemma congruence_list_prod {xs : List ℕ} {a b : ℕ}
    (hcop : xs.Pairwise Nat.Coprime)
    (hmod : ∀ x ∈ xs, a ≡ b [MOD x]) :
    a ≡ b [MOD xs.prod] := by
  induction xs with
  | nil =>
    change a % 1 = b % 1
    simp only [Nat.mod_one]
  | cons x xs ih =>
    rw [List.pairwise_cons] at hcop
    rw [List.prod_cons, ← Nat.modEq_and_modEq_iff_modEq_mul
      (Nat.coprime_list_prod_right_iff.mpr hcop.1)]
    exact ⟨hmod x (List.mem_cons_self),
      ih hcop.2 (fun y hy => hmod y (List.mem_cons.mpr (Or.inr hy)))⟩

/-- A product of pairwise-coprime divisors with one common orientation obeys
the very same square-root-exponent bound as an individual modulus. -/
theorem product_lt_pow_of_common_orientation {xs : List ℕ} {n r : ℕ} (hn : 0 < n)
    (hcop : xs.Pairwise Nat.Coprime)
    (h2 : ∀ x ∈ xs, (2:ℕ)^n ≡ 1 [MOD x])
    (h3 : ∀ x ∈ xs, 3 ≡ (2:ℕ)^r [MOD x]) :
    xs.prod < (6:ℕ)^(Nat.sqrt n) :=
  modulus_lt_pow_of_orientation hn (congruence_list_prod hcop h2)
    (congruence_list_prod hcop h3)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- A real mixed-orientation input at the prime exponent 1931. -/
theorem mixedOrientation1931 :
    Nat.Prime 1931 ∧ Nat.Coprime 3863 50207 ∧
    Nat.gcd ((2:ℕ)^1931-1) ((3:ℕ)^1931-1) = 3863*50207 ∧
    (3 ≡ (2:ℕ)^1758 [MOD 3863]) ∧ (3 ≡ (2:ℕ)^666 [MOD 50207]) := by
  decide +kernel

/-- For a nontrivial modulus and prime exponent, an orientation is unique
among exponents in the prime-length cycle. -/
theorem orientation_unique {d p r s : ℕ} (hd : 1 < d) (hp : Nat.Prime p)
    (h2 : (2:ℕ)^p ≡ 1 [MOD d]) (hr : r < p) (hs : s < p)
    (h3r : 3 ≡ (2:ℕ)^r [MOD d]) (h3s : 3 ≡ (2:ℕ)^s [MOD d]) : r = s := by
  have hz : (2 : ZMod d)^p = 1 := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr h2
  have ho : orderOf (2 : ZMod d) = p := by
    rcases (Nat.dvd_prime hp).mp (orderOf_dvd_of_pow_eq_one hz) with ho | ho
    · have hz1 := orderOf_eq_one_iff.mp ho
      have hm : 2 ≡ 1 [MOD d] :=
        (ZMod.natCast_eq_natCast_iff 2 1 d).mp (by simpa using hz1)
      have hdvd : d ∣ 2-1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2)).mp hm.symm
      have := Nat.le_of_dvd (by decide : 0 < 2-1) hdvd
      omega
    · exact ho
  have he : (2:ZMod d)^r = (2:ZMod d)^s := by
    exact_mod_cast (ZMod.natCast_eq_natCast_iff _ _ _).mpr (h3r.symm.trans h3s)
  exact pow_injOn_Iio_orderOf (show r < orderOf (2 : ZMod d) by rwa [ho])
    (show s < orderOf (2 : ZMod d) by rwa [ho]) he

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The whole common gcd at exponent 1931 does not have one orientation. -/
theorem gcd1931_no_common_orientation :
    ¬∃ r < 1931, 3 ≡ (2:ℕ)^r [MOD (3863*50207)] := by
  rintro ⟨r, hr, h⟩
  have h1 := orientation_unique (by decide : 1 < 3863) mixedOrientation1931.1
    (by decide +kernel) hr (by decide : 1758 < 1931)
    (h.of_dvd (by decide : 3863 ∣ 3863*50207)) mixedOrientation1931.2.2.2.1
  have h2 := orientation_unique (by decide : 1 < 50207) mixedOrientation1931.1
    (by decide +kernel) hr (by decide : 666 < 1931)
    (h.of_dvd (by decide : 50207 ∣ 3863*50207)) mixedOrientation1931.2.2.2.2
  omega

end Erdos820.Orientation

#print axioms Erdos820.Orientation.modulus_lt_pow_of_orientation

#print axioms Erdos820.Orientation.product_lt_pow_of_common_orientation
#print axioms Erdos820.Orientation.mixedOrientation1931

#print axioms Erdos820.Orientation.orientation_unique
#print axioms Erdos820.Orientation.gcd1931_no_common_orientation
