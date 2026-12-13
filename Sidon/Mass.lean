module
public import Sidon.Haar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
The possible frequencies are differences of subset sums. When the frequencies defining the
product are quasi-independent, its integral is one. This bounds its action on any continuous
function.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]
variable [MeasurableSpace H] [BorelSpace H]
variable [DecidableEq (Dual H)]

/-- Every frequency with a nonzero coefficient is a difference of subset sums. -/
lemma support {Q : Finset (Dual H)} {z : Dual H → ℂ} {t : ℝ} {a : Dual H}
    (hn : coeff Q z t a ≠ 0) :
    ∃ E ⊆ Q, ∃ F ⊆ Q, ∑ x ∈ E, x = a + ∑ x ∈ F, x := by
  induction Q using Finset.induction_on generalizing a with
  | empty =>
    simp [coeff_empty] at hn
    exact ⟨∅,Finset.Subset.rfl,∅,Finset.Subset.rfl,by simp [hn]⟩
  | @insert x Q hx ih =>
    rw [coeff_step hx] at hn
    by_cases ha : coeff Q z t a ≠ 0
    · obtain ⟨E,hE,F,hF,he⟩ := ih ha
      exact ⟨E,hE.trans (subset_insert x Q),F,hF.trans (subset_insert x Q),he⟩
    by_cases hb : coeff Q z t (a-x) ≠ 0
    · obtain ⟨E,hE,F,hF,he⟩ := ih hb
      refine ⟨insert x E,insert_subset_insert x hE,F,hF.trans (subset_insert x Q),?_⟩
      rw [sum_insert (fun h => hx (hE h)),he]
      abel
    have hc : coeff Q z t (a+x) ≠ 0 := by
      intro hc
      simp [not_ne_iff.mp ha,not_ne_iff.mp hb,hc] at hn
    obtain ⟨E,hE,F,hF,he⟩ := ih hc
    refine ⟨E,hE.trans (subset_insert x Q),insert x F,insert_subset_insert x hF,?_⟩
    rw [sum_insert (fun h => hx (hF h)),he,add_assoc]

theorem unit_mass {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    (z : Dual H → ℂ) (t : ℝ) : coeff Q z t 0 = 1 := by
  induction Q using Finset.induction_on with
  | empty => simp [coeff_empty]
  | @insert x Q hx ih =>
    have aux (E F : Finset (Dual H)) (hE : E ⊆ Q) (hF : F ⊆ Q)
        (he : ∑ a ∈ E, a = x + ∑ a ∈ F, a) : False := by
      have eq : E = insert x F := hd (Finset.coe_subset.mpr (hE.trans (subset_insert x Q)))
        (Finset.coe_subset.mpr (insert_subset_insert x hF))
        (by dsimp only; rw [sum_insert (fun h => hx (hF h)),he])
      exact hx (hE (eq.symm ▸ mem_insert_self _ _))
    have h1 : coeff Q z t (0-x) = 0 := by
      by_contra hn
      obtain ⟨E,hE,F,hF,he⟩ := support hn
      apply aux F E hF hE
      rw [he]
      abel
    have h2 : coeff Q z t (0+x) = 0 := by
      rw [zero_add]
      by_contra hn
      obtain ⟨E,hE,F,hF,he⟩ := support hn
      exact aux E F hE hF he
    have hd' := hd.subset (Finset.coe_subset.mpr (subset_insert x Q))
    rw [coeff_step hx,ih hd',h1,h2]
    ring

lemma integral_product {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    (z : Dual H → ℂ) (t : ℝ) : (∫ y, product Q z t y ∂mu H) = 1 := by
  have h := unit_mass hd z t
  rw [coeff_zero] at h
  exact_mod_cast h

theorem test {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (f : H → ℂ) (hf : Continuous f) {C : ℝ} (hb : ∀ y, ‖f y‖ ≤ C) :
    ‖∫ y, f y * (product Q z t y : ℂ) ∂mu H‖ ≤ C := by
  apply le_trans (norm_integral_le_integral_norm _)
  have h1 := intC (hf.mul (Complex.continuous_ofReal.comp (continuous_product Q z t)))
  refine le_trans (integral_mono h1.norm ((intR (continuous_product Q z t)).const_mul C) ?_) ?_
  · intro y
    have he := product_nn Q hz ht ht' y
    simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg he]
    exact mul_le_mul_of_nonneg_right (hb y) he
  · rw [integral_const_mul,integral_product hd,mul_one]

theorem coeff_le {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    (a : Dual H) : ‖coeff Q (fun _ => 1) 1 a‖ ≤ 1 :=
  test hd (fun _ => norm_one.le) zero_le_one le_rfl (char a)
    (continuous_char _) (fun y => (norm_char a y).le)

end Sidon.Riesz
end
