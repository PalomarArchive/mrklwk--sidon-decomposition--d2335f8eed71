module
public import Sidon.Growth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Combine the upper and lower bounds for the number of subset sums. A nonempty set avoiding
zero contains a quasi-independent singleton, which absorbs the fixed factor lost in
recording the size of a subset.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

lemma card_factor (n : ℕ) {a : ℝ} (ha : 0 < a) :
    (n:ℝ) + 1 ≤ exp (a*n + a⁻¹) := by
  rw [exp_add]
  refine le_trans ?_ (mul_le_mul (add_one_le_exp (a*n)) (add_one_le_exp a⁻¹)
    (by positivity) (by positivity))
  field_simp
  nlinarith [mul_nonneg (sq_nonneg a) (Nat.cast_nonneg (α := ℝ) n)]

def proportion (a : ℝ) := a / ((a^2)⁻¹ + a⁻¹)

lemma proportion_pos {a : ℝ} (ha : 0 < a) : 0 < proportion a := by
  unfold proportion
  positivity

theorem large_subset (h0 : (0:G) ∉ A) {a : ℝ} (ha : 0 < a)
    (hg : exp (6*a*A.card) ≤ (keys A).card) :
    ∃ Q ⊆ A, AddDissociated (Q : Set G) ∧ proportion a * A.card ≤ (Q.card : ℝ) := by
  by_cases hA : A = ∅
  · subst A
    exact ⟨∅,by simp⟩
  classical
  let D := A.powerset.filter (fun Q : Finset G => AddDissociated (Q : Set G))
  have hh : D.Nonempty := ⟨∅,by simp [D]⟩
  obtain ⟨Q,hq,hmax⟩ := D.exists_max_image Finset.card hh
  have hm (B : Finset G) (hB : B ⊆ A) (hd : AddDissociated (B : Set G)) : B.card ≤ Q.card :=
    hmax B (mem_filter.mpr ⟨mem_powerset.mpr hB,hd⟩)
  have hq' : (1:ℝ) ≤ Q.card := by
    obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr hA
    have hn : x ≠ 0 := by intro e; exact h0 (e ▸ hx)
    have he := hm {x} (singleton_subset_iff.mpr hx) (by simpa using hn)
    rw [card_singleton] at he
    exact_mod_cast he
  let b := (a^2)⁻¹
  have hb : 0 < b := by unfold b; positivity
  have ht : exp (-b) ≤ a^2 := by
    rw [exp_neg]
    calc
      _ ≤ b⁻¹ := inv_anti₀ hb (by linarith [add_one_le_exp b])
      _ = _ := inv_inv _
  have hcnt := sums_bound ha hb ht hm
  rw [keys,card_product,card_range,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at hg
  have hdim := hg.trans (mul_le_mul (card_factor A.card ha) hcnt (by positivity) (by positivity))
  rw [←exp_add,exp_le_exp] at hdim
  obtain ⟨hsub,hd⟩ := mem_filter.mp hq
  refine ⟨Q,mem_powerset.mp hsub,hd,?_⟩
  change a/(b+a⁻¹) * A.card ≤ (Q.card:ℝ)
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have hx := mul_le_mul_of_nonneg_right hq' (inv_nonneg.mpr ha.le)
  nlinarith [mul_nonneg ha.le (Nat.cast_nonneg (α := ℝ) A.card)]

theorem from_signs (h0 : (0:G) ∉ A) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (hs : ∀ ω : Signs A, ∃ w : Evaluation G, 4*t*A.card ≤ ‖∑ x ∈ A, (eps ω x : ℂ) * w.val x‖) :
    ∃ Q ⊆ A, AddDissociated (Q : Set G) ∧ proportion (t^2/2) * A.card ≤ (Q.card : ℝ) := by
  apply large_subset h0 (by positivity)
  rw [show 6*(t^2/2) = 3*t^2 by ring]
  exact keys_lower ht ht' hs

end Arithmetic
end Sidon
end
