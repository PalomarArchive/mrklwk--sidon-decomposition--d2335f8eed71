module
public import Sidon.Simultaneous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
public import Mathlib.Data.Finset.Option

/-! Weighted finite counting. The cost uses natural logarithms, so each
recovered binary coordinate contributes log 2. No independence is assumed
between the reported coordinates. -/

@[expose] public section
noncomputable section

open Finset Real
namespace Sidon

/-- Counting with a different weight for each possible record. -/
theorem log_count {α β : Type*} [DecidableEq β] (s : Finset α) (F : α → β)
    (w : β → ℝ) (r : β → ℕ) (hw : ∀ b, 0 < w b)
    (hm : ∑ b ∈ s.image F, w b ≤ 1)
    (hc : ∀ b ∈ s.image F, #{x ∈ s | F x = b} * 2 ^ r b ≤ s.card) :
    ∑ x ∈ s, ((r (F x) : ℝ) * log 2 + log (w (F x))) ≤ 0 := by
  let f (b : β) : ℝ := 2 ^ r b * w b
  have bound : ∑ x ∈ s, f (F x) ≤ (s.card : ℝ) := by
    rw [← sum_fiberwise_of_maps_to (g := F) (t := s.image F) (fun _ hx => mem_image_of_mem F hx)]
    calc
      _ ≤ ∑ b ∈ s.image F, (s.card : ℝ) * w b := by
        apply sum_le_sum
        intro b hb
        have hbr : (#{x ∈ s | F x = b} : ℝ) * 2 ^ r b ≤ (s.card : ℝ) := by
          exact_mod_cast hc b hb
        calc
          _ = ∑ _x ∈ s with F _x = b, f b :=
            sum_congr rfl fun x hx => congrArg f (mem_filter.mp hx).2
          _ ≤ _ := by
            rw [sum_const, nsmul_eq_mul]
            unfold f
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hbr (hw b).le
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_of_le_one_right (by positivity) hm
  calc
    _ ≤ ∑ x ∈ s, (f (F x) - 1) := by
      refine sum_le_sum fun x _ => ?_
      have hp := hw (F x)
      have h := log_le_sub_one_of_pos (show 0 < f (F x) by unfold f; positivity)
      rw [show f (F x) = 2 ^ r (F x) * w (F x) from rfl,
        log_mul (by positivity) hp.ne', log_pow] at h
      exact h
    _ ≤ 0 := by simpa [sum_sub_distrib] using sub_nonpos.mpr bound

/-- An absent entry receives mass 1/(1+u). The total available mass for
the N other values is u/(1+u). -/
def mass {C : Type*} (u N : ℝ) (c : Option C) : ℝ :=
  match c with
  | none => 1 / (1 + u)
  | some _ => (u / N) / (1 + u)

lemma mass_pos {u N : ℝ} (hu : 0 < u) (hn : 1 ≤ N) {C : Type*} (c : Option C) :
    0 < mass u N c := by
  cases c <;> simp only [mass] <;> positivity

lemma mass_sum {C : Type*} (S : Finset C) {u N : ℝ} (hu : 0 < u) (hn : 1 ≤ N)
    (hs : (S.card : ℝ) ≤ N) : ∑ c ∈ S.insertNone, mass u N c ≤ 1 := by
  rw [sum_insertNone]
  simp only [mass, sum_const, nsmul_eq_mul]
  have hN : 0 < N := by linarith
  have hm := mul_le_mul_of_nonneg_right hs (show 0 ≤ u / N / (1+u) by positivity)
  refine (add_le_add_right hm _).trans ?_
  field_simp
  linarith

lemma mass_cost {u N : ℝ} (hu : 0 < u) (hn : 1 ≤ N) {C : Type*} [DecidableEq C]
    (c : Option C) :
    -log (mass u N c) ≤ u + if c ≠ none then log (N / u) else 0 := by
  have h := log_le_sub_one_of_pos (show 0 < 1 + u by positivity)
  have hN : 0 < N := by linarith
  cases c with
  | none =>
    simp only [mass, one_div, log_inv, neg_neg, ne_eq, not_true_eq_false, ite_false, add_zero]
    linarith
  | some x =>
    simp only [mass, ne_eq, reduceCtorEq, not_false_eq_true, ite_true]
    rw [log_div (by positivity) (by positivity), log_div hu.ne' hN.ne', log_div hN.ne' hu.ne']
    linarith

lemma prod_mass {I C : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (u N : I → ℝ) (hu : ∀ i, 0 < u i) (hn : ∀ i, 1 ≤ N i)
    (S : I → Finset C) (hS : ∀ i, ((S i).card : ℝ) ≤ N i)
    (T : Finset (I → Option C)) (ht : ∀ t ∈ T, ∀ i, t i ∈ (S i).insertNone) :
    ∑ t ∈ T, ∏ i, mass (u i) (N i) (t i) ≤ 1 := by
  let L (i : I) := (S i).insertNone
  have sub : T ⊆ Fintype.piFinset L := fun {t} h => Fintype.mem_piFinset.mpr (ht t h)
  apply (sum_le_sum_of_subset_of_nonneg sub (fun t _ _ =>
    prod_nonneg fun i _ => (mass_pos (hu i) (hn i) (t i)).le)).trans
  rw [← prod_univ_sum L (fun i => mass (u i) (N i))]
  apply Finset.prod_le_one₀
  · intro i _
    exact sum_nonneg fun _ _ => (mass_pos (hu i) (hn i) _).le
  · intro i _
    exact mass_sum _ (hu i) (hn i) (hS i)

end Sidon
end
