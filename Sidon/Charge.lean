module
public import Sidon.Process
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Compare the weighted number of occurrences at each level with the gain at the level chosen
for advancement. Summing over time gives the estimate used in the selection argument.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace Sidon.Process
variable {G Ω : Type*} [DecidableEq G] (p : Process G Ω)

/-- A sum over outcomes with a prescribed selected level can equivalently
be evaluated point by point. -/
theorem count_weight (t i j : ℕ) (f : G → ℝ) :
    ∑ x ∈ p.A, p.count t i j x * f x =
    ∑ w ∈ p.W, if p.chosen t w = i then ∑ x ∈ p.layer t w j, f x else 0 := by
  unfold count
  simp_rw [Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun w hw => ?_
  by_cases hc : p.chosen t w = i
  · simp only [hc, true_and, ite_true, ite_mul, one_mul, zero_mul]
    rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (p.layer_subset hw t j)]
  · simp [hc]

theorem compare (t n i j : ℕ) (ht : t ≤ n) {w : Ω} (hw : w ∈ p.W)
    (hc : p.chosen t w = i) :
    (8:ℝ)^i * (∑ x ∈ p.layer t w j, 1 / √(p.reach n j x)) ≤
      8^j * (∑ x ∈ p.layer t w i, 1 / √(p.reach t i x)) := by
  by_cases hj : (p.layer t w j).Nonempty
  · obtain ⟨x,hx⟩ := hj
    obtain ⟨hx,hj⟩ := mem_filter.mp hx
    have hm := (p.choice_spec hw t).2 j (mem_image.mpr ⟨x,hx,hj⟩)
    rw [hc] at hm
    unfold score at hm
    have h := (div_le_div_iff₀ (by positivity : 0 < (8:ℝ)^j)
      (by positivity : 0 < (8:ℝ)^i)).mp hm
    rw [mul_comm _ ((8:ℝ)^i), mul_comm _ ((8:ℝ)^j)] at h
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply sum_le_sum
    intro y hy
    exact div_le_div_of_nonneg_left zero_le_one
      (sqrt_pos_of_pos (p.reach_pos hw hy)) (sqrt_le_sqrt (p.reach_mono ht j y))
  · rw [not_nonempty_iff_eq_empty.mp hj, sum_empty, mul_zero]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => by positivity)

theorem charge (t n i j : ℕ) (ht : t ≤ n) :
    (8:ℝ)^i * (∑ x ∈ p.A, p.count t i j x * (1 / √(p.reach n j x))) ≤
      8^j * (∑ x ∈ p.A, p.count t i i x * (1 / √(p.reach t i x))) := by
  rw [p.count_weight, p.count_weight, mul_sum, mul_sum]
  apply sum_le_sum
  intro w hw
  split
  · exact p.compare t n i j ht hw ‹_›
  · simp

private lemma sqrt_increment {a b c : ℝ} (ha : 0 ≤ a) (hb : a ≤ b) (hc : b ≤ c) :
    (b-a) * (1 / √c) ≤ 2 * (√b - √a) := by
  have hab := sqrt_le_sqrt hb
  have hbc := sqrt_le_sqrt hc
  rcases (ha.trans (hb.trans hc)).eq_or_lt with h | h
  · rw [← h]; simp; linarith
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (sqrt_pos_of_pos h)]
  have hmul := mul_nonneg (sub_nonneg.mpr hab)
    (show 0 ≤ 2 * √c - (√b + √a) by linarith)
  nlinarith only [hmul, sq_sqrt ha, sq_sqrt (ha.trans hb)]

theorem step_potential (t i : ℕ) :
    (∑ x ∈ p.A, p.count t i i x * (1 / √(p.reach t i x))) ≤
      2 * (p.S (t+1) (i+1) - p.S t (i+1)) := by
  unfold S
  rw [← sum_sub_distrib, mul_sum]
  refine sum_le_sum fun x _ => ?_
  have h := sqrt_increment (p.reach_nonneg t (i+1) x)
    (p.reach_mono (Nat.le_succ t) (i+1) x) (p.reach_prev t i x)
  rw [reach_succ, add_sub_cancel_left] at h
  rw [reach_succ]
  exact h

/-- The comparison at each retained step telescopes after summing over time. -/
theorem weighted_occ (n i j : ℕ) :
    (8:ℝ)^i * (∑ x ∈ p.A, p.occ n i j x * (1 / √(p.reach n j x))) ≤
      8^j * (2 * p.S n (i+1)) := by
  unfold occ
  simp_rw [Finset.sum_mul]
  rw [sum_comm, mul_sum]
  calc
    _ ≤ ∑ t ∈ range n, (8:ℝ)^j * (2 * (p.S (t+1) (i+1) - p.S t (i+1))) := by
      refine sum_le_sum fun t ht => ?_
      exact (p.charge t n i j (mem_range.mp ht).le).trans
        (mul_le_mul_of_nonneg_left (p.step_potential t i) (by positivity))
    _ = _ := by
      rw [← mul_sum]
      simp_rw [← Finset.mul_sum, sum_range_sub (fun t => p.S t (i+1))]
      simp [S,reach,visits,height]

end Sidon.Process
end
