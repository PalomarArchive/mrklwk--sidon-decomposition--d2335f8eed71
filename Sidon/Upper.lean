module
public import Sidon.Lower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Estimate the cost of an entry with a given frequency bound. Sum over the geometric sequence
of numbers of repetitions with the same weights as in the lower bound.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

/-- A logarithmic contribution of an entry present with frequency at most u. -/
def cost (u K : ℝ) := u * (1 + log (K/u))

theorem cost_zero (K : ℝ) : cost 0 K = 0 := by simp [cost]
theorem cost_single {u : ℝ} (hu : 0 ≤ u) : cost u 1 ≤ 1 := by
  rcases hu.eq_or_lt with h | h
  · rw [← h,cost_zero]; norm_num
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < 1/u)
  unfold cost
  nlinarith only [mul_le_mul_of_nonneg_left h1 hu, mul_one_div_cancel h.ne']

theorem cost_compare {u K : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (hK : 1 ≤ K) : cost u K ≤ cost u 1 * (1 + log K) := by
  rcases hu.eq_or_lt with h | h
  · rw [← h,cost_zero,cost_zero,zero_mul]
  have h1 := log_nonneg ((one_le_div h).mpr hu')
  have hk := log_nonneg hK
  have eq : log (K/u) = log K + log (1/u) := by
    rw [← log_mul (by linarith : K ≠ 0) (by positivity),mul_one_div]
  unfold cost
  rw [eq]
  nlinarith only [mul_nonneg (mul_nonneg hu h1) hk]

private def B (x : ℝ) := if x ≤ 1 then 2*x - x*√x else 1

private lemma B_nn {x : ℝ} (hx : 0 ≤ x) : 0 ≤ B x := by
  unfold B
  split
  · rename_i h
    have hh := sqrt_le_sqrt h
    rw [sqrt_one] at hh
    nlinarith
  · norm_num

private lemma B_le {x : ℝ} (hx : 0 ≤ x) : B x ≤ 2*x := by
  unfold B
  split
  · exact sub_le_self _ (by positivity)
  · linarith

private lemma small_cost {x : ℝ} (hx : 0 ≤ x) :
    cost (x^2) 1 ≤ 4 * x * √x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]; simp [cost]
  have hy : 0 < √x := sqrt_pos_of_pos h
  have h1 := log_le_sub_one_of_pos (by positivity : 0 < (√x)⁻¹)
  have hl : log (1/x^2) = 4 * log ((√x)⁻¹) := by
    rw [one_div,log_inv,log_inv,log_pow]
    have hh := log_pow (√x) 2
    rw [sq_sqrt hx] at hh
    push_cast at *
    linarith
  have h2 : x^2 * (√x)⁻¹ = x * √x := by
    rw [← div_eq_mul_inv,div_eq_iff hy.ne',mul_assoc,mul_self_sqrt hx,pow_two]
  unfold cost
  rw [hl]
  nlinarith only [mul_le_mul_of_nonneg_left h1 (sq_nonneg x),h2,sq_nonneg x]

/-- A telescoping majorant for the contributions at successive scales. -/
private lemma cost_step {x : ℝ} (hx : 0 ≤ x) :
    cost (min 1 (x^2)) 1 ≤ 8 * (B x - B (4*x) / 4) := by
  by_cases h : 4*x ≤ 1
  · have h1 : x ≤ 1 := by linarith
    have h2 : x^2 ≤ 1 := by nlinarith
    have hs : √(4*x) = 2*√x := by
      rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4),show √(4:ℝ) = 2 from by
        rw [show (4:ℝ) = 2^2 by norm_num,sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
    rw [min_eq_right h2]
    refine (small_cost hx).trans ?_
    simp only [B,h,h1,ite_true,hs]
    nlinarith only [mul_nonneg hx (sqrt_nonneg x)]
  · refine (cost_single (by positivity : 0 ≤ min 1 (x^2))).trans ?_
    have h1 : B (4*x) = 1 := by simp [B,h]
    rw [h1]
    unfold B
    split
    · rename_i ht
      have hs := sqrt_le_sqrt ht
      rw [sqrt_one] at hs
      have hh : 1/2 ≤ √x := by nlinarith [sq_sqrt hx,sqrt_nonneg x]
      have he : 3/8 ≤ 2*x-x*√x := by
        have hh' := mul_nonneg (show 0 ≤ 2*√x-1 by linarith)
          (show 0 ≤ 3+4*√x-4*(√x)^2 by nlinarith [sqrt_nonneg x])
        rw [sq_sqrt hx] at hh'
        nlinarith only [hh',sq_sqrt hx]
      linarith
    · norm_num

theorem dyadic_cost {a K : ℝ} (ha : 0 ≤ a) (hK : 1 ≤ K) (T : ℕ) :
    (∑ t ∈ range T, cost (min 1 (16^t*a)) K / 4^t) ≤
      16 * √a * (1 + log K) := by
  let z (t : ℕ) := 4^t * √a
  let F (t : ℕ) := 8 * B (z t) / 4^t
  have hn (t : ℕ) : 0 ≤ z t := by unfold z; positivity
  have hs (t : ℕ) : cost (min 1 (16^t*a)) 1 / 4^t ≤ F t - F (t+1) := by
    have h1 : z t ^ 2 = 16^t*a := by unfold z; rw [mul_pow,sq_sqrt ha,pow16]
    have h2 : z (t+1) = 4 * z t := by unfold z; rw [pow_succ]; ring
    rw [← h1]
    apply (div_le_div_of_nonneg_right (cost_step (hn t)) (by positivity : (0:ℝ) ≤ 4^t)).trans
    unfold F
    rw [h2,pow_succ]
    exact le_of_eq (by ring)
  have hlog : 0 ≤ 1 + log K := by have := log_nonneg hK; positivity
  calc
    _ ≤ ∑ t ∈ range T, (F t - F (t+1)) * (1 + log K) := by
      apply sum_le_sum
      intro t _
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hs t) hlog)
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right
        (cost_compare (by positivity) (min_le_left _ _) hK) (by positivity)
    _ ≤ _ := by
      rw [← sum_mul,sum_range_sub']
      apply mul_le_mul_of_nonneg_right _ hlog
      refine (sub_le_self _ (div_nonneg (mul_nonneg (by norm_num) (B_nn (hn T))) (by positivity))).trans ?_
      simp only [F,z,pow_zero,one_mul,div_one]
      linarith [B_le (sqrt_nonneg a)]

end Sidon
end
