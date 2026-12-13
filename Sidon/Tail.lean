module
public import Sidon.Levels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Bound the tail of the sum over scales uniformly in its finite upper limit. A sufficiently
large dimension then contradicts the estimate forced by failure of a partition.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

def block (l : ℕ) := 16^(l+1)

/-- Number of possible nonempty entries at one address and scale. -/
def capacity (d l : ℕ) : ℝ :=
  3 * (2 * (block l : ℝ) + 1) ^ min (block l) d

def width (d l : ℕ) := (3/4:ℝ)^l * (1 + log (capacity d l))

lemma block_pos (l : ℕ) : 0 < block l := by unfold block; positivity
lemma cap_one (d l : ℕ) : 1 ≤ capacity d l := by
  have hh : 1 ≤ (2 * (block l : ℝ) + 1) ^ min (block l) d :=
    one_le_pow₀ (by have := Nat.cast_nonneg (α := ℝ) (block l); linarith)
  unfold capacity
  linarith

lemma width_nn (d l : ℕ) : 0 ≤ width d l := by
  have := log_nonneg (cap_one d l)
  unfold width
  positivity

private lemma geom_width (l : ℕ) :
    (3/4:ℝ)^l * (l+1) ≤ 7 * (7/8)^l := by
  have h := one_add_mul_le_pow (by norm_num : (-2:ℝ) ≤ 1/6) l
  calc
    _ ≤ (3/4:ℝ)^l * (7 * (1+1/6:ℝ)^l) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      linarith
    _ = _ := by rw [mul_left_comm,←mul_pow]; norm_num

theorem width_le {d : ℕ} (hd : 0 < d) (l : ℕ) :
    width d l ≤ 168 * (7/8:ℝ)^l * min (block l : ℝ) (d : ℝ) := by
  have hb := block_pos l
  have hp : (1:ℝ) ≤ block l := by exact_mod_cast hb
  have hk : (1:ℝ) ≤ (↑(min (block l) d) : ℝ) := by
    exact_mod_cast (show 1 ≤ min (block l) d from le_min hb hd)
  have he : log (2 * (block l : ℝ) + 1) ≤ 19*(l+1) := by
    apply (log_le_log (by positivity) (show 2 * (block l : ℝ) + 1 ≤ 3 * block l by linarith)).trans
    rw [log_mul (by norm_num) (by positivity)]
    unfold block
    push_cast
    rw [log_pow]
    push_cast
    have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 16)
    have h2 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    nlinarith [Nat.cast_nonneg (α := ℝ) l]
  have hm : 1 + log (capacity d l) ≤ 24 * (l+1) * (↑(min (block l) d) : ℝ) := by
    unfold capacity
    rw [log_mul (by norm_num) (by positivity), log_pow]
    have h1 := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    have h2 := mul_le_mul_of_nonneg_left he (show 0 ≤ (↑(min (block l) d) : ℝ) by positivity)
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) l) (Nat.cast_nonneg (α := ℝ) (min (block l) d))]
  refine (mul_le_mul_of_nonneg_left hm (by positivity : (0:ℝ) ≤ (3/4:ℝ)^l)).trans ?_
  rw [← Nat.cast_min]
  nlinarith only [mul_le_mul_of_nonneg_right (geom_width l) (Nat.cast_nonneg (α := ℝ) (min (block l) d))]

lemma geom_seven (n : ℕ) : (∑ l ∈ range n, (7/8:ℝ)^l) ≤ 8 := by
  have h (l : ℕ) : (7/8:ℝ)^l = 8*(7/8:ℝ)^l - 8*(7/8:ℝ)^(l+1) := by rw [pow_succ]; ring
  calc
    _ = ∑ l ∈ range n, (8*(7/8:ℝ)^l - 8*(7/8:ℝ)^(l+1)) :=
      sum_congr rfl (fun l _ => h l)
    _ ≤ 8 := by
      rw [sum_range_sub' (fun l => 8*(7/8:ℝ)^l),pow_zero,mul_one]
      exact sub_le_self _ (by positivity)

/-- Choose the dimension once, independently of the group, sample size and
upper cutoff in the finite sums. -/
theorem choose_dimension (C : ℝ) (hc : 0 < C) :
    ∃ d : ℕ, 0 < d ∧ ∀ L : ℕ,
      C * (∑ l ∈ range L, width d l) < d * log 2 := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨m,hm⟩ := exists_pow_lt_of_lt_one
    (show 0 < log 2 / (2*C*168*8) by positivity) (by norm_num : (7/8:ℝ) < 1)
  let B := ∑ l ∈ range m, 168 * (7/8:ℝ)^l * block l
  have hB : 0 ≤ B := sum_nonneg (fun _ _ => by positivity)
  obtain ⟨d,hd⟩ := exists_nat_gt (2*C*B/log 2)
  have hd' : 0 < d := Nat.cast_pos (α := ℝ) |>.mp (lt_of_le_of_lt (by positivity) hd)
  refine ⟨d,hd',fun L => ?_⟩
  have hhead : (∑ l ∈ range m, width d l) ≤ B := by
    refine sum_le_sum fun l _ => (width_le hd' l).trans ?_
    exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
  have htail : (∑ l ∈ range L, width d (m+l)) ≤ 168 * (7/8:ℝ)^m * d * 8 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (geom_seven L) (by positivity))
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    refine (width_le hd' _).trans ?_
    apply le_trans (mul_le_mul_of_nonneg_left (min_le_right _ (d:ℝ)) (by positivity))
    rw [pow_add]
    exact le_of_eq (by ring)
  have he : (∑ l ∈ range L, width d l) ≤ ∑ l ∈ range (m+L), width d l :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun l _ _ => width_nn d l)
  rw [sum_range_add] at he
  have h1 := (div_lt_iff₀ hlog).mp hd
  have h2 := mul_lt_mul_of_pos_right ((lt_div_iff₀ (by positivity)).mp hm)
    (show (0:ℝ) < d by positivity)
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (he.trans (add_le_add hhead htail)) hc.le)
    (by linarith)

end Sidon
end
