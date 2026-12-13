module
public import Sidon.Normalize
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Sum the bounds on the occurrence probabilities over the levels. The estimates supplied by
selection control the two sides of the selected level separately.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

def gap (i j : ℕ) := (i-j)+(j-i)

private def remSum (i j : ℕ) : ℝ :=
  if i ≤ j then 4*(3/4:ℝ)^(j-i) else 7-3*(3/4:ℝ)^(i-j)

private theorem rem_le (i j : ℕ) : 0 ≤ remSum i j ∧ remSum i j ≤ 7 := by
  have h (m : ℕ) := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num) (n := m)
  unfold remSum
  split
  · constructor
    · positivity
    · linarith [h (j-i)]
  · constructor
    · linarith [h (i-j)]
    · exact sub_le_self _ (by positivity)

theorem geom_levels (i n : ℕ) :
    (∑ j ∈ range n, (3/4:ℝ)^(gap i j)) ≤ 7 := by
  have h (j : ℕ) : (3/4:ℝ)^gap i j = remSum i j - remSum i (j+1) := by
    unfold gap remSum
    split_ifs with h1 h2
    · rw [Nat.sub_eq_zero_of_le h1, zero_add,show j+1-i = (j-i)+1 by omega,pow_succ]
      ring
    · omega
    · rw [show i = j+1 by omega]
      simp
      norm_num
    · rw [show j-i = 0 by omega,add_zero,show i-j = i-(j+1)+1 by omega,pow_succ]
      ring
  simp_rw [h]
  rw [sum_range_sub']
  exact (sub_le_self _ (rem_le i n).1).trans (rem_le i 0).2

private theorem decay {l r : ℕ} (h : l ≤ r) :
    (1/2:ℝ)^r ≤ (3/4:ℝ)^(r+l) := by
  calc
    _ ≤ ((3/4:ℝ)^2)^r := pow_le_pow_left₀ (by norm_num) (by norm_num) r
    _ ≤ _ := by
      rw [← pow_mul]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

lemma two_scales {r l : ℕ} {B U : ℝ} (hb : 0 ≤ B)
    (h₁ : (2:ℝ)^r * U ≤ B) (h₂ : 4^l * U ≤ 2^r * B) :
    U ≤ B * (3/4)^l * (3/4)^r := by
  rcases le_total l r with h | h
  · calc
      _ ≤ B * (1/2)^r := by
        rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity),mul_comm]
        exact h₁
      _ ≤ _ := by rw [mul_assoc,← pow_add,add_comm l]; gcongr; exact decay h
  · calc
      _ ≤ B * (1/2)^l := by
        rw [div_pow,one_pow,← mul_div_assoc,mul_one,le_div_iff₀ (by positivity)]
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^l)
        calc
          _ = (4:ℝ)^l * U := by
            rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]; ring
          _ ≤ _ := h₂
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h) hb
      _ ≤ _ := by rw [mul_assoc,← pow_add]; gcongr; exact decay h

namespace Fails
variable {G V : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} [Fintype V] [Inhabited V] (h : Fails A V)
include h

def rate (i j l : ℕ) (x : G) : ℝ :=
  min (min (h.r j x) (h.m i j x)) ((h.r j x + h.m i j x)/16^l)

theorem rate_nn (i j l : ℕ) (x : G) : 0 ≤ h.rate i j l x := by
  have := h.r_nn j x
  have := h.m_nn i j x
  unfold rate
  positivity

theorem at_level {i : ℕ} (hi : h.Selected i) (j l : ℕ) :
    (∑ x : ↥A, √(h.rate i j l x.val)) ≤
      4 * h.scale i * (3/4)^l * (3/4)^(gap i j) := by
  let U := ∑ x : ↥A, √(h.rate i j l x.val)
  let R := ∑ x : ↥A, √(h.r j x.val)
  let D := ∑ x : ↥A, √(h.m i j x.val)
  have ur : U ≤ R := sum_le_sum fun x _ =>
    sqrt_le_sqrt ((min_le_left _ _).trans (min_le_left _ _))
  have um : U ≤ D := sum_le_sum fun x _ =>
    sqrt_le_sqrt ((min_le_left _ _).trans (min_le_right _ _))
  have ub : (4:ℝ)^l * U ≤ R + D := by
    unfold U R D
    rw [Finset.mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have hr := h.r_nn j x.val
    have hm := h.m_nn i j x.val
    have ha : h.rate i j l x.val ≤ (h.r j x.val + h.m i j x.val) / (4^l)^2 := by
      rw [← pow16]
      exact min_le_right _ _
    have hb := (le_div_iff₀ (by positivity)).mp ha
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_sqrt (h.rate_nn _ _ _ _)]
    nlinarith only [hb,sq_sqrt hr,sq_sqrt hm,mul_nonneg (sqrt_nonneg (h.r j x.val))
      (sqrt_nonneg (h.m i j x.val))]
  have hs := hi.2.1
  have hR : (2:ℝ)^j * R ≤ 2^i * (2 * h.scale i) := (hi.2.2 j).1
  have hD : (2:ℝ)^i * D ≤ 2^j * (2 * h.scale i) := (hi.2.2 j).2
  have hc : (2:ℝ)^i ≤ 2^j * 2^(gap i j) := by
    rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold gap; omega)
  have hd : (2:ℝ)^j ≤ 2^i * 2^(gap i j) := by
    rw [←pow_add]; exact pow_le_pow_right₀ (by norm_num) (by unfold gap; omega)
  apply two_scales (by positivity)
  · rcases le_total i j with hij | hij
    · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^i)
      rw [← mul_assoc,←pow_add,show i + gap i j = j by unfold gap; omega]
      exact (mul_le_mul_of_nonneg_left ur (by positivity : (0:ℝ) ≤ 2^j)).trans
        (hR.trans (by gcongr; linarith))
    · apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
      rw [← mul_assoc,←pow_add,show j + gap i j = i by unfold gap; omega]
      exact (mul_le_mul_of_nonneg_left um (by positivity : (0:ℝ) ≤ 2^i)).trans
        (hD.trans (by gcongr; linarith))
  · have hr : R ≤ 2^(gap i j) * (2 * h.scale i) := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^j)
      rw [←mul_assoc]
      exact hR.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    have hm : D ≤ 2^(gap i j) * (2 * h.scale i) := by
      apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^i)
      rw [←mul_assoc]
      exact hD.trans (mul_le_mul_of_nonneg_right hd (by positivity))
    exact ub.trans (by linarith)

theorem sum_levels {i : ℕ} (hi : h.Selected i) (l n : ℕ) :
    (∑ j ∈ range n, ∑ x : ↥A, √(h.rate i j l x.val)) ≤
      28 * h.scale i * (3/4)^l := by
  have hs := hi.2.1
  refine (sum_le_sum (s := range n) (fun j _ => h.at_level hi j l)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (geom_levels i n) (by positivity)).trans (le_of_eq (by ring))

end Fails
end Sidon
end
