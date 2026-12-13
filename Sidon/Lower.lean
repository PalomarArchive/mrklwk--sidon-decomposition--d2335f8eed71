module
public import Sidon.Average
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Choose the number of independent trials from powers of sixteen. The first trial in which a
point reaches the selected level contributes to the support if it also advances.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

lemma pow16 (m : ℕ) : (16:ℝ)^m = (4^m)^2 := by
  rw [← pow_mul,Nat.mul_comm m,pow_mul]
  norm_num

lemma threshold {r : ℝ} (hr : r ≤ 1) {T : ℕ} (hT : 1 ≤ 16^T*r) :
    ∃ t ≤ T, 1 ≤ 16^t*r ∧ 16^t*r ≤ 16 := by
  classical
  have he : ∃ t : ℕ, 1 ≤ 16^t*r := ⟨T,hT⟩
  refine ⟨Nat.find he, Nat.find_min' he hT, Nat.find_spec he, ?_⟩
  cases ht : Nat.find he with
  | zero => rw [pow_zero]; linarith
  | succ t =>
    have h := Nat.find_min he (show t < Nat.find he by omega)
    rw [pow_succ]
    linarith

lemma hit_half {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) (m : ℕ) (hm : 1 ≤ m*r) :
    1/2 ≤ 1-(1-r)^m := by
  have h : 2 ≤ (1+r)^m :=
    le_trans (by linarith : (2:ℝ) ≤ 1 + m*r) (one_add_mul_le_pow (by linarith : -2 ≤ r) m)
  have hp : 0 ≤ 1-r := by linarith
  have hq := mul_le_mul_of_nonneg_left h (pow_nonneg hp m)
  rw [← mul_pow] at hq
  have hc : ((1-r)*(1+r))^m ≤ 1 :=
    pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg r])
  linarith

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def chance (P : Ω → Prop) := 𝔼 w, ind (P w)

omit [Nonempty Ω] in
theorem chance_nn (P : Ω → Prop) : 0 ≤ chance P := expect_nonneg (fun _ _ => ind_nn _)
theorem chance_le (P : Ω → Prop) : chance P ≤ 1 :=
  expect_le univ_nonempty (fun _ _ => ind_le _)

theorem chance_size {P : Ω → Prop} (hp : 0 < chance P) {T : ℕ} (hT : Fintype.card Ω ≤ T) :
    1 ≤ (16:ℝ)^T * chance P := by
  classical
  have count : (Fintype.card Ω : ℝ) * chance P = (#{w | P w} : ℝ) := by
    unfold chance ind
    rw [Fintype.card_mul_expect,sum_boole]
  have hn := Fintype.card_pos (α := Ω)
  have h : 0 < (#{w | P w} : ℝ) := count ▸ mul_pos (by positivity) hp
  have hh : 0 < #{w | P w} := by exact_mod_cast h
  have hb : (Fintype.card Ω : ℝ) ≤ 16^T := by
    exact_mod_cast hT.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hb hp.le)
  rw [count]
  exact_mod_cast hh

def wins (P Q : Ω → Prop) (t : ℕ) : ℝ :=
  𝔼 u : Fin (16^t) → Ω, ind (first P Q u)

theorem first_lower (P Q : Ω → Prop) (hq : ∀ a, Q a → P a) {T : ℕ}
    (hT : Fintype.card Ω ≤ T) :
    chance Q / √(chance P) ≤
      8 * ∑ t ∈ range (T+1), wins P Q t / 4^t := by
  have nn (t : ℕ) : 0 ≤ wins P Q t / 4^t :=
    div_nonneg (expect_nonneg fun _ _ => ind_nn _) (by positivity)
  rcases (chance_nn P).eq_or_lt with h | h
  · rw [← h,sqrt_zero,div_zero]
    exact mul_nonneg (by norm_num) (sum_nonneg (fun t _ => nn t))
  obtain ⟨t,ht,hl,hu⟩ := threshold (chance_le P) (chance_size h hT)
  have hh := hit_half h.le (chance_le P) (16^t) (by push_cast; exact hl)
  have h1 : wins P Q t * chance P =
      (1 - (1 - chance P)^(16^t)) * chance Q := first_average _ hq
  have h2 : chance Q ≤ 2 * (wins P Q t * chance P) := by
    rw [h1]
    nlinarith only [mul_le_mul_of_nonneg_right hh (chance_nn Q)]
  have hc : 4^t * √(chance P) ≤ 4 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow,sq_sqrt h.le,← pow16]
    norm_num
    exact hu
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (single_le_sum (fun u _ => nn u) (mem_range.mpr (Nat.lt_succ_of_le ht))) (by norm_num))
  have hw : 0 ≤ wins P Q t := expect_nonneg (fun _ _ => ind_nn _)
  calc
    _ ≤ 2 * (wins P Q t * chance P) / √(chance P) :=
      div_le_div_of_nonneg_right h2 (sqrt_nonneg _)
    _ = 2 * wins P Q t * √(chance P) := by
      rw [div_eq_iff (sqrt_pos_of_pos h).ne']
      linear_combination -2 * wins P Q t * sq_sqrt h.le
    _ ≤ 8 * (wins P Q t / 4^t) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left hc hw]

end Sidon
end
