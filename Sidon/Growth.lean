module
public import Sidon.Expansion
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Select a point where the signed trigonometric polynomial is large. A common rotation makes
its value real and positive. Estimating the product at this point gives exponential growth
of the set of pairs of cardinalities and sums.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

lemma factor {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (z : ℂ) (hz : ‖z‖ = 1) :
    exp (t * z.re - 2*t^2) ≤ ‖1 + (t:ℂ) * z‖ := by
  let y := t * z.re
  have hy : |y| ≤ t := by
    unfold y
    rw [abs_mul,abs_of_pos ht]
    exact mul_le_of_le_one_right ht.le ((Complex.abs_re_le_norm z).trans_eq hz)
  have h₁ := (abs_le.mp hy).1
  have h₂ : y^2 ≤ t^2 := by
    rw [←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hy 2
  have h : 0 < 1+y := by linarith
  have he : y-2*t^2 ≤ 1 - (1+y)⁻¹ := by
    rw [le_sub_comm,inv_le_iff_one_le_mul₀ h]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1+2*y by linarith)]
  have hl := log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [log_inv] at hl
  have hlog : y-2*t^2 ≤ log (1+y) := by linarith
  refine (exp_le_exp.mpr hlog).trans ?_
  rw [exp_log h]
  simpa [y] using Complex.re_le_norm (1 + (t:ℂ) * z)

lemma align (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (u * z).re = ‖z‖ := by
  by_cases h : z = 0
  · exact ⟨1,norm_one,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨(starRingEnd ℂ) z / (‖z‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self hn]
  · rw [div_mul_eq_mul_div,Complex.conj_mul',sq,mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hn),Complex.ofReal_re]

theorem lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) (ω : Signs A) (w : Evaluation G)
    (he : 4*t*A.card ≤ ‖∑ x ∈ A, (eps ω x : ℂ) * w.val x‖) :
    exp (4*t^2*A.card) ≤ ((keys A).card : ℝ) * ∑ p ∈ keys A, (coefficient t ω p)^2 := by
  obtain ⟨u,hu,heq⟩ := align (∑ x ∈ A, (eps ω x : ℂ) * w.val x)
  let f (x : G) := (eps ω x : ℂ) * (u * w.val x)
  have hf (x : G) : ‖f x‖ = 1 := by
    simp [f,hu,w.unit,Complex.norm_real,eps_abs]
  have hs : 4*t*A.card ≤ ∑ x ∈ A, (f x).re := by
    rw [←heq,Finset.mul_sum,Complex.re_sum] at he
    simpa only [f,mul_left_comm u] using he
  have hb : exp (2*t^2*A.card) ≤ ‖poly t ω u w‖ := by
    unfold poly
    rw [norm_prod]
    refine le_trans ?_ (Finset.prod_le_prod₀ (s := A) (fun x _ => (exp_pos _).le)
      (fun x _ => factor ht ht' (f x) (hf x)))
    rw [←exp_sum,exp_le_exp,sum_sub_distrib,←Finset.mul_sum,sum_const,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left hs ht.le]
  apply le_trans _ (upper t ω hu w)
  rw [show 4*t^2*(A.card : ℝ) = (2:ℕ) * (2*t^2*A.card) by push_cast; ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le hb _

theorem keys_lower {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2)
    (h : ∀ ω : Signs A, ∃ w : Evaluation G, 4*t*A.card ≤ ‖∑ x ∈ A, (eps ω x : ℂ) * w.val x‖) :
    exp (3*t^2*A.card) ≤ (keys A).card := by
  have hh (ω : Signs A) : exp (4*t^2*A.card) ≤
      ((keys A).card : ℝ) * ∑ p ∈ keys A, (coefficient t ω p)^2 := by
    obtain ⟨w,hw⟩ := h ω
    exact lower ht ht' ω w hw
  have hv := sum_le_sum (s := univ) (fun ω _ => hh ω)
  rw [sum_const,card_univ,nsmul_eq_mul,←Finset.mul_sum,energy,mul_left_comm] at hv
  have hh := le_of_mul_le_mul_left hv (by exact_mod_cast Fintype.card_pos)
  apply le_of_mul_le_mul_right _ (exp_pos (A.card*t^2))
  rw [←exp_add,show 3*t^2*A.card + A.card*t^2 = 4*t^2*A.card by ring]
  refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa [add_comm] using add_one_le_exp (t^2)) _

end Arithmetic
end Sidon
end
