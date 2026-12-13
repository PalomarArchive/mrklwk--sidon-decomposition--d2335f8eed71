module
public import Sidon.Mass
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Use the product with all phases and the parameter equal to one to bound the other Fourier
coefficients. The recursion bounds the error after the linear term by the square of the
parameter.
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

def delta (a : Dual H) : ℂ := if a = 0 then 1 else 0

def linear (Q : Finset (Dual H)) (z : Dual H → ℂ) (a : Dual H) : ℂ :=
  ∑ x ∈ Q, (z x * delta (a-x) + conj (z x) * delta (a+x))

def major (Q : Finset (Dual H)) (a : Dual H) : ℝ := (coeff Q (fun _ => 1) 1 a).re

lemma major_step {Q : Finset (Dual H)} {x : Dual H} (hx : x ∉ Q) (a : Dual H) :
    major (insert x Q) a = major Q a + (major Q (a-x) + major Q (a+x))/2 := by
  unfold major
  rw [coeff_step hx]
  simp [div_eq_inv_mul]

omit [MeasurableSpace H] [BorelSpace H] [DecidableEq (Dual H)] in
lemma norm_step {u v w z : ℂ} {U V W t : ℝ} (ht : 0 ≤ t)
    (hz : ‖z‖ ≤ 1) (hu : ‖u‖ ≤ U) (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ W) :
    ‖u + (t:ℂ)/2 * (z*v + conj z*w)‖ ≤ U + t*((V+W)/2) := by
  refine (norm_add_le _ _).trans (add_le_add hu ?_)
  rw [norm_mul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    Complex.norm_ofNat,div_mul_eq_mul_div,←mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply mul_le_mul_of_nonneg_left _ ht
  apply (norm_add_le _ _).trans
  simp only [norm_mul,Complex.norm_conj]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hv)
    ((mul_le_of_le_one_left (norm_nonneg _) hz).trans hw)

lemma estimates {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (Q : Finset (Dual H)) (a : Dual H) :
    ‖coeff Q z t a‖ ≤ major Q a ∧
    ‖coeff Q z t a - delta a‖ ≤ t * major Q a ∧
    ‖coeff Q z t a - delta a - (t:ℂ)/2 * linear Q z a‖ ≤ t^2 * major Q a := by
  induction Q using Finset.induction_on generalizing a with
  | empty =>
    by_cases he : a = 0 <;> simp [major,coeff_empty,delta,he,linear,ht]
  | @insert x Q hx ih =>
    obtain ⟨ha,hb,hc⟩ := ih a
    obtain ⟨hm,hm',_⟩ := ih (a-x)
    obtain ⟨hp,hp',_⟩ := ih (a+x)
    rw [major_step hx,coeff_step hx]
    refine ⟨(norm_step ht (hz x) ha hm hp).trans ?_,?_,?_⟩
    · exact add_le_add le_rfl (mul_le_of_le_one_left
        (div_nonneg (add_nonneg ((norm_nonneg _).trans hm) ((norm_nonneg _).trans hp)) (by norm_num)) ht')
    · rw [add_sub_right_comm,mul_add t]
      exact norm_step ht (hz x) hb hm hp
    · have he : linear (insert x Q) z a =
          z x * delta (a-x) + conj (z x) * delta (a+x) + linear Q z a := sum_insert hx
      rw [he]
      have eq : coeff Q z t a + (t:ℂ)/2 *
            (z x*coeff Q z t (a-x) + conj (z x)*coeff Q z t (a+x)) - delta a -
            (t:ℂ)/2 * (z x * delta (a-x) + conj (z x) * delta (a+x) + linear Q z a) =
          (coeff Q z t a - delta a - (t:ℂ)/2 * linear Q z a) +
          (t:ℂ)/2 * (z x * (coeff Q z t (a-x) - delta (a-x)) +
            conj (z x) * (coeff Q z t (a+x) - delta (a+x))) := by ring
      rw [eq]
      exact (norm_step ht (hz x) hc hm' hp').trans (le_of_eq (by ring))

theorem remainder {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {a : Dual H} (ha : a ≠ 0) :
    ‖coeff Q z t a - (t:ℂ)/2 * linear Q z a‖ ≤ t^2 := by
  have he := (estimates hz ht ht' Q a).2.2
  rw [delta,ite_eq_right ha,sub_zero] at he
  exact he.trans (mul_le_of_le_one_right (sq_nonneg _)
    ((Complex.re_le_norm _).trans (coeff_le hd a)))

end Sidon.Riesz
end
