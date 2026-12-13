module
public import Sidon.Sumset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Treat signs as functions from the finite set to the two Boolean values. The products of
signs indexed by distinct subsets are orthogonal under the uniform measure.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [DecidableEq G] {A : Finset G}

abbrev Signs (A : Finset G) := ↥A → Bool

def pm (b : Bool) : ℝ := if b then 1 else -1

def eps (ω : Signs A) (x : G) : ℝ := if hx : x ∈ A then pm (ω ⟨x,hx⟩) else 1

def walsh (ω : Signs A) (E : Finset G) := ∏ x ∈ E, eps ω x

lemma eps_abs (ω : Signs A) (x : G) : |eps ω x| = 1 := by
  unfold eps pm
  split_ifs <;> norm_num

lemma walsh_prod (ω : Signs A) {E : Finset G} (hE : E ⊆ A) :
    walsh ω E = ∏ x : ↥A, if x.val ∈ E then pm (ω x) else (1:ℝ) := by
  have he : (∏ x : ↥A, if x.val ∈ E then eps ω x.val else (1:ℝ)) = walsh ω E := by
    change (∏ x ∈ A.attach, if x.val ∈ E then eps ω x.val else 1) = _
    rw [prod_attach A (fun x => if x ∈ E then eps ω x else 1),
      prod_ite_mem,inter_eq_right.mpr hE]
    rfl
  rw [←he]
  apply prod_congr rfl
  intro x _
  simp [eps,x.property]

lemma walsh_orth {E F : Finset G} (hE : E ⊆ A) (hF : F ⊆ A) :
    (∑ ω : Signs A, walsh ω E * walsh ω F) =
      if E = F then (Fintype.card (Signs A) : ℝ) else 0 := by
  by_cases he : E = F
  · subst F
    have hw (ω : Signs A) : walsh ω E * walsh ω E = 1 := by
      unfold walsh
      rw [←prod_mul_distrib]
      exact prod_eq_one fun x _ => by
        rw [←sq,←sq_abs,eps_abs,one_pow]
    simp [hw]
  rw [ite_eq_right he]
  let f (x : ↥A) (b : Bool) :=
    (if x.val ∈ E then pm b else 1) * (if x.val ∈ F then pm b else 1)
  have hh : ∃ x : ↥A, ¬(x.val ∈ E ↔ x.val ∈ F) := by
    by_contra! h
    exact he (Finset.ext (fun x => ⟨fun hx => (h ⟨x,hE hx⟩).mp hx,
      fun hx => (h ⟨x,hF hx⟩).mpr hx⟩))
  obtain ⟨x,hx⟩ := hh
  simp_rw [walsh_prod _ hE,walsh_prod _ hF,←prod_mul_distrib]
  rw [←Fintype.prod_sum f]
  apply prod_eq_zero (mem_univ x)
  rw [Fintype.sum_bool]
  by_cases hm : x.val ∈ E
  · have hn : x.val ∉ F := fun hf => hx (iff_of_true hm hf)
    simp [f,pm,hm,hn]
  · have hn : x.val ∈ F := by by_contra hf; exact hx (iff_of_false hm hf)
    simp [f,pm,hm,hn]

theorem parseval (D : Finset (Finset G)) (hD : ∀ E ∈ D, E ⊆ A) (c : Finset G → ℝ) :
    (∑ ω : Signs A, (∑ E ∈ D, c E * walsh ω E)^2) =
      Fintype.card (Signs A) * ∑ E ∈ D, (c E)^2 := by
  simp only [sq,sum_mul_sum]
  simp_rw [sum_comm (s := (univ : Finset (Signs A)))]
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro E hE
  have pair (F : Finset G) (hF : F ∈ D) :
      (∑ ω : Signs A, c E * walsh ω E * (c F * walsh ω F)) =
        c E * c F * (if E = F then (Fintype.card (Signs A) : ℝ) else 0) := by
    rw [←walsh_orth (hD E hE) (hD F hF),Finset.mul_sum]
    apply sum_congr rfl
    intros
    ring
  rw [sum_congr rfl pair]
  simp [mul_ite,hE]
  ring

end Arithmetic
end Sidon
end
