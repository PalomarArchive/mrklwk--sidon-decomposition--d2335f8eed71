module
public import Sidon.Fixed
public import Sidon.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Choose a dimension from the reciprocal density alone. Label the parts by the elements of a
finite set and apply compactness to pass from finite subsets to arbitrary sets.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

universe u

/-- The same number of parts works for all groups and for all cardinalities. -/
theorem integer_bound (k : ℕ) (hk : 0 < k) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Type u) [AddCommGroup G] (Λ : Set G),
      (∀ B : Finset G, (B : Set G) ⊆ Λ →
        ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  classical
  obtain ⟨d,_,hd⟩ := choose_dimension (16 * 16 * 28 * k) (by positivity)
  refine ⟨Fintype.card (VectorLabel d),Fintype.card_pos,?_⟩
  intro G _ Λ hΛ
  refine lift_finite_bound k _ ?_ Λ hΛ
  intro A hA
  obtain ⟨f,hf⟩ := conclude fixed hd A hA
  let e := Fintype.equivFin (VectorLabel d)
  refine ⟨fun x => e (f x),fun j => AddDissociated.subset ?_ (hf (e.symm j))⟩
  rintro x ⟨hx,hj⟩
  exact ⟨hx,e.eq_symm_apply.mpr hj⟩

theorem real_bound (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Type u) [AddCommGroup G] (Λ : Set G),
      (∀ B : Finset G, (B : Set G) ⊆ Λ →
        ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ δ * B.card ≤ (Q.card : ℝ)) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/δ)
  have hp : 0 < k := by exact_mod_cast (show (0:ℝ) < k from (by positivity : (0:ℝ) < 1/δ).trans hk)
  obtain ⟨K,hK,h⟩ := integer_bound.{u} k hp
  refine ⟨K,hK,?_⟩
  intro G _ Λ hΛ
  apply h G Λ
  intro B hB
  obtain ⟨Q,hq,hd,he⟩ := hΛ B hB
  refine ⟨Q,hq,hd,?_⟩
  have hl : (B.card : ℝ) ≤ k * (Q.card : ℝ) := calc
    _ = 1/δ * (δ * B.card) := by field_simp
    _ ≤ k * (Q.card : ℝ) := mul_le_mul hk.le he (by positivity) (by positivity)
  exact_mod_cast hl

end Sidon
end
