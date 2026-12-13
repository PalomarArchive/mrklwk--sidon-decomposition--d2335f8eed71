module
public import Sidon.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
An entry whose frequency bound is zero vanishes on the full finite sample space. Restrict to
the remaining entries to apply the weighted counting inequality.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- A coordinate with zero frequency must be absent throughout the finite
sample space. Discard all these coordinates before applying the count. -/
theorem counting_nonneg {A : Finset G} {k d : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    {I C Y : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (T : Finset Y) (R : Y → (Fin d → Finset G) → I → Option C)
    (P N : Y → (I → Option C) → Finset G) (g : Y → (I → Option C) → Fin d → G)
    (he : ∀ y ∈ T, ∀ φ ∈ maps A d, (P y (R y φ),N y (R y φ)) ∈ patterns A ∧
      ∀ j, signed (P y (R y φ)) (N y (R y φ)) (φ j) = g y (R y φ) j)
    (u K : I → ℝ) (hu : ∀ i, 0 ≤ u i) (hu' : ∀ i, u i ≤ 1) (hn : ∀ i, 1 ≤ K i)
    (S : Y → I → Finset C) (hS : ∀ y ∈ T, ∀ i, ((S y i).card : ℝ) ≤ K i)
    (hr : ∀ y ∈ T, ∀ φ ∈ maps A d, ∀ i, R y φ i ∈ (S y i).insertNone)
    (hc : ∀ i, (#{z ∈ T ×ˢ maps A d | R z.1 z.2 i ≠ none} : ℝ) ≤
      (↑(#(T ×ˢ maps A d)) : ℝ) * u i) :
    (d : ℝ) * log 2 * (∑ y ∈ T, ∑ φ ∈ maps A d,
      ((P y (R y φ) ∪ N y (R y φ)).card : ℝ)) ≤
      k * ((↑(#(T ×ˢ maps A d)) : ℝ) * ∑ i, cost (u i) (K i)) := by
  classical
  let J := {i // 0 < u i}
  let E (r : J → Option C) (i : I) : Option C :=
    if hi : 0 < u i then r ⟨i,hi⟩ else none
  let R' (y : Y) (φ : Fin d → Finset G) (i : J) := R y φ i.val
  have restore (y : Y) (hy : y ∈ T) (φ) (hφ : φ ∈ maps A d) :
      E (R' y φ) = R y φ := by
    funext i
    unfold E
    split
    · rfl
    · rename_i hi
      have hz := hc i
      rw [le_antisymm (le_of_not_gt hi) (hu i),mul_zero] at hz
      by_contra hn
      have hm : (y,φ) ∈ (T ×ˢ maps A d).filter (fun z => R z.1 z.2 i ≠ none) :=
        mem_filter.mpr ⟨mem_product.mpr ⟨hy,hφ⟩,Ne.symm hn⟩
      exact hz.not_gt (by exact_mod_cast card_pos.mpr ⟨_,hm⟩)
  have hj := counting hA T R' (fun y r => P y (E r)) (fun y r => N y (E r))
    (fun y r => g y (E r))
    (by intro y hy φ hφ; rw [restore y hy φ hφ]; exact he y hy φ hφ)
    (fun j : J => u j.val) (fun j => K j.val) (fun j => j.property)
    (fun j => hu' _) (fun j => hn _)
    (fun y j => S y j.val) (fun y hy j => hS y hy _) (fun y hy φ hφ j => hr y hy φ hφ _)
    (fun j => hc _)
  have hs : (∑ j : J, cost (u j.val) (K j.val)) = ∑ i, cost (u i) (K i) := by
    have hh := Fintype.sum_subtype_add_sum_subtype (fun i => 0 < u i) (fun i => cost (u i) (K i))
    have hz : (∑ j : {i // ¬0 < u i}, cost (u j.val) (K j.val)) = 0 := by
      apply sum_eq_zero
      intro j _
      rw [le_antisymm (le_of_not_gt j.property) (hu _),cost_zero]
    rw [hz,add_zero] at hh
    exact hh
  rw [←hs]
  refine le_trans (le_of_eq ?_) hj
  congr 1
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro φ hφ
  rw [restore y hy φ hφ]

end Sidon
end
