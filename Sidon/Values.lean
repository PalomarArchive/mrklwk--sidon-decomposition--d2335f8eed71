module
public import Sidon.Frequency
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
One may specify a vector either by its coordinates or by coefficients of the previously
fixed vectors. Intersect the two sets of possibilities to obtain the smaller cardinality
bound.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))

def box (n B : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset (fun _ => Icc (-(B:ℤ)) (B:ℤ))

lemma box_mem {n B : ℕ} {v : Fin n → ℤ} : v ∈ box n B ↔ ∀ j, |v j| ≤ (B:ℤ) := by
  simp only [box,Fintype.mem_piFinset,mem_Icc,abs_le]

lemma box_card (n B : ℕ) : #(box n B) = (2*B+1)^n := by
  have hc : #(Icc (-(B:ℤ)) (B:ℤ)) = 2*B+1 := by rw [Int.card_Icc]; omega
  simp [box,Fintype.card_piFinset,hc]

def form (y : Trials A d M) (a : Address A) {B : ℕ} (c : Fin B → ℤ) (z : Fin d) : ℤ :=
  ∑ b : Fin M, (if hb : b.val < B then c ⟨b.val,hb⟩ else 0) * bit (y b a) z

/-- Two bounds for the same vector. It has d bounded coordinates and it
is a linear combination of the first B vectors with bounded coefficients. -/
def values (y : Trials A d M) (l : ℕ) (a : Address A) : Finset (Contents d) :=
  Icc (-1:ℤ) 1 ×ˢ (box d (block l) ∩
    (box (block l) (block l)).image (form y a))

omit [AddCommGroup G] [DecidableEq G] in
theorem values_card (y : Trials A d M) (l : ℕ) (a : Address A) :
    ((values y l a).card : ℝ) ≤ capacity d l := by
  have he : #(Icc (-1:ℤ) 1) = 3 := by rw [Int.card_Icc]; decide
  have hs : #(box d (block l) ∩ (box (block l) (block l)).image (form y a)) ≤
      (2 * block l + 1)^min (block l) d := by
    rcases le_total (block l) d with h₁|h₁
    · rw [min_eq_left h₁,←box_card]
      exact (card_le_card inter_subset_right).trans card_image_le
    · rw [min_eq_right h₁,←box_card]
      exact card_le_card inter_subset_left
  rw [values,card_product,he,capacity]
  exact_mod_cast Nat.mul_le_mul_left 3 hs

variable [NeZero M]
include h

theorem vec_in_image {i l : ℕ} {u : Trials A d M} {a : Address A}
    (he : h.report i u l a ≠ none) (y : Trials A d M)
    (hy : ∀ b, ¬(a.2.val = i ∧ b = 0) → h.packed M u b a = y b a) :
    h.vec i u a ∈ (box (block l) (block l)).image (form y a) := by
  have hs := (h.size_bounds he).2
  rw [size,max_lt_iff] at hs
  let c (j : Fin (block l)) : ℤ :=
    if hj : j.val < M then h.rest i u a ⟨j.val,hj⟩ else 0
  refine mem_image.mpr ⟨c,box_mem.mpr ?_,?_⟩
  · intro j
    unfold c
    split
    · exact (h.rest_le _ _ _ _).trans
        ((h.ordered_le _ _ _ _).trans (Int.ofNat_le.mpr hs.2.le))
    · simp
  · funext z
    unfold form vec
    apply sum_congr rfl
    intro b _
    by_cases hb : b.val < block l
    · rw [dite_eq_left hb]
      simp only [c,dite_eq_left b.isLt,Fin.eta]
      by_cases hz : a.2.val = i ∧ b = 0
      · simp [rest,hz]
      · rw [hy b hz]
    · have ho := h.ordered_zero i u a b (hs.1.le.trans (le_of_not_gt hb))
      simp [hb,rest,ho]

theorem report_mem (i l : ℕ) (u : Trials A d M) (a : Address A) (y : Trials A d M)
    (hy : ∀ b, ¬(a.2.val = i ∧ b = 0) → h.packed M u b a = y b a) :
    h.report i u l a ∈ (values y l a).insertNone := by
  by_cases he : h.report i u l a ≠ none
  · have hl : h.occurrences i u a ≤ block l :=
      (le_max_right _ _).trans (h.size_bounds he).2.le
    rw [report,ite_eq_left ((h.report_ne _ _ _ _).mp he)]
    simp only [mem_insertNone,Option.mem_def,Option.some.injEq,forall_eq']
    exact mem_product.mpr ⟨mem_Icc.mpr (abs_le.mp (h.sign_abs i u a)),
      mem_inter.mpr ⟨box_mem.mpr (fun z => (h.vec_abs i u a z).trans (Int.ofNat_le.mpr hl)),
        h.vec_in_image he y hy⟩⟩
  · simp [not_ne_iff.mp he]

end Fails
end Sidon
end
