module
public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel

/-! The count for fixed signed coefficients, valid in any abelian group.
We represent a map into the binary cube by the sets on which each coordinate is one. -/

@[expose] public section

open Finset
namespace Sidon

section WithGroup
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Positive set P, negative set N, coordinate subset X. -/
def signed (P N X : Finset G) : G :=
  (∑ x ∈ P ∩ X, x) - ∑ x ∈ N ∩ X, x

lemma signed_disjoint_union (P N X Y : Finset G) (h : Disjoint X Y) :
    signed P N (X ∪ Y) = signed P N X + signed P N Y := by
  have hP : Disjoint (P ∩ X) (P ∩ Y) := h.mono inter_subset_right inter_subset_right
  have hN : Disjoint (N ∩ X) (N ∩ Y) := h.mono inter_subset_right inter_subset_right
  unfold signed
  rw [inter_union_distrib_left, inter_union_distrib_left, sum_union hP, sum_union hN]
  abel

/-- Uniqueness for one coordinate. Moving the two negative sums across the
equality produces two ordinary subset sums of Q. -/
theorem signed_recover {P N Q X Y : Finset G}
    (hd : Disjoint P N) (hq : Q ⊆ P ∪ N) (hi : AddDissociated (Q : Set G))
    (hs : signed P N X = signed P N Y) (ho : X \ Q = Y \ Q) : X = Y := by
  have split (Z : Finset G) :
      signed P N Z = signed P N (Z \ Q) + signed P N (Z ∩ Q) := by
    rw [← signed_disjoint_union _ _ _ _ (by simp [Finset.disjoint_left]; grind),
        sdiff_union_inter]
  have h : signed P N (X ∩ Q) = signed P N (Y ∩ Q) := by
    rw [split X, split Y, ho] at hs
    exact add_left_cancel hs
  have he : (P ∩ (X ∩ Q)) ∪ (N ∩ (Y ∩ Q)) = (P ∩ (Y ∩ Q)) ∪ (N ∩ (X ∩ Q)) := by
    apply hi
    · change ↑(_ ∪ _ : Finset G) ⊆ (Q : Set G)
      simp only [coe_union, coe_inter]; grind
    · change ↑(_ ∪ _ : Finset G) ⊆ (Q : Set G)
      simp only [coe_union, coe_inter]; grind
    · dsimp only
      rw [sum_union (hd.mono inter_subset_left inter_subset_left),
          sum_union (hd.mono inter_subset_left inter_subset_left)]
      exact sub_eq_sub_iff_add_eq_add.mp h
  rw [Finset.disjoint_left] at hd
  ext z
  have hz := Finset.ext_iff.mp he z
  have hw := Finset.ext_iff.mp ho z
  have hqz : z ∈ Q → z ∈ P ∪ N := fun hz => hq hz
  simp only [mem_union, mem_inter, mem_sdiff] at *
  grind

end WithGroup

variable {G : Type*}

/-- All maps A → {0,1}^d, in coordinate-subset form. -/
def maps (A : Finset G) (d : ℕ) : Finset (Fin d → Finset G) :=
  Fintype.piFinset fun _ => A.powerset

@[simp] theorem mem_maps {A : Finset G} {d : ℕ} {φ : Fin d → Finset G} :
    φ ∈ maps A d ↔ ∀ i, φ i ⊆ A := by simp [maps]

@[simp] theorem card_maps (A : Finset G) (d : ℕ) :
    #(maps A d) = 2 ^ (d * A.card) := by
  simp [maps, Fintype.card_piFinset, pow_mul, Nat.mul_comm d]

variable [AddCommGroup G] [DecidableEq G]

/-- The maps satisfying a prescribed signed equation. -/
def fiber (A P N : Finset G) {d : ℕ} (g : Fin d → G) :=
  (maps A d).filter (fun φ => ∀ i, signed P N (φ i) = g i)

/-- Exact cardinality form of the fixed-coefficient bound, without real powers. -/
theorem fiber_bound {A P N Q : Finset G} {d : ℕ} (g : Fin d → G)
    (hd : Disjoint P N) (hs : Q ⊆ P ∪ N) (hi : AddDissociated (Q : Set G)) :
    #(fiber A P N g) ≤ 2 ^ (d * (A \ Q).card) := by
  rw [← card_maps]
  apply card_le_card_of_injOn (fun φ i => φ i \ Q)
  · intro φ hφ
    have ha := mem_maps.mp (mem_filter.mp hφ).1
    exact mem_maps.mpr fun i => sdiff_subset_sdiff (ha i) (Subset.refl Q)
  · intro φ hφ ψ hψ he
    funext i
    exact signed_recover hd hs hi
      (((mem_filter.mp hφ).2 i).trans ((mem_filter.mp hψ).2 i).symm) (congrFun he i)

end Sidon
