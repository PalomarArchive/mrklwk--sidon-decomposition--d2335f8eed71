module
public import Sidon.Ordered
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
The first coordinates of the recorded pairs give the two sets of signs. The remaining
coordinates give the right hand side of the signed equation. Its support size is exactly the
quantity estimated in the repetition argument.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))

abbrev Contents (d : ℕ) := ℤ × (Fin d → ℤ)

def part (q : Fin (A.card+1)) (D : Address A → Contents d) (k : ℤ) :=
  A.filter fun x => ∃ hx : x ∈ A, (D (⟨x,hx⟩,q)).1 = k

def target (D : Address A → Contents d) (z : Fin d) : G :=
  -∑ x : ↥A, ∑ j : Fin (A.card+1), (D (x,j)).2 z • x.val

omit [AddCommGroup G] in
lemma mem_part (q : Fin (A.card+1)) (D : Address A → Contents d) (k : ℤ) (x : ↥A) :
    x.val ∈ part q D k ↔ (D (x,q)).1 = k := by
  simp [part,x.property]

omit [AddCommGroup G] in
lemma part_sub (q : Fin (A.card+1)) (D : Address A → Contents d) (k : ℤ) :
    part q D k ⊆ A := filter_subset _ _

omit [AddCommGroup G] in
lemma parts (q : Fin (A.card+1)) (D : Address A → Contents d) :
    (part q D 1,part q D (-1)) ∈ patterns A := by
  refine mem_patterns.mpr ⟨union_subset (part_sub _ _ _) (part_sub _ _ _),disjoint_left.mpr ?_⟩
  intro x hx hy
  let a : ↥A := ⟨x,part_sub _ _ _ hx⟩
  have e := (mem_part q D 1 a).mp hx
  have f := (mem_part q D (-1) a).mp hy
  omega

omit [AddCommGroup G] in
lemma card_by_ind (S : Finset G) (hs : S ⊆ A) :
    (S.card : ℝ) = ∑ x : ↥A, ind (x.val ∈ S) := by
  change _ = ∑ x ∈ A.attach, ind (x.val ∈ S)
  rw [sum_attach A (fun x => ind (x ∈ S))]
  trans ∑ x ∈ A, if x ∈ S then (1:ℝ) else 0
  · rw [sum_ite_mem,inter_eq_right.mpr hs]
    simp
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [hx]

lemma sum_over (S : Finset G) (hs : S ⊆ A) :
    (∑ x ∈ S, x) = ∑ x : ↥A, if x.val ∈ S then x.val else 0 := by
  change _ = ∑ x ∈ A.attach, if x.val ∈ S then x.val else 0
  rw [sum_attach A (fun x => if x ∈ S then x else 0),sum_ite_mem,inter_eq_right.mpr hs]

lemma signed_parts (q : Fin (A.card+1)) (D : Address A → Contents d)
    (hd : ∀ a, |(D a).1| ≤ 1) (φ : Fin d → Finset G) (z : Fin d) :
    signed (part q D 1) (part q D (-1)) (φ z) =
      ∑ x : ↥A, ((D (x,q)).1 * bit (assignment φ x.val) z) • x.val := by
  unfold signed
  rw [sum_over _ (inter_subset_left.trans (part_sub q D 1)),
    sum_over _ (inter_subset_left.trans (part_sub q D (-1))),←sum_sub_distrib]
  apply sum_congr rfl
  intro x _
  have he := abs_le.mp (hd (x,q))
  have h0 : (D (x,q)).1 = 1 ∨ (D (x,q)).1 = -1 ∨ (D (x,q)).1 = 0 := by omega
  rcases h0 with e|e|e <;> by_cases hx : x.val ∈ φ z <;>
    simp [mem_part,bit,assignment,hx,e]

variable [NeZero M]
include h

theorem card_parts (q : Fin (A.card+1)) (u : Trials A d M) :
    (↑(#(part q (h.payload q.val u) 1 ∪ part q (h.payload q.val u) (-1))) : ℝ) =
      h.support q.val u := by
  rw [card_by_ind _ (union_subset (part_sub _ _ _) (part_sub _ _ _))]
  apply sum_congr rfl
  intro x _
  simp only [mem_union,mem_part,payload,←h.sign_ne]
  have := abs_le.mp (h.sign_abs q.val u (x,q))
  congr 1
  exact propext (by omega)

/-- After the other entries of the array have been fixed, the recorded data
determine a signed equation for each coordinate of the remaining assignment. -/
theorem recover (q : Fin (A.card+1)) (u : Trials A d M) (φ : Fin d → Finset G)
    (he : ∀ x : ↥A, h.packed M u 0 (x,q) = assignment φ x.val) (z : Fin d) :
    signed (part q (h.payload q.val u) 1) (part q (h.payload q.val u) (-1)) (φ z) =
      target (h.payload q.val u) z := by
  rw [signed_parts _ _ (h.sign_abs q.val u)]
  unfold target
  apply eq_neg_of_add_eq_zero_left
  have hz : (∑ b : Fin M, ∑ x : ↥A, ∑ j : Fin (A.card+1),
      (h.coeff q.val j.val (u b) x.val * bit (u b (x,j)) z) • x.val) = (0 : G) :=
    sum_eq_zero (fun b _ => h.aggregate (u b) q.val z)
  simp_rw [sum_comm (s := (univ : Finset (Fin M)))] at hz
  rw [←hz,←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq (j : Fin (A.card+1)) :
      (∑ b, (h.coeff q.val j.val (u b) x.val * bit (u b (x,j)) z) • x.val) =
        (h.sign q.val u (x,j) * bit (h.packed M u 0 (x,j)) z) • x.val +
        h.vec q.val u (x,j) z • x.val := by
    rw [←Finset.sum_smul,←add_smul]
    exact congrArg (fun c : ℤ => c • x.val) (h.decompose q.val u (x,j) z)
  simp_rw [eq,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem q (mem_univ _),he]
  · rfl
  · intro j _ hj
    simp [sign,show j.val ≠ q.val from fun e => hj (Fin.ext e)]

end Fails
end Sidon
end
