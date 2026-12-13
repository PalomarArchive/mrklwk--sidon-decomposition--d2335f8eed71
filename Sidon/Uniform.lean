module
public import Sidon.Values
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Exchange an independent assignment with the designated entries of the reordered array. This
operation is an involution, so the average over all assignments gives the original uniform
average.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
variable [NeZero M]

def row (q : Fin (A.card+1)) (y : Trials A d M) (z : Fin d) :=
  A.filter fun x => ∃ hx : x ∈ A, y 0 (⟨x,hx⟩,q) z = true

def writeRow (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) :
    Trials A d M :=
  fun b a => if a.2 = q ∧ b = 0 then assignment φ a.1.val else y b a

omit [AddCommGroup G] in
lemma row_mem (q : Fin (A.card+1)) (y : Trials A d M) : row q y ∈ maps A d :=
  mem_maps.mpr fun _ => filter_subset _ _

omit [AddCommGroup G] in
lemma read_write (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G)
    (hφ : φ ∈ maps A d) : row q (writeRow q y φ) = φ := by
  funext z
  ext x
  by_cases hx : x ∈ A
  · simp [row,writeRow,hx,assignment]
  · have hh : x ∉ φ z := fun hm => hx (mem_maps.mp hφ z hm)
    simp [row,hx,hh]

omit [AddCommGroup G] in
lemma write_back (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) :
    writeRow q (writeRow q y φ) (row q y) = y := by
  funext b a z
  obtain ⟨x,j⟩ := a
  by_cases he : j = q ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := he
    simp [writeRow,assignment,row,x.property]
  · simp [writeRow,he]

include h
def draw (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) : Trials A d M :=
  (h.packed M).symm (writeRow q y φ)

/-- Varying the distinguished assignment and the rest of the array independently
gives the uniform measure on the original repetitions. -/
theorem uniform (q : Fin (A.card+1)) (F : Trials A d M → ℝ) :
    (∑ y : Trials A d M, ∑ φ ∈ maps A d, F (h.draw q y φ)) =
      ((↑(#((univ : Finset (Trials A d M)) ×ˢ maps A d))) : ℝ) * 𝔼 u, F u := by
  let T := (univ : Finset (Trials A d M)) ×ˢ maps A d
  let e := fun p : Trials A d M × (Fin d → Finset G) => (writeRow q p.1 p.2,row q p.1)
  have em (p) (_ : p ∈ T) : e p ∈ T :=
    mem_product.mpr ⟨mem_univ _,row_mem _ _⟩
  have ei (p) (hp : p ∈ T) : e (e p) = p :=
    Prod.ext (write_back _ _ _) (read_write _ _ _ (mem_product.mp hp).2)
  calc
    _ = ∑ p ∈ T, F (h.draw q p.1 p.2) := by rw [sum_product]
    _ = ∑ p ∈ T, F ((h.packed M).symm p.1) :=
      sum_bij' (fun p _ => e p) (fun p _ => e p) em em ei ei (fun _ _ => rfl)
    _ = _ := by
      unfold T
      rw [sum_product,card_product,card_univ,Nat.cast_mul,mul_comm (Fintype.card _ : ℝ),
        mul_assoc,Fintype.card_mul_expect]
      simp only [sum_const,nsmul_eq_mul,←Finset.mul_sum,Equiv.sum_comp]

theorem draw_at (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G) (x : ↥A) :
    h.packed M (h.draw q y φ) 0 (x,q) = assignment φ x.val := by
  simp [draw,writeRow]

theorem draw_other (q : Fin (A.card+1)) (y : Trials A d M) (φ : Fin d → Finset G)
    (a : Address A) (b : Fin M) (hb : ¬(a.2.val = q.val ∧ b = 0)) :
    h.packed M (h.draw q y φ) b a = y b a := by
  have hn : ¬(a.2 = q ∧ b = 0) := fun he => hb ⟨congrArg Fin.val he.1,he.2⟩
  simp [draw,writeRow,hn]

end Fails
end Sidon
end
