module
public import Sidon.Assemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Fix the level i to be advanced and retain precisely the steps that advance it. Sum the
corresponding signed equations, coordinate by coordinate. At level i each point can occur at
most once.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d : ℕ}
  (h : Fails A (VectorLabel d))
include h

def stepRel (w : Tape A (VectorLabel d)) (t : ℕ) :=
  h.witness (view w (h.process.height t w))

def eps (w : Tape A (VectorLabel d)) (t : ℕ) (x : G) : ℤ :=
  (if x ∈ (h.stepRel w t).pos then 1 else 0) -
    (if x ∈ (h.stepRel w t).neg then 1 else 0)

def coeff (i j : ℕ) (w : Tape A (VectorLabel d)) (x : G) : ℤ :=
  ∑ t ∈ h.times i j x w, h.eps w t x

lemma eps_abs (w : Tape A (VectorLabel d)) (t : ℕ) (x : G) :
    |h.eps w t x| ≤ 1 := by unfold eps; split_ifs <;> norm_num

lemma eps_ne {w : Tape A (VectorLabel d)} {t : ℕ} {x : G}
    (hx : x ∈ h.process.B w (h.process.height t w)) : h.eps w t x ≠ 0 := by
  change x ∈ (h.stepRel w t).pos ∪ (h.stepRel w t).neg at hx
  have hd : x ∈ (h.stepRel w t).pos → x ∉ (h.stepRel w t).neg :=
    fun hx => Finset.disjoint_left.mp (h.stepRel w t).disj hx
  rw [mem_union] at hx
  unfold eps
  split_ifs <;> grind

theorem coeff_abs (i j : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    |h.coeff i j w x| ≤ (h.times i j x w).card := by
  unfold coeff
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s := h.times i j x w) (fun t _ => h.eps_abs w t x)

theorem times_reach {i j : ℕ} {w : Tape A (VectorLabel d)} {x : G}
    (hne : (h.times i j x w).Nonempty) : h.reached j x w := by
  obtain ⟨t,ht⟩ := hne
  obtain ⟨ht,_,hx⟩ := mem_filter.mp ht
  exact (mem_filter.mp hx).2.symm.le.trans (h.process.height_mono (mem_range.mp ht).le w x)

theorem times_card (i : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    (h.times i i x w).card = if i+1 ≤ h.process.height A.card w x then 1 else 0 := by
  have aux (n : ℕ) :
      ((range n).filter (fun t => h.process.chosen t w = i ∧
        x ∈ h.process.layer t w i)).card =
        if i+1 ≤ h.process.height n w x then 1 else 0 := by
    induction n with
    | zero => simp [Process.height]
    | succ n ih =>
      rw [range_add_one,filter_insert,h.process.height_step]
      have hnot : n ∉ (range n).filter (fun t => h.process.chosen t w = i ∧
          x ∈ h.process.layer t w i) := by simp
      split
      · rw [card_insert_of_notMem hnot,ih]
        simp only [Process.layer,mem_filter] at *
        split_ifs <;> grind
      · rw [ih]
        simp only [Process.layer,mem_filter] at *
        split_ifs <;> grind
  exact aux A.card

lemma self_le (i : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    |h.coeff i i w x| ≤ 1 := by
  apply (h.coeff_abs i i w x).trans
  rw [h.times_card]
  split <;> norm_num

lemma self_advances (i : ℕ) (w : Tape A (VectorLabel d)) (x : G) :
    h.coeff i i w x ≠ 0 ↔ h.reached (i+1) x w := by
  unfold reached
  by_cases ha : i+1 ≤ h.process.height A.card w x
  · have hc := h.times_card i w x
    rw [ite_eq_left ha] at hc
    obtain ⟨t,ht⟩ := card_eq_one.mp hc
    have hm : t ∈ h.times i i x w := by simp [ht]
    have hx := (mem_filter.mp (mem_filter.mp hm).2.2).1
    rw [coeff,ht,sum_singleton]
    exact iff_of_true (h.eps_ne hx) ha
  · have hc := h.times_card i w x
    rw [ite_eq_right ha, card_eq_zero] at hc
    simp [coeff,hc,ha]

theorem signed_step (w : Tape A (VectorLabel d)) (t : ℕ) :
    ∑ x : ↥A, h.eps w t x.val • x.val = (0 : G) := by
  have eq (S : Finset G) (hS : S ⊆ A) :
      (∑ x ∈ A, (if x ∈ S then (1:ℤ) else 0) • x) = ∑ x ∈ S, x := by
    simp only [ite_smul,one_smul,zero_smul]
    rw [sum_ite_mem,inter_eq_right.mpr hS]
  have hsub := union_subset_iff.mp (h.stepRel w t).sub
  change (∑ x ∈ A.attach, h.eps w t x.val • x.val) = 0
  rw [sum_attach A (fun x => h.eps w t x • x)]
  simp only [eps,sub_smul,sum_sub_distrib,eq _ hsub.1,eq _ hsub.2]
  exact sub_eq_zero.mpr (h.stepRel w t).relation

omit h in
def bit (v : VectorLabel d) (z : Fin d) : ℤ := if v z then 1 else 0

lemma at_step (w : Tape A (VectorLabel d)) (i t : ℕ) (ht : t < A.card)
    (x : ↥A) (z : Fin d) :
    (∑ j : Fin (A.card+1),
        (if h.process.chosen t w = i ∧ x.val ∈ h.process.layer t w j.val
         then h.eps w t x.val else 0) * bit (w (x,j)) z) =
      if h.process.chosen t w = i then
        h.eps w t x.val * bit (h.stepRel w t).value z else 0 := by
  have hj : h.process.height t w x.val < A.card+1 :=
    lt_of_le_of_lt (h.process.height_le _ _ _) (by omega)
  let a : Fin (A.card+1) := ⟨_,hj⟩
  rw [sum_eq_single_of_mem a (mem_univ _)]
  · by_cases hi : h.process.chosen t w = i
    · by_cases hx : x.val ∈ h.process.B w (h.process.height t w)
      · have he : w (x,a) = (h.stepRel w t).value := by
          have he := (h.stepRel w t).common x.val hx
          change view w _ x.val = _ at he
          simpa only [view, dite_eq_left x.property, dite_eq_left hj] using he
        have hy : x.val ∈ h.process.layer t w a.val := mem_filter.mpr ⟨hx,rfl⟩
        rw [ite_eq_left ⟨hi,hy⟩,ite_eq_left hi,he]
      · have hy : x.val ∉ h.process.layer t w a.val := fun he => hx (mem_filter.mp he).1
        change x.val ∉ (h.stepRel w t).pos ∪ (h.stepRel w t).neg at hx
        simp only [mem_union,not_or] at hx
        simp [hy,eps,hx]
    · simp [hi]
  · intro j _ hne
    have hn : x.val ∉ h.process.layer t w j.val :=
      fun he => hne (Fin.ext (mem_filter.mp he).2.symm)
    simp [hn]

/-- Sum the equations over all retained steps of a single repetition. -/
theorem aggregate (w : Tape A (VectorLabel d)) (i : ℕ) (z : Fin d) :
    (∑ x : ↥A, ∑ j : Fin (A.card+1),
      (h.coeff i j.val w x.val * bit (w (x,j)) z) • x.val) = (0 : G) := by
  simp only [coeff,times,sum_filter,Finset.sum_mul,Finset.sum_smul]
  simp_rw [sum_comm (t := range A.card)]
  refine sum_eq_zero ?_
  intro t ht
  have aux (x : ↥A) := congrArg (fun a : ℤ => a • x.val)
    (h.at_step w i t (mem_range.mp ht) x z)
  by_cases hc : h.process.chosen t w = i
  · have eq (x : ↥A) :
        (∑ j : Fin (A.card+1),
          ((if h.process.chosen t w = i ∧ x.val ∈ h.process.layer t w j.val
            then h.eps w t x.val else 0) * bit (w (x,j)) z) • x.val) =
        bit (h.stepRel w t).value z • (h.eps w t x.val • x.val) := by
      simpa only [sum_smul,ite_eq_left hc,←mul_smul,mul_comm (bit (h.stepRel w t).value z)]
        using aux x
    rw [sum_congr rfl (fun x _ => eq x), ← smul_sum, h.signed_step,smul_zero]
  · simp [hc]

end Fails
end Sidon
end
