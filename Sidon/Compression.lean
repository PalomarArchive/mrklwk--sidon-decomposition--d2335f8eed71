module
public import Sidon.Partition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Write a subset sum as a sum with repetitions. A relation among the distinct summands lets us
remove one of them without increasing the length of the sum.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

def supp (A : Finset G) (c : G → ℕ) := A.filter fun x => 0 < c x

def total (A : Finset G) (c : G → ℕ) := ∑ x ∈ A, c x • x

lemma shorter {c : G → ℕ} {P N : Finset G}
    (hp : P ⊆ supp A c) (hn : N ⊆ supp A c) (hd : Disjoint P N)
    (hne : P ≠ N) (hs : ∑ x ∈ P, x = ∑ x ∈ N, x) (hle : N.card ≤ P.card) :
    ∃ b : G → ℕ, total A b = total A c ∧ (∑ x ∈ A, b x) ≤ ∑ x ∈ A, c x ∧
      (supp A b).card < (supp A c).card := by
  have hP : P.Nonempty := by
    by_contra hem
    have hp0 := not_nonempty_iff_eq_empty.mp hem
    rw [hp0,card_empty,nonpos_iff_eq_zero,card_eq_zero] at hle
    exact hne (hp0.trans hle.symm)
  obtain ⟨a,ha,hm⟩ := P.exists_min_image c hP
  let v (S : Finset G) (x : G) := if x ∈ S then c a else 0
  let b (x : G) := c x - v P x + v N x
  have eq (x : G) : b x + v P x = c x + v N x := by
    have hv : v P x ≤ c x := by
      unfold v
      split
      · exact hm x ‹_›
      · exact Nat.zero_le _
    unfold b
    omega
  have hp' : P ⊆ A := hp.trans (filter_subset _ _)
  have hn' : N ⊆ A := hn.trans (filter_subset _ _)
  refine ⟨b,?_,?_,?_⟩
  · have sub (S : Finset G) (hS : S ⊆ A) :
        total A (v S) = c a • ∑ x ∈ S, x := by
      simp only [total,v,ite_smul,zero_smul,sum_ite_mem,inter_eq_right.mpr hS,smul_sum]
    apply add_right_cancel (b := total A (v P))
    calc
      _ = total A c + total A (v N) := by
        simp only [total,←sum_add_distrib,←add_smul,eq]
      _ = _ := by rw [sub N hn',sub P hp',hs]
  · have sub (S : Finset G) (hS : S ⊆ A) : ∑ x ∈ A, v S x = S.card * c a := by
      unfold v
      rw [sum_ite_mem,inter_eq_right.mpr hS,sum_const,smul_eq_mul]
    have he := sum_congr (s₁ := A) rfl (fun x _ => eq x)
    simp only [sum_add_distrib,sub N hn',sub P hp'] at he
    have := Nat.mul_le_mul_right (c a) hle
    omega
  · apply card_lt_card
    have hh : supp A b ⊆ supp A c := by
      intro x hx
      obtain ⟨hx,hb⟩ := mem_filter.mp hx
      by_cases h : x ∈ N
      · exact hn h
      · simp [b,v,h] at hb
        exact mem_filter.mpr ⟨hx,by omega⟩
    refine (ssubset_iff_of_subset hh).mpr ⟨a,hp ha,?_⟩
    have an := disjoint_left.mp hd ha
    simp [supp,b,v,ha,an]

/-- A sum with repetitions admits a representation of no greater length
whose distinct summands are quasi-independent. -/
theorem compress (A : Finset G) (c : G → ℕ) :
    ∃ b : G → ℕ, total A b = total A c ∧ (∑ x ∈ A, b x) ≤ ∑ x ∈ A, c x ∧
      AddDissociated (supp A b : Set G) := by
  induction he : (supp A c).card using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases hd : AddDissociated (supp A c : Set G)
    · exact ⟨c,rfl,le_rfl,hd⟩
    obtain ⟨P,N,hP,hN,hd,hne,hs⟩ := not_addDissociated_iff_exists_disjoint.mp hd
    have aux : ∃ b : G → ℕ, total A b = total A c ∧ (∑ x ∈ A, b x) ≤ ∑ x ∈ A, c x ∧
        (supp A b).card < (supp A c).card := by
      rcases le_total N.card P.card with h | h
      · exact shorter hP hN hd hne hs h
      · exact shorter hN hP hd.symm hne.symm hs.symm h
    obtain ⟨b,hs,hb,hl⟩ := aux
    obtain ⟨e,h₁,h₂,h₃⟩ := ih _ (hl.trans_eq he) b rfl
    exact ⟨e,h₁.trans hs,h₂.trans hb,h₃⟩

end Arithmetic
end Sidon
end
