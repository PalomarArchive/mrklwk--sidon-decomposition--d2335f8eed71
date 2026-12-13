module
public import Sidon.Count
public import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Counting simultaneous signed equations. No distribution or measurability assumptions
are needed. A large support is ruled out for every signed equation at the same time. -/

@[expose] public section

open Finset
namespace Sidon

variable {G : Type*} [DecidableEq G]

/-- All pairs of disjoint subsets of A, including the empty pair. -/
def patterns (A : Finset G) : Finset (Finset G × Finset G) :=
  (A.powerset ×ˢ A.powerset).filter (fun p => Disjoint p.1 p.2)

theorem mem_patterns {A P N : Finset G} :
    (P,N) ∈ patterns A ↔ P ∪ N ⊆ A ∧ Disjoint P N := by
  simp only [patterns, mem_filter, mem_product, mem_powerset, union_subset_iff]

theorem patterns_bound (A : Finset G) : #(patterns A) ≤ 3 ^ A.card := by
  let c (p : Finset G × Finset G) (x : A) : Fin 3 :=
    if x.val ∈ p.1 then 1 else if x.val ∈ p.2 then 2 else 0
  calc
    _ ≤ #(univ : Finset (A → Fin 3)) := by
      apply card_le_card_of_injOn c (fun _ _ => mem_univ _)
      rintro ⟨P,N⟩ hp ⟨R,S⟩ hr he
      obtain ⟨h₁, h₂⟩ := mem_patterns.mp hp
      obtain ⟨h₃, h₄⟩ := mem_patterns.mp hr
      rw [union_subset_iff] at h₁ h₃
      rw [Finset.disjoint_left] at h₂ h₄
      have agree (x : G) (hx : x ∈ A) :
          (x ∈ P ↔ x ∈ R) ∧ (x ∈ N ↔ x ∈ S) := by
        have e := congrFun he ⟨x,hx⟩
        simp only [c] at e
        split_ifs at e <;> simp_all
      apply Prod.ext
      · change P = R
        ext x
        exact ⟨fun h => (agree x (h₁.1 h)).1.mp h, fun h => (agree x (h₃.1 h)).1.mpr h⟩
      · change N = S
        ext x
        exact ⟨fun h => (agree x (h₁.2 h)).2.mp h, fun h => (agree x (h₃.2 h)).2.mpr h⟩
    _ = _ := by simp

variable [AddCommGroup G]

/-- If the support contains a dissociated subset Q, the equation removes
d times the cardinality of Q from the binary exponent. -/
theorem scaled_fiber_bound {A P N Q : Finset G} {d t : ℕ} (g : Fin d → G)
    (hp : (P,N) ∈ patterns A) (hs : Q ⊆ P ∪ N)
    (hi : AddDissociated (Q : Set G)) (ht : t ≤ d * Q.card) :
    #(fiber A P N g) * 2 ^ t ≤ #(maps A d) := by
  obtain ⟨ha, hd⟩ := mem_patterns.mp hp
  apply (Nat.mul_le_mul (fiber_bound g hd hs hi)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mpr ht)).trans
  rw [← pow_add, ← Nat.left_distrib, card_sdiff_add_card_eq_card (hs.trans ha), card_maps]

/-- A simultaneous tail bound. Each prescribed equation may have its own
support, signs and right hand side. -/
theorem union_bound {A : Finset G} {d t : ℕ}
    (R : Finset (Finset G × Finset G)) (b : (Finset G × Finset G) → Fin d → G)
    (hr : R ⊆ patterns A)
    (hq : ∀ p ∈ R, ∃ Q ⊆ p.1 ∪ p.2, AddDissociated (Q : Set G) ∧ t ≤ d * Q.card) :
    #(R.biUnion fun p => fiber A p.1 p.2 (b p)) * 2 ^ t ≤ 3 ^ A.card * #(maps A d) := by
  refine (Nat.mul_le_mul_right _ card_biUnion_le).trans ?_
  rw [sum_mul]
  calc
    _ ≤ ∑ _p ∈ R, #(maps A d) := by
      refine sum_le_sum ?_
      intro p hp
      obtain ⟨Q,hQ,hD,hc⟩ := hq p hp
      exact scaled_fiber_bound _ (hr hp) hQ hD hc
    _ ≤ _ := by
      rw [sum_const]
      change R.card * _ ≤ _
      exact Nat.mul_le_mul_right _ ((card_le_card hr).trans (patterns_bound A))

/-- Simultaneously exclude every signed equation whose support is too large.
The constant 2 here can be replaced by log₂ 3 using the preceding theorem. -/
theorem simultaneous {A : Finset G} {k : ℕ} (d : ℕ)
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    (b : (Finset G × Finset G) → Fin d → G) :
    ∃ φ ∈ maps A d, ∀ P N, P ∪ N ⊆ A → Disjoint P N →
      (∀ i, signed P N (φ i) = b (P,N) i) → d * (P ∪ N).card ≤ k * (2 * A.card) := by
  let R := (patterns A).filter fun p => k * (2 * A.card) < d * (p.1 ∪ p.2).card
  have H : ∀ p ∈ R, ∃ Q ⊆ p.1 ∪ p.2,
      AddDissociated (Q : Set G) ∧ 2 * A.card + 1 ≤ d * Q.card := by
    rintro ⟨P,N⟩ h
    obtain ⟨hp,hc⟩ := mem_filter.mp h
    obtain ⟨Q,hQ,hD,hq⟩ := hA _ (mem_patterns.mp hp).1
    refine ⟨Q,hQ,hD, Nat.succ_le_of_lt ?_⟩
    apply Nat.lt_of_mul_lt_mul_left (a := k)
    rw [mul_left_comm k d]
    exact lt_of_lt_of_le hc (Nat.mul_le_mul_left _ hq)
  have lim := union_bound R b (filter_subset _ _) H
  by_contra! bad
  have sub : maps A d ⊆ R.biUnion fun p => fiber A p.1 p.2 (b p) := by
    intro φ hφ
    obtain ⟨P,N,ha,hd,he,hl⟩ := bad φ hφ
    exact mem_biUnion.mpr ⟨(P,N), mem_filter.mpr ⟨mem_patterns.mpr ⟨ha,hd⟩,hl⟩,
      mem_filter.mpr ⟨hφ,he⟩⟩
  have h := (Nat.mul_le_mul_right _ (card_le_card sub)).trans lim
  rw [mul_comm] at h
  have hup := Nat.le_of_mul_le_mul_right h (by rw [card_maps]; positivity)
  have hlo : 3 ^ A.card ≤ (2:ℕ) ^ (2 * A.card) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact (Nat.not_succ_le_self _)
    ((Nat.pow_le_pow_iff_right (by decide : 1 < (2:ℕ))).mp (hup.trans hlo))

end Sidon
