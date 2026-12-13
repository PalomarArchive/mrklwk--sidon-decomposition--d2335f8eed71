module
public import Sidon.Simultaneous
import Mathlib.Tactic.Abel

/-! Choosing a maximal signed equation leaves dissociated level sets.
This gives the deletion statement in the overview, without selecting a family
of disjoint relations explicitly. -/

@[expose] public section

open Finset
namespace Sidon

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

def assignment {d : ℕ} (φ : Fin d → Finset G) (x : G) (i : Fin d) : Bool :=
  decide (x ∈ φ i)

lemma signed_union {P N T U : Finset G} (X : Finset G)
    (hP : Disjoint P T) (hN : Disjoint N U) :
    signed (P ∪ T) (N ∪ U) X = signed P N X + signed T U X := by
  unfold signed
  rw [union_inter_distrib_right, union_inter_distrib_right,
    sum_union (hP.mono inter_subset_left inter_subset_left),
    sum_union (hN.mono inter_subset_left inter_subset_left)]
  abel

/-- A relation on a single level set is an equation in every coordinate. -/
theorem constant_relation {d : ℕ} (φ : Fin d → Finset G) (v : Fin d → Bool)
    {T U : Finset G} (hc : ∀ x ∈ T ∪ U, assignment φ x = v)
    (he : ∑ x ∈ T, x = ∑ x ∈ U, x) (i : Fin d) :
    signed T U (φ i) = 0 := by
  have eq (S : Finset G) (hs : S ⊆ T ∪ U) :
      S ∩ φ i = if v i then S else ∅ := by
    ext x
    by_cases hx : x ∈ S
    · have h := congrFun (hc x (hs hx)) i
      by_cases hy : x ∈ φ i <;> simp [hx, ← h, assignment, hy]
    · split <;> simp [hx]
  unfold signed
  rw [eq T subset_union_left, eq U subset_union_right]
  split <;> simp [he]

omit [AddCommGroup G] in
private theorem extend_pattern {A P N T U : Finset G} (ha : P ∪ N ⊆ A)
    (hd : Disjoint P N) (ht : T ∪ U ⊆ A \ (P ∪ N)) (hu : Disjoint T U) (hne : T ≠ U) :
    (P ∪ T,N ∪ U) ∈ patterns A ∧ (P ∪ N).card < ((P ∪ T) ∪ (N ∪ U)).card := by
  have ds : Disjoint (P ∪ N) (T ∪ U) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    exact (mem_sdiff.mp (ht hx')).2 hx
  have re : (P ∪ T) ∪ (N ∪ U) = (P ∪ N) ∪ (T ∪ U) := by
    ext; simp only [mem_union]; tauto
  constructor
  · rw [mem_patterns, re]
    refine ⟨union_subset ha (ht.trans sdiff_subset), ?_⟩
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hd,ds.mono subset_union_left subset_union_right⟩,
      ⟨ds.symm.mono subset_union_left subset_union_right,hu⟩⟩
  · rw [re, card_union_of_disjoint ds]
    have h : 0 < (T ∪ U).card := by
      apply card_pos.mpr
      by_contra h0
      have hzero := Finset.not_nonempty_iff_eq_empty.mp h0
      simp only [union_eq_empty] at hzero
      exact hne (hzero.1.trans hzero.2.symm)
    omega

theorem maximal_pattern (A : Finset G) {d : ℕ} (φ : Fin d → Finset G) :
    ∃ P N, P ∪ N ⊆ A ∧ Disjoint P N ∧ (∀ i, signed P N (φ i) = 0) ∧
      ∀ v, AddDissociated {x | x ∈ A \ (P ∪ N) ∧ assignment φ x = v} := by
  let R := (patterns A).filter (fun p => ∀ i, signed p.1 p.2 (φ i) = 0)
  have nr : R.Nonempty := ⟨(∅,∅), mem_filter.mpr
    ⟨mem_patterns.mpr (by simp), by simp [signed]⟩⟩
  obtain ⟨⟨P,N⟩,hp,hm⟩ := exists_max_image R (fun p => (p.1 ∪ p.2).card) nr
  obtain ⟨hra,hs⟩ := mem_filter.mp hp
  obtain ⟨ha,hd⟩ := mem_patterns.mp hra
  refine ⟨P,N,ha,hd,hs,?_⟩
  intro v
  by_contra bad
  obtain ⟨T,U,hT,hU,hu,hne,he⟩ := not_addDissociated_iff_exists_disjoint.mp bad
  have hh (x : G) (hx : x ∈ T ∪ U) :
      x ∈ A \ (P ∪ N) ∧ assignment φ x = v :=
    (mem_union.mp hx).elim (fun h => hT h) (fun h => hU h)
  have ht : T ∪ U ⊆ A \ (P ∪ N) := fun {x} hx => (hh x hx).1
  obtain ⟨hb,hb'⟩ := extend_pattern ha hd ht hu hne
  have ds : Disjoint (P ∪ N) (T ∪ U) := by
    exact Finset.disjoint_left.mpr fun x hx hx' => (mem_sdiff.mp (ht hx')).2 hx
  apply (not_le.mpr hb')
  apply hm (P ∪ T,N ∪ U)
  refine mem_filter.mpr ⟨hb, ?_⟩
  intro i
  change signed (P ∪ T) (N ∪ U) (φ i) = 0
  rw [signed_union _ (ds.mono subset_union_left subset_union_left)
    (ds.mono subset_union_right subset_union_right),
    constant_relation φ v (fun x hx => (hh x hx).2) he i]
  exact (add_zero _).trans (hs i)

/-- A single assignment has two properties. Every signed equation it satisfies
has small support, and deleting the support of a maximal one suffices. -/
theorem partial_decomposition (A : Finset G) (k d : ℕ)
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) :
    ∃ φ ∈ maps A d,
      (∀ P N, P ∪ N ⊆ A → Disjoint P N → (∀ i, signed P N (φ i) = 0) →
        d * (P ∪ N).card ≤ k * (2 * A.card)) ∧
      ∃ E ⊆ A, d * E.card ≤ k * (2 * A.card) ∧
        ∀ v, AddDissociated {x | x ∈ A \ E ∧ assignment φ x = v} := by
  obtain ⟨φ,hφ,hlim⟩ := simultaneous d hA (fun _ _ => 0)
  obtain ⟨P,N,ha,hd,he,hi⟩ := maximal_pattern A φ
  exact ⟨φ,hφ,hlim,P ∪ N,ha,hlim P N ha hd he,hi⟩

end Sidon
