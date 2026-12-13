module
public import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Discrete
import Mathlib.Topology.Constructions

/-! Compactness for a prescribed finite number of quasi-independent parts. -/

@[expose] public section
open Finset
namespace Sidon

variable {G C : Type*} [AddCommGroup G]

/-- A fixed finite set of indices works globally as soon as it works on
each finite subset. No countability of the ambient group is required. -/
theorem compactness [Finite C] (Λ : Set G)
    (h : ∀ A : Finset G, (A : Set G) ⊆ Λ →
      ∃ f : G → C, ∀ j, AddDissociated {x | x ∈ A ∧ f x = j}) :
    ∃ f : G → C, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  classical
  let : TopologicalSpace C := ⊥
  let : DiscreteTopology C := ⟨rfl⟩
  let I := {A : Finset G // (A : Set G) ⊆ Λ}
  let T (a : I) : Set (G → C) :=
    {f | ∀ j, AddDissociated {x | x ∈ a.val ∧ f x = j}}
  have cl (a : I) : IsClosed (T a) := by
    let res (f : G → C) : (↥a.val → C) := fun x => f x.val
    have cont : Continuous res := continuous_pi fun i => continuous_apply i.val
    have eq : T a = res ⁻¹' (res '' T a) := by
      refine Set.Subset.antisymm (Set.subset_preimage_image res _) ?_
      rintro f ⟨g,hg,e⟩ j
      apply AddDissociated.subset _ (hg j)
      rintro x ⟨hx,he⟩
      exact ⟨hx,(congrFun e ⟨x,hx⟩).trans he⟩
    rw [eq]
    exact (Set.toFinite _).isClosed.preimage cont
  have meet (s : Finset I) : (⋂ a ∈ s, T a).Nonempty := by
    let A := s.biUnion fun a => a.val
    have sub : (A : Set G) ⊆ Λ := by
      intro x hx
      obtain ⟨a,_,ha⟩ := mem_biUnion.mp hx
      exact a.property ha
    obtain ⟨f,hf⟩ := h A sub
    refine ⟨f,Set.mem_iInter₂.mpr fun a ha j => AddDissociated.subset ?_ (hf j)⟩
    rintro x ⟨hx,he⟩
    exact ⟨mem_biUnion.mpr ⟨a,ha,hx⟩,he⟩
  obtain ⟨f,hf⟩ := CompactSpace.iInter_nonempty cl meet
  refine ⟨f,fun j => ?_⟩
  by_contra bad
  obtain ⟨P,N,hP,hN,hd,hne,he⟩ := not_addDissociated_iff_exists_disjoint.mp bad
  have sub : (↑(P ∪ N) : Set G) ⊆ Λ := by
    intro x hx
    exact (mem_union.mp hx).elim (fun a => (hP a).1) (fun a => (hN a).1)
  have hg := Set.mem_iInter.mp hf (⟨P ∪ N, sub⟩ : I) j
  apply hne
  apply hg _ _ he
  · exact fun x hx => ⟨mem_union_left _ hx,(hP hx).2⟩
  · exact fun x hx => ⟨mem_union_right _ hx,(hN hx).2⟩

/-- The finite theorem suffices with exactly the same bound on the number
of parts. The premise is explicit to keep this implication separate from
the proof of the uniform bound. -/
theorem lift_finite_bound (k K : ℕ)
    (hfin : ∀ A : Finset G,
      (∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ A ∧ f x = j})
    (Λ : Set G)
    (hΛ : ∀ B : Finset G, (B : Set G) ⊆ Λ →
      ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) :
    ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  apply compactness Λ
  intro A hA
  exact hfin A fun B hb => hΛ B ((Finset.coe_subset.mpr hb).trans hA)

end Sidon
