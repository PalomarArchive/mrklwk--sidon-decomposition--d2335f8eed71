module

public import Mathlib.Combinatorics.Additive.Dissociation
public import Mathlib.Topology.Algebra.PontryaginDual

/-!
# The Sidon decomposition problem

Let H be a compact Hausdorff abelian group. The group of continuous
characters H → Circle is written additively below. The sum of two
characters is their pointwise product. A set is quasi-independent when
any two distinct finite subsets have different sums. This is Mathlib's
`AddDissociated`.

A map into Fin K gives a partition by taking its nonempty level sets.
In the uniform statements K is chosen before the group and the set.
-/

@[expose] public section

universe u

namespace Sidon

/-- The Sidon decomposition theorem for a compact Hausdorff abelian group.
The first condition is the Sidon inequality for all finite complex
trigonometric polynomials with frequencies in Λ. The second condition
says that Λ can be partitioned into finitely many quasi-independent sets. -/
theorem sidon_iff (H : Type u) [CommGroup H] [TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
    (Λ : Set (Additive (PontryaginDual H))) (h0 : 0 ∉ Λ) :
    (∃ S : ℝ, 0 < S ∧ ∀ B : Finset (Additive (PontryaginDual H)), (B : Set _) ⊆ Λ →
      ∀ c : Additive (PontryaginDual H) → ℂ, ∃ y : H,
        ∑ x ∈ B, ‖c x‖ ≤ S * ‖∑ x ∈ B, c x * (x.toMul y : ℂ)‖) ↔
    (∃ K : ℕ, 0 < K ∧ ∃ f : Additive (PontryaginDual H) → Fin K,
      ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j}) := by
  sorry

/-- A positive bound on the Sidon constant gives a uniform number of
quasi-independent parts. The supremum is attained on the compact group.
The characters form a multiplicative group in Mathlib. Additive writes
their product as addition and the trivial character as zero. -/
theorem decomposition (S : ℝ) (hS : 0 < S) :
    ∃ K : ℕ, 0 < K ∧ ∀ (H : Type u) [CommGroup H] [TopologicalSpace H]
      [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
      (Λ : Set (Additive (PontryaginDual H))), 0 ∉ Λ →
      (∀ B : Finset (Additive (PontryaginDual H)), (B : Set _) ⊆ Λ →
        ∀ c : Additive (PontryaginDual H) → ℂ, ∃ y : H,
          ∑ x ∈ B, ‖c x‖ ≤ S * ‖∑ x ∈ B, c x * (x.toMul y : ℂ)‖) →
      ∃ f : Additive (PontryaginDual H) → Fin K,
        ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  sorry

/-- Uniform partition theorem. The nonempty inverse images partition Λ.
Here AddDissociated means that distinct finite subsets have distinct sums. -/
theorem partition (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Type u) [AddCommGroup G] (Λ : Set G),
      (∀ B : Finset G, (B : Set G) ⊆ Λ →
        ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ δ * B.card ≤ (Q.card : ℝ)) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  sorry

end Sidon
