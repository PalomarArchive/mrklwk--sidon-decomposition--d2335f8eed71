module
public import Sidon.Union

@[expose] public section

universe u

namespace Sidon

/-- Uniform partition theorem. The nonempty inverse images partition Λ.
Here AddDissociated means that distinct finite subsets have distinct sums. -/
theorem partition (δ : ℝ) (hδ : 0 < δ) :
    ∃ K : ℕ, 0 < K ∧ ∀ (G : Type u) [AddCommGroup G] (Λ : Set G),
      (∀ B : Finset G, (B : Set G) ⊆ Λ →
        ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ δ * B.card ≤ (Q.card : ℝ)) →
      ∃ f : G → Fin K, ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} :=
  real_bound δ hδ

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
        ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} :=
  analytic_bound S hS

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
  constructor
  · rintro ⟨S,hS,hΛ⟩
    obtain ⟨K,hK,h⟩ := decomposition.{u} S hS
    exact ⟨K,hK,h H Λ h0 hΛ⟩
  · rintro ⟨K,_,f,hf⟩
    refine ⟨16*((K:ℝ)+1)^2,by positivity,?_⟩
    intro B hB c
    refine Riesz.union_estimate (fun hx => h0 (hB hx)) f ?_ c
    intro j
    apply AddDissociated.subset _ (hf j)
    rintro x ⟨hx,he⟩
    exact ⟨hB hx,he⟩

end Sidon
