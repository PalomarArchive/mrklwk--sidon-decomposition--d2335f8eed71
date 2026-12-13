module

public import Sidon.Density
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
Test the Sidon inequality on real signs. The product bound and the subset sum count give
uniform density, so the arithmetic partition theorem applies.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

universe u

open Arithmetic

/-- A positive bound on the Sidon constant gives a uniform number of
quasi-independent parts. The supremum is attained on the compact group.
The characters form a multiplicative group in Mathlib. Additive writes
their product as addition and the trivial character as zero. -/
theorem analytic_bound (S : ℝ) (hS : 0 < S) :
    ∃ K : ℕ, 0 < K ∧ ∀ (H : Type u) [CommGroup H] [TopologicalSpace H]
      [IsTopologicalGroup H] [CompactSpace H] [T2Space H]
      (Λ : Set (Additive (PontryaginDual H))), 0 ∉ Λ →
      (∀ B : Finset (Additive (PontryaginDual H)), (B : Set _) ⊆ Λ →
        ∀ c : Additive (PontryaginDual H) → ℂ, ∃ y : H,
          ∑ x ∈ B, ‖c x‖ ≤ S * ‖∑ x ∈ B, c x * (x.toMul y : ℂ)‖) →
      ∃ f : Additive (PontryaginDual H) → Fin K,
        ∀ j, AddDissociated {x | x ∈ Λ ∧ f x = j} := by
  classical
  let t := 1 / (4*(S+1))
  have ht : 0 < t := by unfold t; positivity
  have ht' : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨K,hK,h⟩ := real_bound.{u} (proportion (t^2/2)) (proportion_pos (by positivity))
  refine ⟨K,hK,?_⟩
  intro H _ _ _ _ _ Λ h0 hΛ
  apply h _ Λ
  intro B hB
  refine from_signs (fun hx => h0 (hB hx)) ht ht' ?_
  intro ω
  obtain ⟨y,hy⟩ := hΛ B hB (fun x => (eps ω x : ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,eps_abs,sum_const,nsmul_eq_mul,mul_one] at hy
  let w : Evaluation (Additive (PontryaginDual H)) :=
    ⟨fun x => (x.toMul y : ℂ),fun _ => Circle.norm_coe _,rfl,fun _ _ => rfl⟩
  refine ⟨w,?_⟩
  have he : 4*t * (S+1) = 1 := by unfold t; field_simp
  change (B.card : ℝ) ≤ S * ‖∑ x ∈ B, (eps ω x : ℂ) * w.val x‖ at hy
  calc
    _ ≤ 4*t * ((S+1)*‖∑ x ∈ B, (eps ω x : ℂ) * w.val x‖) :=
      mul_le_mul_of_nonneg_left (hy.trans
        (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))) (by positivity)
    _ = _ := by rw [←mul_assoc,he,one_mul]

end Sidon
end
