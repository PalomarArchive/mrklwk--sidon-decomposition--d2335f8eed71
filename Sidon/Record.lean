module
public import Sidon.Weights
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Choose

/-! The counting lemma with arbitrary auxiliary data. All sums over the
sample space are unnormalized. The only frequency hypothesis is unconditional. -/

@[expose] public section
noncomputable section

open Finset Real
namespace Sidon

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Conditional on any particular value of the auxiliary data, the record
specifies two disjoint sets and the required sum in every coordinate. -/
theorem record_cost {A : Finset G} {k d : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    {β : Type*} [DecidableEq β] (R : (Fin d → Finset G) → β)
    (P N : β → Finset G) (g : β → Fin d → G)
    (he : ∀ φ ∈ maps A d, (P (R φ),N (R φ)) ∈ patterns A ∧
      ∀ i, signed (P (R φ)) (N (R φ)) (φ i) = g (R φ) i)
    (w : β → ℝ) (hw : ∀ b, 0 < w b)
    (hm : ∑ b ∈ (maps A d).image R, w b ≤ 1) :
    (d : ℝ) * log 2 * ∑ φ ∈ maps A d, ((P (R φ) ∪ N (R φ)).card : ℝ) ≤
      k * ∑ φ ∈ maps A d, -log (w (R φ)) := by
  have hv : ∀ b ∈ (maps A d).image R, (P b, N b) ∈ patterns A := by
    intro b hb
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hb
    exact (he φ hφ).1
  have hq : ∀ b, ∃ Q : Finset G, b ∈ (maps A d).image R →
      Q ⊆ P b ∪ N b ∧ AddDissociated (Q : Set G) ∧ (P b ∪ N b).card ≤ k * Q.card := by
    intro b
    by_cases h : b ∈ (maps A d).image R
    · obtain ⟨Q,hQ,hi,hc⟩ := hA _ (mem_patterns.mp (hv b h)).1
      exact ⟨Q,fun _ => ⟨hQ,hi,hc⟩⟩
    · exact ⟨∅, fun hb => (h hb).elim⟩
  choose Q hQ using hq
  let r (b : β) := d * (Q b).card
  have hc : ∀ b ∈ (maps A d).image R,
      #{φ ∈ maps A d | R φ = b} * 2 ^ r b ≤ #(maps A d) := by
    intro b hb
    have sub : {φ ∈ maps A d | R φ = b} ⊆ fiber A (P b) (N b) (g b) := by
      intro φ hφ
      obtain ⟨hφ', rfl⟩ := mem_filter.mp hφ
      exact mem_filter.mpr ⟨hφ',(he φ hφ').2⟩
    obtain ⟨ha,hd,_⟩ := hQ b hb
    exact (Nat.mul_le_mul_right _ (card_le_card sub)).trans
      (scaled_fiber_bound _ (hv b hb) ha hd le_rfl)
  have hlog := log_count _ _ _ r hw hm hc
  rw [sum_add_distrib, ← le_neg_iff_add_nonpos_right, ← sum_neg_distrib] at hlog
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg k))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro φ hφ
  have h := (hQ (R φ) (mem_image_of_mem _ hφ)).2.2
  have hr : ((P (R φ) ∪ N (R φ)).card : ℝ) ≤ k * ((Q (R φ)).card : ℝ) := by
    exact_mod_cast h
  refine (mul_le_mul_of_nonneg_left hr (mul_nonneg (by positivity) (log_nonneg (by norm_num)))).trans ?_
  simp only [r, Nat.cast_mul]
  exact le_of_eq (by ring)

section entries
variable {I C Ω : Type*} [Fintype I] [DecidableEq C]

/-- The bound for a single entry uses only how often it is present. -/
lemma entry_cost (s : Finset Ω) (c : Ω → Option C) {u N : ℝ}
    (hu : 0 < u) (hu' : u ≤ 1) (hn : 1 ≤ N)
    (hc : (#{x ∈ s | c x ≠ none} : ℝ) ≤ s.card * u) :
    ∑ x ∈ s, -log (mass u N (c x)) ≤ s.card * (u * (1 + log (N / u))) := by
  have hp : 0 ≤ log (N/u) := log_nonneg ((one_le_div hu).mpr (hu'.trans hn))
  apply (sum_le_sum (s := s) (fun x _ => mass_cost hu hn (c x))).trans
  rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right hc hp]

theorem total_cost (s : Finset Ω) (R : Ω → I → Option C)
    (u N : I → ℝ) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1) (hn : ∀ i, 1 ≤ N i)
    (hc : ∀ i, (#{x ∈ s | R x i ≠ none} : ℝ) ≤ s.card * u i) :
    ∑ x ∈ s, -log (∏ i, mass (u i) (N i) (R x i)) ≤
      s.card * ∑ i, u i * (1 + log (N i / u i)) := by
  calc
    _ = ∑ x ∈ s, ∑ i, -log (mass (u i) (N i) (R x i)) := by
      apply sum_congr rfl
      intro x _
      rw [log_prod (fun i _ => (mass_pos (hu i) (hn i) (R x i)).ne'), sum_neg_distrib]
    _ ≤ _ := by
      rw [sum_comm, Finset.mul_sum]
      exact sum_le_sum fun i _ => entry_cost s (fun x => R x i) (hu i) (hu' i) (hn i) (hc i)
end entries

/-- Counting lemma with independent auxiliary data, in unnormalized form.
The admissible nonempty entries can depend on y. The occurrence bounds are
required only for the full product of auxiliary data and assignments. -/
theorem counting {A : Finset G} {k d : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    {I C Y : Type*} [Fintype I] [DecidableEq I] [DecidableEq C]
    (T : Finset Y) (R : Y → (Fin d → Finset G) → I → Option C)
    (P N : Y → (I → Option C) → Finset G) (g : Y → (I → Option C) → Fin d → G)
    (he : ∀ y ∈ T, ∀ φ ∈ maps A d, (P y (R y φ),N y (R y φ)) ∈ patterns A ∧
      ∀ j, signed (P y (R y φ)) (N y (R y φ)) (φ j) = g y (R y φ) j)
    (u K : I → ℝ) (hu : ∀ i, 0 < u i) (hu' : ∀ i, u i ≤ 1) (hn : ∀ i, 1 ≤ K i)
    (S : Y → I → Finset C) (hS : ∀ y ∈ T, ∀ i, ((S y i).card : ℝ) ≤ K i)
    (hr : ∀ y ∈ T, ∀ φ ∈ maps A d, ∀ i, R y φ i ∈ (S y i).insertNone)
    (hc : ∀ i, (#{z ∈ T ×ˢ maps A d | R z.1 z.2 i ≠ none} : ℝ) ≤
      (↑(#(T ×ˢ maps A d)) : ℝ) * u i) :
    (d : ℝ) * log 2 * (∑ y ∈ T, ∑ φ ∈ maps A d,
      ((P y (R y φ) ∪ N y (R y φ)).card : ℝ)) ≤
      k * ((↑(#(T ×ˢ maps A d)) : ℝ) * ∑ i, u i * (1 + log (K i / u i))) := by
  have ht := total_cost (T ×ˢ maps A d) (fun z => R z.1 z.2) u K hu hu' hn hc
  rw [sum_product] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg k))
  rw [Finset.mul_sum, Finset.mul_sum]
  apply sum_le_sum
  intro y hy
  apply record_cost hA (R y) (P y) (N y) (g y) (he y hy)
    (fun r => ∏ i, mass (u i) (K i) (r i))
  · exact fun r => prod_pos fun i _ => mass_pos (hu i) (hn i) (r i)
  · apply prod_mass u K hu hn (S y) (hS y hy)
    intro r hh
    obtain ⟨φ,hφ,rfl⟩ := mem_image.mp hh
    exact hr y hy φ hφ

end Sidon
end
