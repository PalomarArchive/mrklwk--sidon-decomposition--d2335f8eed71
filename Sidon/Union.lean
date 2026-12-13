module
public import Sidon.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Choose phases separately on each quasi-independent part. Sum the resulting inequalities and
absorb the quadratic error by choosing the parameter in terms of the number of parts.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

lemma phase (c : ℂ) : ∃ z : ℂ, ‖z‖ ≤ 1 ∧ c*z = (‖c‖ : ℂ) := by
  by_cases h : c = 0
  · exact ⟨0,by simp [h]⟩
  have hn := norm_ne_zero_iff.mpr h
  refine ⟨conj c / (‖c‖ : ℂ),?_,?_⟩
  · rw [norm_div,Complex.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_norm,div_self hn]
  · rw [←mul_div_assoc,Complex.mul_conj',sq,mul_div_cancel_right₀ _
      (Complex.ofReal_ne_zero.mpr hn)]

theorem one_part {B Q : Finset (Dual H)} (h0 : 0 ∉ B) (hQ : Q ⊆ B)
    (hd : AddDissociated (Q : Set (Dual H))) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    {c : Dual H → ℂ} {C : ℝ} (hb : ∀ y, ‖fourier B c y‖ ≤ C) :
    t * (∑ x ∈ Q, ‖c x‖) ≤ 2*C + (∑ x ∈ B, ‖c x‖) * (2*t^2) := by
  classical
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  choose z hz he using fun x => phase (c x)
  let v (x : Dual H) := if x ∈ Q then (t:ℂ)*z x else 0
  have hm : t * (∑ x ∈ Q, ‖c x‖) = ‖∑ x ∈ B, c x * v x‖ := by
    have hh (x : Dual H) : c x * v x = if x ∈ Q then (t:ℂ) * (‖c x‖ : ℂ) else 0 := by
      unfold v
      split
      · rw [mul_left_comm,he]
      · simp
    simp_rw [hh]
    rw [sum_ite_mem,inter_eq_right.mpr hQ,←Finset.mul_sum,←Complex.ofReal_sum,
      norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ht,abs_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _)]
  rw [hm]
  refine (norm_le_norm_add_norm_sub (∑ x ∈ B, c x * oneSide Q z t x) _).trans
    (add_le_add (oneSide_bound hd hz ht ht' hb) ?_)
  rw [←sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro x hx
  rw [←mul_sub,norm_mul]
  have hn : x ≠ 0 := fun e => h0 (e ▸ hx)
  exact mul_le_mul_of_nonneg_left (approximate hd hz ht ht' hn) (norm_nonneg _)

omit [IsTopologicalGroup H] in
theorem max_point (B : Finset (Dual H)) (c : Dual H → ℂ) :
    ∃ y, ∀ u, ‖fourier B c u‖ ≤ ‖fourier B c y‖ := by
  obtain ⟨y,_,hy⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (continuous_fourier B c).norm.continuousOn
  exact ⟨y,fun u => hy (Set.mem_univ u)⟩

theorem union_estimate {B : Finset (Dual H)} (h0 : 0 ∉ B)
    {K : ℕ} (f : Dual H → Fin K)
    (hd : ∀ j, AddDissociated {x | x ∈ B ∧ f x = j})
    (c : Dual H → ℂ) :
    ∃ y, (∑ x ∈ B, ‖c x‖) ≤ 16*((K:ℝ)+1)^2 * ‖fourier B c y‖ := by
  classical
  obtain ⟨y,hy⟩ := max_point B c
  let t := 1/(4*((K:ℝ)+1))
  have hp : 0 < t := by unfold t; positivity
  have ht : t ≤ 1 := by
    unfold t
    rw [div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) K]
  let C := ‖fourier B c y‖
  let S := ∑ x ∈ B, ‖c x‖
  have hC : 0 ≤ C := norm_nonneg _
  have hS : 0 ≤ S := sum_nonneg fun _ _ => norm_nonneg _
  have h (j : Fin K) : t * (∑ x ∈ B with f x = j, ‖c x‖) ≤ 2*C + S*(2*t^2) := by
    apply one_part h0 (filter_subset _ _) _ hp.le ht hy
    simpa using hd j
  have hh := sum_le_sum (s := univ) (fun j _ => h j)
  rw [←Finset.mul_sum,sum_fiberwise,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at hh
  have hle : t*S ≤ ((K:ℝ)+1)*(2*C+S*(2*t^2)) :=
    hh.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  refine ⟨y,?_⟩
  change S ≤ 16*((K:ℝ)+1)^2*C
  unfold t at hle
  have hk : 0 < (K:ℝ)+1 := by positivity
  field_simp at hle
  linarith

end Sidon.Riesz
end
