module
public import Sidon.Counting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Apply the counting lemma at a fixed number of repetitions. The probability of each record
entry and the number of values it can take have been estimated separately.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
include h

variable [NeZero M]

lemma count_occurring (q : Fin (A.card+1)) (P : Trials A d M → Prop)
    [DecidablePred P] (r : ℝ) (hr : chance P ≤ r) :
    (#{p ∈ (univ : Finset (Trials A d M)) ×ˢ maps A d | P (h.draw q p.1 p.2)} : ℝ) ≤
      (↑(#((univ : Finset (Trials A d M)) ×ˢ maps A d)) : ℝ) * r := by
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg _))
  unfold chance
  rw [←h.uniform q, ←sum_boole,sum_product]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro φ _
  by_cases hp : P (h.draw q y φ) <;> simp [hp]

def allowance (i M : ℕ) {L : ℕ} (p : Fin L × Address A) :=
  min 1 (M * h.rate i p.2.2.val p.1.val p.2.1.val)

theorem by_repetitions (q : Fin (A.card+1)) {k L : ℕ}
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card)
    (hn : 0 < A.card) (hL : M * A.card ≤ L) :
    (d : ℝ) * log 2 * (𝔼 u : Trials A d M, h.support q.val u) ≤
      k * ∑ p : Fin L × Address A, cost (h.allowance q.val M p) (capacity d p.1.val) := by
  let T := (univ : Finset (Trials A d M))
  let R (y : Trials A d M) (φ : Fin d → Finset G) (p : Fin L × Address A) :=
    h.report q.val (h.draw q y φ) p.1.val p.2
  have he (y : Trials A d M) (φ : Fin d → Finset G) :
      unpack (R y φ) = h.payload q.val (h.draw q y φ) :=
    h.unpack_report q.val _ hn hL
  have hc := counting_nonneg hA T R
    (fun _ r => part q (unpack r) 1) (fun _ r => part q (unpack r) (-1))
    (fun _ r => target (unpack r))
    (by
      intro y _ φ _
      rw [he]
      exact ⟨parts _ _,h.recover q _ φ (h.draw_at q y φ)⟩)
    (h.allowance q.val M) (fun p => capacity d p.1.val)
    (fun p => le_min zero_le_one (mul_nonneg (Nat.cast_nonneg _) (h.rate_nn _ _ _ _)))
    (fun p => min_le_left _ _) (fun p => cap_one _ _)
    (fun y p => values y p.1.val p.2) (fun y _ p => values_card _ _ _)
    (fun y _ φ _ p => h.report_mem _ _ _ _ _ (h.draw_other q y φ p.2))
    (fun p => h.count_occurring q
      (fun u : Trials A d M => h.report q.val u p.1.val p.2 ≠ none)
      _ (h.frequency _ _ _))
  simp_rw [he,h.card_parts] at hc
  unfold T at hc
  rw [h.uniform q (h.support q.val)] at hc
  have hp : 0 < (↑(#((univ : Finset (Trials A d M)) ×ˢ maps A d)) : ℝ) := by
    rw [card_product,card_univ,card_maps]
    positivity
  apply le_of_mul_le_mul_left _ hp
  rw [mul_left_comm _ ((d:ℝ) * log 2),mul_left_comm _ (k:ℝ)]
  exact hc

theorem sum_allowance (i L t : ℕ) :
    (∑ p : Fin L × Address A, cost (h.allowance i (16^t) p) (capacity d p.1.val)) =
      h.budget d i L t := by
  unfold allowance budget
  simp only [Fintype.sum_prod_type,Nat.cast_pow,Nat.cast_ofNat]
  rw [←Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro l _
  rw [sum_comm,←Fin.sum_univ_eq_sum_range]

end Fails

theorem fixed {G : Type*} [AddCommGroup G] [DecidableEq G] : FixedEstimate G := by
  intro A k d hA h i hi t L hL
  let q : Fin (A.card+1) := ⟨i,hi.1.trans (Nat.lt_succ_self _)⟩
  rw [←h.sum_allowance]
  exact h.by_repetitions q hA ((Nat.zero_le _).trans_lt hi.1) hL

end Sidon
end
