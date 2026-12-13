module
public import Sidon.Equations
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
The scale is the integer logarithm to base sixteen of the larger of the request and
occurrence counts. At most one scale at each address carries data. Summing over the scales
recovers the data.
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

def size (i : ℕ) (u : Trials A d M) (a : Address A) :=
  max (h.requests u a) (h.occurrences i u a)

lemma requests_pos {i : ℕ} {u : Trials A d M} {a : Address A}
    (ho : 0 < h.occurrences i u a) : 0 < h.requests u a := by
  by_contra! he
  have hz : h.occurrences i u a = 0 := by
    refine sum_eq_zero (fun b _ => ?_)
    by_contra hn
    have ha := h.times_reach (card_pos.mp (Nat.pos_of_ne_zero hn))
    exact he.not_gt (card_pos.mpr ⟨b,(Requests.mem_active _ _ _ _).mpr ha⟩)
  exact ho.ne' hz

theorem size_le (i : ℕ) (u : Trials A d M) (a : Address A) (hn : 0 < A.card) :
    h.size i u a ≤ M * A.card := by
  apply max_le
  · apply le_trans _ (Nat.le_mul_of_pos_right M hn)
    simpa [requests] using card_le_univ (Requests.active h.readAt u a)
  · unfold occurrences
    have ht (b : Fin M) : (h.times i a.2.val a.1.val (u b)).card ≤ A.card :=
      (card_le_card (filter_subset _ _)).trans (card_range _).le
    simpa using sum_le_sum (s := univ) (fun b _ => ht b)

variable [NeZero M] {L : ℕ}

def report (i : ℕ) (u : Trials A d M) (l : ℕ) (a : Address A) : Option (Contents d) :=
  if 0 < h.occurrences i u a ∧ Nat.log 16 (h.size i u a) = l then some (h.payload i u a)
  else none

theorem report_ne (i : ℕ) (u : Trials A d M) (l : ℕ) (a : Address A) :
    h.report i u l a ≠ none ↔ 0 < h.occurrences i u a ∧ Nat.log 16 (h.size i u a) = l := by
  simp [report]

theorem size_bounds {i l : ℕ} {u : Trials A d M} {a : Address A}
    (he : h.report i u l a ≠ none) :
    16^l ≤ h.size i u a ∧ h.size i u a < block l := by
  obtain ⟨ho,rfl⟩ := (h.report_ne _ _ _ _).mp he
  exact ⟨Nat.pow_log_le_self _ (ne_of_gt (ho.trans_le (le_max_right _ _))),
    Nat.lt_pow_succ_log_self (by decide) _⟩

omit h in
def unpack (R : Fin L × Address A → Option (Contents d)) (a : Address A) : Contents d :=
  ∑ l : Fin L, (R (l,a)).getD 0

theorem unpack_report (i : ℕ) (u : Trials A d M)
    (hn : 0 < A.card) (hL : M * A.card ≤ L) :
    unpack (fun p : Fin L × Address A => h.report i u p.1.val p.2) = h.payload i u := by
  funext a
  unfold unpack
  by_cases ho : 0 < h.occurrences i u a
  · have hs : 0 < h.size i u a := ho.trans_le (le_max_right _ _)
    have hl := (Nat.log_lt_self 16 hs.ne').trans_le ((h.size_le i u a hn).trans hL)
    let l : Fin L := ⟨_,hl⟩
    rw [sum_eq_single_of_mem l (mem_univ _)]
    · simp [l,report,ho]
    · intro b _ hb
      have ne : Nat.log 16 (h.size i u a) ≠ b.val := fun e => hb (Fin.ext e.symm)
      simp [report,ne]
  · simp [report,ho,h.payload_zero (Nat.eq_zero_of_not_pos ho)]

end Fails
end Sidon
end
