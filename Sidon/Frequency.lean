module
public import Sidon.Reports
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
For an entry to be recorded there must be both a request and an occurrence. At least one of
these counts must also reach the threshold for the recorded scale.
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

theorem mean_requests (a : Address A) :
    (𝔼 u : Trials A d M, (h.requests u a : ℝ)) = M * h.r a.2.val a.1.val := by
  unfold r chance
  rw [←avg_total]
  apply expect_congr rfl
  intro u _
  unfold requests Requests.active ind
  rw [sum_boole]
  rfl

theorem mean_occurrences (i : ℕ) (a : Address A) :
    (𝔼 u : Trials A d M, (h.occurrences i u a : ℝ)) = M * h.m i a.2.val a.1.val := by
  unfold m occurrences
  simp only [Nat.cast_sum]
  exact avg_total M (fun w => ((h.times i a.2.val a.1.val w).card : ℝ))

variable [NeZero M]

theorem frequency (i l : ℕ) (a : Address A) :
    chance (fun u : Trials A d M => h.report i u l a ≠ none) ≤
      min 1 (M * h.rate i a.2.val l a.1.val) := by
  refine le_min (chance_le _) ?_
  have hp : (0:ℝ) ≤ M := Nat.cast_nonneg _
  rw [rate,mul_min_of_nonneg _ _ hp,mul_min_of_nonneg _ _ hp,
    ←mul_div_assoc, mul_add,←h.mean_requests a,←h.mean_occurrences i a, chance]
  refine le_min (le_min ?_ ?_) ?_
  · apply expect_le_expect
    intro u _
    by_cases he : h.report i u l a ≠ none
    · rw [ind_true he]
      exact_mod_cast h.requests_pos ((h.report_ne _ _ _ _).mp he).1
    · rw [ind_false he]
      positivity
  · apply expect_le_expect
    intro u _
    by_cases he : h.report i u l a ≠ none
    · rw [ind_true he]
      exact_mod_cast ((h.report_ne _ _ _ _).mp he).1
    · rw [ind_false he]
      positivity
  · rw [le_div_iff₀ (by positivity),expect_mul,←expect_add_distrib]
    apply expect_le_expect
    intro u _
    by_cases he : h.report i u l a ≠ none
    · rw [ind_true he,one_mul]
      have hs : 16^l ≤ h.requests u a + h.occurrences i u a :=
        (h.size_bounds he).1.trans (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _))
      exact_mod_cast hs
    · rw [ind_false he,zero_mul]
      positivity

end Fails
end Sidon
end
