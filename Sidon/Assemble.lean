module
public import Sidon.Tail
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Sum the inequalities for different numbers of repetitions. This reduces the finite partition
theorem to `FixedEstimate`, which is proved in `Sidon.Fixed`.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Fails
variable {G V : Type*} [AddCommGroup G] [DecidableEq G]
  {A : Finset G} [Fintype V] [Inhabited V] (h : Fails A V)
include h

def budget (d i L t : ℕ) :=
  ∑ l ∈ range L, ∑ j ∈ range (A.card+1), ∑ x : ↥A,
    cost (min 1 (16^t * h.rate i j l x.val)) (capacity d l)

theorem budget_bound {i : ℕ} (hi : h.Selected i) (d L T : ℕ) :
    (∑ t ∈ range T, h.budget d i L t / 4^t) ≤
      16 * 28 * h.scale i * (∑ l ∈ range L, width d l) := by
  unfold budget
  simp only [div_eq_mul_inv,Finset.sum_mul]
  rw [sum_comm, Finset.mul_sum]
  apply sum_le_sum
  intro l _
  rw [sum_comm]
  have hn : 0 ≤ 1 + log (capacity d l) := by
    have := log_nonneg (cap_one d l)
    positivity
  calc
    _ ≤ ∑ j ∈ range (A.card+1), ∑ x : ↥A,
        16 * √(h.rate i j l x.val) * (1 + log (capacity d l)) := by
      apply sum_le_sum
      intro j _
      rw [sum_comm]
      apply sum_le_sum
      intro x _
      simpa only [div_eq_mul_inv] using
        dyadic_cost (h.rate_nn i j l x.val) (cap_one d l) T
    _ ≤ _ := by
      simp only [← Finset.sum_mul,← Finset.mul_sum]
      have hp := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.sum_levels hi l (A.card+1)) (by norm_num : (0:ℝ) ≤ 16)) hn
      refine hp.trans ?_
      unfold width
      exact le_of_eq (by ring)

/-- If the record estimate holds for all repetitions up to the population
cutoff, failure of decomposition forces this numerical inequality. -/
theorem dimension_bound {i : ℕ} (hi : h.Selected i) (d k L T : ℕ)
    (hT : Fintype.card (Tape A V) ≤ T)
    (est : ∀ t ≤ T,
      (d : ℝ) * log 2 * (𝔼 u : Fin (16^t) → Tape A V, h.support i u) ≤
        k * h.budget d i L t) :
    (d : ℝ) * log 2 ≤ (16 * 16 * 28 * k) * (∑ l ∈ range L, width d l) := by
  have hd : 0 ≤ (d : ℝ) * log 2 :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  apply le_of_mul_le_mul_right _ hi.2.1
  apply le_trans (mul_le_mul_of_nonneg_left (h.support_lower hi hT) hd)
  rw [mul_left_comm,Finset.mul_sum ((range _)) _ ((d:ℝ)*log 2)]
  calc
    _ ≤ 16 * ∑ t ∈ range (T+1), (k:ℝ) * (h.budget d i L t / 4^t) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply sum_le_sum
      intro t ht
      rw [← mul_div_assoc,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (est t (Nat.le_of_lt_succ (mem_range.mp ht))) (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      refine (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (h.budget_bound hi d L (T+1)) (Nat.cast_nonneg k))
        (by norm_num : (0:ℝ) ≤ 16)).trans ?_
      exact le_of_eq (by ring)

end Fails

abbrev VectorLabel (d : ℕ) := Fin d → Bool

/-- The estimate required from one fixed number of repetitions. L is allowed
to be any upper bound on the total number of steps. -/
def FixedEstimate (G : Type*) [AddCommGroup G] [DecidableEq G] : Prop :=
  ∀ (A : Finset G) (k d : ℕ),
    (∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) →
    ∀ (h : Fails A (VectorLabel d)) (i : ℕ), h.Selected i →
    ∀ t L : ℕ, 16^t * A.card ≤ L →
      (d : ℝ) * log 2 * (𝔼 u : Fin (16^t) → Tape A (VectorLabel d), h.support i u) ≤
        k * h.budget d i L t

theorem conclude {G : Type*} [AddCommGroup G] [DecidableEq G]
    (verify : FixedEstimate G) {d k : ℕ}
    (hd : ∀ L : ℕ, (16 * 16 * 28 * k : ℝ) * (∑ l ∈ range L, width d l) < d * log 2)
    (A : Finset G)
    (hA : ∀ B ⊆ A, ∃ Q ⊆ B, AddDissociated (Q : Set G) ∧ B.card ≤ k * Q.card) :
    ∃ f : G → VectorLabel d, ∀ v, AddDissociated {x | x ∈ A ∧ f x = v} := by
  by_contra bad
  have h : Fails A (VectorLabel d) := bad
  obtain ⟨i,hi⟩ := h.select
  let T := Fintype.card (Tape A (VectorLabel d))
  let L := 16^T * A.card
  exact (hd L).not_ge (h.dimension_bound hi d k L T le_rfl
    (fun t ht => verify A k d hA h i hi t L
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) ht))))

end Sidon
end
