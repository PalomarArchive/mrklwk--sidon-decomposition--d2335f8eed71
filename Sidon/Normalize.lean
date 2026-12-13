module
public import Sidon.Upper
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Pass from counts on the finite set of all arrays to uniform averages. The selected level
controls both the frequency of visits and the expected number of occurrences in retained
steps.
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

def reached (j : ℕ) (x : G) (w : Tape A V) := j ≤ h.process.height A.card w x

def r (j : ℕ) (x : G) := chance (h.reached j x)

def times (i j : ℕ) (x : G) (w : Tape A V) : Finset ℕ :=
  (range A.card).filter fun t => h.process.chosen t w = i ∧ x ∈ h.process.layer t w j

def m (i j : ℕ) (x : G) : ℝ := 𝔼 w, ((h.times i j x w).card : ℝ)

def scale (i : ℕ) := ∑ x : ↥A, √(h.r (i+1) x.val)

/-- Number of points which use the distinguished entry in a retained equation. -/
def support {M : ℕ} (i : ℕ) (u : Fin M → Tape A V) : ℝ :=
  ∑ x : ↥A, ind (first (h.reached i x.val) (h.reached (i+1) x.val) u)

lemma r_nn (j : ℕ) (x : G) : 0 ≤ h.r j x := chance_nn _
lemma m_nn (i j : ℕ) (x : G) : 0 ≤ h.m i j x :=
  expect_nonneg (fun _ _ => Nat.cast_nonneg _)

theorem r_eq (j : ℕ) (x : G) :
    (Fintype.card (Tape A V) : ℝ) * h.r j x = h.process.reach A.card j x := by
  unfold r chance
  rw [Fintype.card_mul_expect]
  change _ = ∑ w : Tape A V, if j ≤ h.process.height A.card w x then (1:ℝ) else 0
  apply sum_congr rfl
  intro w _
  by_cases h0 : j ≤ h.process.height A.card w x <;> simp [ind,reached,h0]

theorem m_eq (i j : ℕ) (x : G) :
    (Fintype.card (Tape A V) : ℝ) * h.m i j x = h.process.occ A.card i j x := by
  unfold m Process.occ Process.count
  rw [Fintype.card_mul_expect,sum_comm (s := range _)]
  apply sum_congr rfl
  intro w _
  rw [sum_boole]
  rfl

theorem S_eq (j : ℕ) :
    h.process.S A.card j = √(Fintype.card (Tape A V) : ℝ) * ∑ x : ↥A, √(h.r j x.val) := by
  unfold Process.S
  rw [← Finset.sum_attach h.process.A _,Finset.mul_sum]
  apply sum_congr rfl
  intro x _
  rw [← h.r_eq,sqrt_mul (by positivity)]

/-- Both bounds in the selection lemma, now with uniform probabilities. -/
def Selected (i : ℕ) : Prop :=
  i < A.card ∧ 0 < h.scale i ∧ ∀ j : ℕ,
    (2:ℝ)^j * (∑ x : ↥A, √(h.r j x.val)) ≤ 2^i * (2 * h.scale i) ∧
    (2:ℝ)^i * (∑ x : ↥A, √(h.m i j x.val)) ≤ 2^j * (2 * h.scale i)

theorem select : ∃ i, h.Selected i := by
  have ha : h.process.A.Nonempty :=
    (h.process.exists_point default (mem_univ _) 0).mono (h.process.valid default (mem_univ _) 0)
  obtain ⟨i,hi,hpos,hs⟩ := h.process.selection A.card rfl ha univ_nonempty
  let c := √(Fintype.card (Tape A V) : ℝ)
  have hc : 0 < c := by unfold c; positivity
  have he : h.process.S A.card (i+1) = c * h.scale i := h.S_eq _
  rw [he] at hpos
  refine ⟨i,hi,pos_of_mul_pos_right hpos hc.le,?_⟩
  intro j
  obtain ⟨h₁,h₂⟩ := hs j
  rw [he,h.S_eq j] at h₁
  have e : (∑ x ∈ h.process.A, √(h.process.occ A.card i j x)) =
      c * ∑ x : ↥A, √(h.m i j x.val) := by
    rw [← Finset.sum_attach h.process.A _,Finset.mul_sum]
    apply sum_congr rfl
    intro x _
    rw [← h.m_eq,sqrt_mul (by positivity)]
  rw [he,e] at h₂
  constructor
  · apply le_of_mul_le_mul_left _ hc
    rw [mul_left_comm c, mul_left_comm c, mul_left_comm c 2]
    exact h₁
  · apply le_of_mul_le_mul_left _ hc
    rw [mul_left_comm c, mul_left_comm c, mul_left_comm c 2]
    exact h₂

omit h in
private theorem compare_roots {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) (he : s ≤ r) :
    4*√s ≤ √r + 4*(s/√r) := by
  rcases hr.eq_or_lt with h0 | h0
  · have es : s = 0 := by linarith
    simp [es,← h0]
  have hp := sqrt_pos_of_pos h0
  apply le_of_mul_le_mul_right _ hp
  rw [add_mul,mul_assoc (4:ℝ) (s/√r),div_mul_cancel₀ _ hp.ne']
  nlinarith only [sq_nonneg (√r - 2*√s),sq_sqrt hr,sq_sqrt hs]

theorem support_lower {i : ℕ} (hi : h.Selected i) {T : ℕ}
    (hT : Fintype.card (Tape A V) ≤ T) :
    h.scale i ≤ 16 * ∑ t ∈ range (T+1),
      (𝔼 u : Fin (16^t) → Tape A V, h.support i u) / 4^t := by
  have ht (x : ↥A) : ∀ w, h.reached (i+1) x.val w → h.reached i x.val w :=
    fun w hw => Nat.le_trans (Nat.le_succ i) hw
  have hr (x : ↥A) : h.r (i+1) x.val ≤ h.r i x.val := by
    apply expect_le_expect
    intro w _
    by_cases hw : h.reached (i+1) x.val w
    · rw [ind_true hw,ind_true (ht x w hw)]
    · rw [ind_false hw]; exact ind_nn _
  have hp := (hi.2.2 i).1
  have hp' := le_of_mul_le_mul_left hp (by positivity)
  have hsum := sum_le_sum (s := (univ : Finset ↥A)) (fun x _ =>
    compare_roots (h.r_nn i x.val) (h.r_nn (i+1) x.val) (hr x))
  rw [← mul_sum,sum_add_distrib,← mul_sum] at hsum
  have hst : h.scale i ≤ 2 * ∑ x : ↥A, h.r (i+1) x.val / √(h.r i x.val) := by
    unfold scale at *
    linarith
  apply hst.trans
  have h1 := sum_le_sum (s := (univ : Finset ↥A)) fun x _ =>
    first_lower (h.reached i x.val) (h.reached (i+1) x.val) (ht x) hT
  apply (mul_le_mul_of_nonneg_left h1 (by norm_num : (0:ℝ) ≤ 2)).trans
  rw [← mul_sum,← mul_assoc, sum_comm]
  norm_num
  unfold support wins
  simp_rw [expect_sum_comm,div_eq_mul_inv,← Finset.sum_mul]
  exact le_rfl

end Fails
end Sidon
end
