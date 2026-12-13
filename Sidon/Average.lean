module
public import Sidon.Requests
public import Sidon.Record
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-! Finite independent repetitions. This file works with uniform averages
and proves the exact first-occurrence identity before any estimates. -/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

open scoped Classical in
def ind (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem ind_true {P : Prop} (h : P) : ind P = 1 := by simp [ind,h]
@[simp] theorem ind_false {P : Prop} (h : ¬P) : ind P = 0 := by simp [ind,h]
theorem ind_nn (P : Prop) : 0 ≤ ind P := by unfold ind; split <;> norm_num
theorem ind_le (P : Prop) : ind P ≤ 1 := by unfold ind; split <;> norm_num

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω] {M : ℕ}

omit [Nonempty Ω] in
theorem avg_cons (F : (Fin (M+1) → Ω) → ℝ) :
    (𝔼 u, F u) = 𝔼 a, 𝔼 v : Fin M → Ω, F (Fin.cons a v) := by
  let e := Fin.consEquiv (fun _ : Fin (M+1) => Ω)
  rw [← Fintype.expect_equiv e (fun p => F (e p)) F (fun _ => rfl),
      ← univ_product_univ, expect_product]
  rfl

theorem avg_total (M : ℕ) (f : Ω → ℝ) :
    (𝔼 u : Fin M → Ω, ∑ b, f (u b)) = M * 𝔼 a, f a := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [avg_cons]
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      expect_add_distrib, Fintype.expect_const, ih]
    push_cast
    ring

/-- In the first repetition satisfying P, the stronger condition Q holds. -/
def first (P Q : Ω → Prop) (u : Fin M → Ω) : Prop :=
  ∃ b, Q (u b) ∧ ∀ c < b, ¬P (u c)

omit [Fintype Ω] [Nonempty Ω] in
theorem first_cons {P Q : Ω → Prop} (hq : ∀ a, Q a → P a) (a : Ω) (u : Fin M → Ω) :
    ind (first P Q (Fin.cons a u)) =
      ind (Q a) + (1 - ind (P a)) * ind (first P Q u) := by
  have e : first P Q (Fin.cons a u) ↔ Q a ∨ (¬P a ∧ first P Q u) := by
    unfold first
    rw [Fin.exists_fin_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.forall_fin_succ, Fin.succ_lt_succ_iff,
      Fin.not_lt_zero]
    grind
  rw [e]
  by_cases h : P a
  · simp [h]
  · have hq' : ¬Q a := fun q => h (hq a q)
    simp [h,hq']

theorem first_average (M : ℕ) {P Q : Ω → Prop} (hq : ∀ a, Q a → P a) :
    (𝔼 u : Fin M → Ω, ind (first P Q u)) * (𝔼 a, ind (P a)) =
      (1 - (1 - (𝔼 a, ind (P a))) ^ M) * (𝔼 a, ind (Q a)) := by
  induction M with
  | zero => simp [first,ind]
  | succ M ih =>
    rw [avg_cons]
    simp_rw [first_cons hq, expect_add_distrib, Fintype.expect_const, ← mul_expect]
    rw [← expect_mul, expect_sub_distrib, Fintype.expect_const, pow_succ]
    linear_combination (1 - (𝔼 a, ind (P a))) * ih

end Sidon
end
