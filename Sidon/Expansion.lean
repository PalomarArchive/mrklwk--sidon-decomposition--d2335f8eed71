module
public import Sidon.Signs
public import Mathlib.Topology.Algebra.PontryaginDual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Group the expansion of the product by the cardinality and sum of each subset. Orthogonality
computes the sum of squares of the resulting coefficients, averaged over the signs.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

def key (E : Finset G) : ℕ × G := (E.card,∑ x ∈ E, x)

def keys (A : Finset G) := range (A.card+1) ×ˢ sums A

lemma key_mem (E : Finset G) (hE : E ∈ A.powerset) : key E ∈ keys A :=
  mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (card_le_card (mem_powerset.mp hE))),
    mem_image_of_mem _ hE⟩

def coefficient (t : ℝ) (ω : Signs A) (p : ℕ × G) : ℝ :=
  ∑ E ∈ A.powerset with key E = p, t ^ E.card * walsh ω E

theorem energy (t : ℝ) (A : Finset G) :
    (∑ ω : Signs A, ∑ p ∈ keys A, (coefficient t ω p)^2) =
      Fintype.card (Signs A) * (1+t^2)^A.card := by
  have hh (p : ℕ × G) : (∑ ω : Signs A, (coefficient t ω p)^2) =
      Fintype.card (Signs A) * ∑ E ∈ A.powerset with key E = p, (t ^ E.card)^2 :=
    parseval _ (fun E hE => mem_powerset.mp (mem_filter.mp hE).1) (fun E => t ^ E.card)
  rw [sum_comm]
  simp_rw [hh]
  rw [←Finset.mul_sum,sum_fiberwise_of_maps_to key_mem]
  have he := prod_one_add (f := fun _ : G => t^2) A
  simp only [prod_const] at he
  rw [he]
  simp_rw [←pow_mul,mul_comm _ 2]

/-- An evaluation of the frequencies at a point of the compact group. -/
structure Evaluation (G : Type*) [AddCommGroup G] where
  val : G → ℂ
  unit : ∀ x, ‖val x‖ = 1
  zero : val 0 = 1
  add : ∀ x y, val (x+y) = val x * val y

lemma eval_sum (w : Evaluation G) (E : Finset G) :
    w.val (∑ x ∈ E, x) = ∏ x ∈ E, w.val x := by
  induction E using Finset.induction_on with
  | empty => simp [w.zero]
  | @insert x E hx ih => rw [sum_insert hx,w.add,ih,prod_insert hx]

def poly (t : ℝ) (ω : Signs A) (u : ℂ) (w : Evaluation G) :=
  ∏ x ∈ A, (1 + (t:ℂ) * ((eps ω x : ℂ) * (u * w.val x)))

theorem expansion (t : ℝ) (ω : Signs A) (u : ℂ) (w : Evaluation G) :
    poly t ω u w = ∑ p ∈ keys A, (coefficient t ω p : ℂ) * (u^p.1 * w.val p.2) := by
  unfold poly
  rw [prod_one_add,←sum_fiberwise_of_maps_to (key_mem (A := A))]
  apply sum_congr rfl
  intro p _
  rw [coefficient,Complex.ofReal_sum,Finset.sum_mul]
  apply sum_congr rfl
  intro E hE
  have he : key E = p := (mem_filter.mp hE).2
  subst p
  simp only [key,walsh,Complex.ofReal_mul,Complex.ofReal_prod,Complex.ofReal_pow,
    prod_mul_distrib,prod_const,eval_sum]
  ring

theorem upper (t : ℝ) (ω : Signs A) {u : ℂ} (hu : ‖u‖ = 1) (w : Evaluation G) :
    ‖poly t ω u w‖^2 ≤ ((keys A).card : ℝ) * ∑ p ∈ keys A, (coefficient t ω p)^2 := by
  rw [expansion]
  have hh := norm_sum_le (keys A) (fun p => (coefficient t ω p : ℂ) * (u^p.1 * w.val p.2))
  simp only [norm_mul,norm_pow,hu,one_pow,w.unit,mul_one,Complex.norm_real,Real.norm_eq_abs] at hh
  refine (pow_le_pow_left₀ (norm_nonneg _) hh 2).trans ?_
  simpa [sq_abs] using sum_mul_sq_le_sq_mul_sq (keys A) (fun _ => (1:ℝ))
    (fun p => |coefficient t ω p|)

end Arithmetic
end Sidon
end
