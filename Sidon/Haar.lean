module
public import Sidon.Forward
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Use Haar measure normalized on the whole compact group. Orthogonality and multiplication by
one more factor give the recursion for the Fourier coefficients of the Riesz product.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

abbrev Dual (H : Type*) [CommGroup H] [TopologicalSpace H] := Additive (PontryaginDual H)

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]

def char (x : Dual H) (y : H) : ℂ := (x.toMul y : ℂ)

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma continuous_char (x : Dual H) : Continuous (char x) :=
  continuous_subtype_val.comp (map_continuous x.toMul)

omit [IsTopologicalGroup H] [CompactSpace H] in
@[simp] lemma norm_char (x : Dual H) (y : H) : ‖char x y‖ = 1 := Circle.norm_coe _

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma char_neg (x : Dual H) (y : H) : char (-x) y = conj (char x y) :=
  Circle.coe_inv_eq_conj _

def product (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (y : H) : ℝ :=
  ∏ x ∈ Q, (1 + t * (z x * conj (char x y)).re)

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma continuous_product (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) :
    Continuous (product Q z t) := by
  unfold product
  exact continuous_finsetProd _ (fun x _ =>
    continuous_const.add (continuous_const.mul (Complex.continuous_re.comp
      (continuous_const.mul (continuous_star.comp (continuous_char x))))))

omit [IsTopologicalGroup H] [CompactSpace H] in
lemma product_nn (Q : Finset (Dual H)) {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (y : H) : 0 ≤ product Q z t y := by
  apply prod_nonneg
  intro x _
  have hx : ‖z x * conj (char x y)‖ ≤ 1 := by simpa using hz x
  have hh := (abs_le.mp ((Complex.abs_re_le_norm _).trans hx)).1
  nlinarith

variable [MeasurableSpace H] [BorelSpace H]

abbrev mu (H : Type*) [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [MeasurableSpace H] [BorelSpace H] : Measure H :=
  Measure.haarMeasure ⊤

instance prob : IsProbabilityMeasure (mu H) := ⟨Measure.haarMeasure_self (K₀ := ⊤)⟩

lemma intC {f : H → ℂ} (hf : Continuous f) : Integrable f (mu H) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma intR {f : H → ℝ} (hf : Continuous f) : Integrable f (mu H) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def coeff (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (a : Dual H) : ℂ :=
  ∫ y, char a y * (product Q z t y : ℂ) ∂mu H

lemma int_term (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :
    Integrable (fun y => char a y * (product Q z t y : ℂ)) (mu H) :=
  intC ((continuous_char _).mul (Complex.continuous_ofReal.comp (continuous_product _ _ _)))

lemma coeff_zero (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) :
    coeff Q z t 0 = ((∫ y, product Q z t y ∂mu H : ℝ) : ℂ) := by
  simp only [coeff,show char (0 : Dual H) = fun _ => 1 from rfl,one_mul,integral_complex_ofReal]

variable [DecidableEq (Dual H)]

lemma coeff_empty (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :
    coeff ∅ z t a = if a = 0 then 1 else 0 := by
  by_cases ha : a = 0
  · subst a
    simp [coeff_zero,product]
  have hx : ∃ x, char a x ≠ 1 := by
    by_contra! hn
    exact ha (Additive.toMul.injective (PontryaginDual.ext fun x => Subtype.ext (hn x)))
  obtain ⟨x,hx⟩ := hx
  have he := integral_mul_left_eq_self (μ := mu H) (char a) x
  have eq (y) : char a (x*y) = char a x * char a y := by
    simp [char,map_mul]
  simp_rw [eq] at he
  rw [integral_const_mul] at he
  simp only [coeff,product,prod_empty,Complex.ofReal_one,mul_one,ite_eq_right ha]
  by_contra hn
  exact hx ((mul_eq_right₀ hn).mp he)

lemma coeff_step {Q : Finset (Dual H)} {x : Dual H} (hx : x ∉ Q)
    (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :
    coeff (insert x Q) z t a = coeff Q z t a + (t:ℂ)/2 *
      (z x * coeff Q z t (a-x) + conj (z x) * coeff Q z t (a+x)) := by
  let f (b : Dual H) (y : H) := char b y * (product Q z t y : ℂ)
  have fi (b) : Integrable (f b) (mu H) := int_term Q z t b
  have id (y : H) : char a y * (product (insert x Q) z t y : ℂ) =
      f a y + (t:ℂ)/2 * (z x * f (a-x) y + conj (z x) * f (a+x) y) := by
    have hp : product (insert x Q) z t y = (1+t*(z x * conj (char x y)).re)*product Q z t y :=
      prod_insert hx
    have he : char (a-x) y = char a y * conj (char x y) := by
      rw [sub_eq_add_neg,←char_neg]
      rfl
    have hh := Complex.add_conj (z x * conj (char x y))
    rw [map_mul,starRingEnd_self_apply,Complex.ofReal_mul,Complex.ofReal_ofNat] at hh
    unfold f
    rw [hp,he,show char (a+x) y = char a y * char x y from rfl]
    push_cast
    linear_combination -(t:ℂ) / 2 * char a y * (product Q z t y : ℂ) * hh
  unfold coeff
  simp_rw [id]
  have h1 := (fi (a-x)).const_mul (z x)
  have h2 := (fi (a+x)).const_mul (conj (z x))
  have h3 : Integrable (fun y => z x * f (a-x) y + conj (z x) * f (a+x) y) (mu H) :=
    h1.add h2
  rw [integral_add (fi a) (h3.const_mul ((t:ℂ)/2)),integral_const_mul,
    integral_add h1 h2,integral_const_mul,integral_const_mul]

end Sidon.Riesz
end
