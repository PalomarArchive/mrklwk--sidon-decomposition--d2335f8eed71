module
public import Sidon.Remainder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-!
Combine the tests with phases z and iz. Their linear terms at the negative frequencies
cancel, including when a character is its own inverse.
-/

@[expose] public section
noncomputable section
open Finset MeasureTheory
open scoped BigOperators ComplexConjugate
namespace Sidon.Riesz

variable {H : Type*} [CommGroup H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H]
variable [MeasurableSpace H] [BorelSpace H]
variable [DecidableEq (Dual H)]

def rotate (z : Dual H → ℂ) (x : Dual H) := Complex.I * z x

def oneSide (Q : Finset (Dual H)) (z : Dual H → ℂ) (t : ℝ) (a : Dual H) :=
  coeff Q z t a - Complex.I * coeff Q (rotate z) t a

omit [MeasurableSpace H] [BorelSpace H] [IsTopologicalGroup H] [CompactSpace H] in
lemma linear_diff (Q : Finset (Dual H)) (z : Dual H → ℂ) (a : Dual H) :
    linear Q z a - Complex.I * linear Q (rotate z) a =
      if a ∈ Q then 2 * z a else 0 := by
  unfold linear
  rw [Finset.mul_sum,←sum_sub_distrib]
  have he (x : Dual H) :
      z x * delta (a-x) + conj (z x) * delta (a+x) - Complex.I *
        (rotate z x * delta (a-x) + conj (rotate z x) * delta (a+x)) =
        if a = x then 2 * z x else 0 := by
    rw [rotate,map_mul,Complex.conj_I]
    have aux (b c : ℂ) : z x*b + conj (z x)*c - Complex.I *
        (Complex.I*z x*b + -Complex.I*conj (z x)*c) = 2 * z x * b := by
      linear_combination (conj (z x)*c - z x*b) * Complex.I_sq
    rw [aux]
    simp [delta,sub_eq_zero,mul_ite]
  simp_rw [he]
  rw [sum_ite_eq]

theorem approximate {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {a : Dual H} (ha : a ≠ 0) :
    ‖oneSide Q z t a - (if a ∈ Q then (t:ℂ) * z a else 0)‖ ≤ 2*t^2 := by
  have hr : ∀ x, ‖rotate z x‖ ≤ 1 := fun x => by simpa [rotate] using hz x
  have he : (if a ∈ Q then (t:ℂ) * z a else 0) =
      (t:ℂ)/2 * (linear Q z a - Complex.I*linear Q (rotate z) a) := by
    rw [linear_diff]
    split <;> ring
  rw [he,oneSide]
  have id (A B C D : ℂ) :
      A - Complex.I * B - (t:ℂ)/2*(C - Complex.I*D) =
      (A - (t:ℂ)/2*C) - Complex.I * (B - (t:ℂ)/2*D) := by ring
  rw [id,two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (remainder hd hz ht ht' ha) (remainder hd hr ht ht' ha)

def fourier (B : Finset (Dual H)) (c : Dual H → ℂ) (y : H) := ∑ x ∈ B, c x * char x y

omit [MeasurableSpace H] [BorelSpace H] [DecidableEq (Dual H)] [IsTopologicalGroup H] [CompactSpace H] in
lemma continuous_fourier (B : Finset (Dual H)) (c : Dual H → ℂ) : Continuous (fourier B c) :=
  continuous_finsetSum B fun x _ => continuous_const.mul (continuous_char x)

theorem pairing {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {B : Finset (Dual H)}
    {c : Dual H → ℂ} {C : ℝ} (hb : ∀ y, ‖fourier B c y‖ ≤ C) :
    ‖∑ a ∈ B, c a * coeff Q z t a‖ ≤ C := by
  have hh := test hd hz ht ht' _ (continuous_fourier B c) hb
  have hi (a : Dual H) (_ : a ∈ B) :
      Integrable (fun y => c a * (char a y * (product Q z t y : ℂ))) (mu H) :=
    (int_term Q z t a).const_mul _
  simp only [fourier,Finset.sum_mul,mul_assoc] at hh
  rw [integral_finsetSum B hi] at hh
  simp_rw [integral_const_mul] at hh
  exact hh

theorem oneSide_bound {Q : Finset (Dual H)} (hd : AddDissociated (Q : Set (Dual H)))
    {z : Dual H → ℂ} (hz : ∀ x, ‖z x‖ ≤ 1)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) {B : Finset (Dual H)}
    {c : Dual H → ℂ} {C : ℝ} (hb : ∀ y, ‖fourier B c y‖ ≤ C) :
    ‖∑ a ∈ B, c a * oneSide Q z t a‖ ≤ 2*C := by
  have hr : ∀ x, ‖rotate z x‖ ≤ 1 := fun x => by simpa [rotate] using hz x
  simp only [oneSide,mul_sub,sum_sub_distrib,mul_left_comm _ Complex.I,←Finset.mul_sum]
  rw [two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_mul,Complex.norm_I,one_mul]
  exact add_le_add (pairing hd hz ht ht' hb) (pairing hd hr ht ht' hb)

end Sidon.Riesz
end
