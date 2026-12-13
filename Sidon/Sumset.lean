module
public import Sidon.Compression
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Give each representation an exponential weight depending on its length and the number of
distinct summands. The sum of the weights factors over the original set.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

namespace Arithmetic

variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G}

def sums (A : Finset G) := A.powerset.image fun E => ∑ x ∈ E, x

theorem represent {s : G} (hs : s ∈ sums A) :
    ∃ c : G → ℕ, total A c = s ∧ (∑ x ∈ A, c x) ≤ A.card ∧
      AddDissociated (supp A c : Set G) := by
  obtain ⟨E,hE,rfl⟩ := mem_image.mp hs
  have h := mem_powerset.mp hE
  obtain ⟨c,hc,ht,hd⟩ := compress A (fun x => if x ∈ E then 1 else 0)
  refine ⟨c,?_,ht.trans ?_,hd⟩
  · rw [hc]
    simp only [total,ite_smul,one_smul,zero_smul,sum_ite_mem,inter_eq_right.mpr h]
  · rw [sum_ite_mem,inter_eq_right.mpr h]
    simpa using card_le_card h

def wt (a b : ℝ) (k : ℕ) := exp (-a * k - if 0 < k then b else 0)

lemma wt_sum {a b : ℝ} (ha : 0 < a) (hb : exp (-b) ≤ a^2) (n : ℕ) :
    (∑ k ∈ range (n+1), wt a b k) ≤ exp a := by
  let f (k : ℕ) := exp (-a * k - b)
  have h (k : ℕ) : a * f (k+1) ≤ f k - f (k+1) := by
    have he : exp a * f (k+1) = f k := by
      unfold f
      rw [←exp_add]
      push_cast
      congr 1
      ring
    have hm := mul_le_mul_of_nonneg_right (add_one_le_exp a) (show 0 ≤ f (k+1) by unfold f; positivity)
    rw [he] at hm
    linarith
  have he : a * (∑ k ∈ range n, f (k+1)) ≤ a^2 := by
    rw [Finset.mul_sum]
    refine (sum_le_sum (fun k _ => h k)).trans ?_
    rw [sum_range_sub']
    simpa [f] using (sub_le_self (exp (-b)) (show 0 ≤ f n by unfold f; positivity)).trans hb
  have hh : (∑ k ∈ range n, f (k+1)) ≤ a := by
    apply le_of_mul_le_mul_left _ ha
    rwa [←sq]
  rw [sum_range_succ']
  have hz : wt a b 0 = 1 := by simp [wt]
  rw [hz]
  refine le_trans (add_le_add_left ?_ _) (add_one_le_exp a)
  simpa [wt,f] using hh

omit [AddCommGroup G] [DecidableEq G] in
lemma wt_prod (A : Finset G) (c : G → ℕ) (a b : ℝ) :
    (∏ x : ↥A, wt a b (c x.val)) =
      exp (-a * (∑ x ∈ A, c x : ℕ) - (supp A c).card * b) := by
  change (∏ x ∈ A.attach, wt a b (c x.val)) = _
  rw [prod_attach A (fun x => wt a b (c x))]
  unfold wt
  rw [←exp_sum,sum_sub_distrib,←Finset.mul_sum,←Nat.cast_sum,←sum_filter,sum_const,nsmul_eq_mul]
  rfl

/-- The number of subset sums is bounded in terms of the largest
quasi-independent subset. The parameters a and b are independent of A. -/
theorem sums_bound {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : exp (-b) ≤ a^2)
    {r : ℕ} (hr : ∀ Q ⊆ A, AddDissociated (Q : Set G) → Q.card ≤ r) :
    ((sums A).card : ℝ) ≤ exp (2*a*A.card + r*b) := by
  have rep (s : G) : ∃ c : G → ℕ, s ∈ sums A →
      total A c = s ∧ (∑ x ∈ A, c x) ≤ A.card ∧ AddDissociated (supp A c : Set G) := by
    by_cases hs : s ∈ sums A
    · obtain ⟨c,hc⟩ := represent hs
      exact ⟨c,fun _ => hc⟩
    · exact ⟨0,fun h => (hs h).elim⟩
  choose c hc using rep
  let e (s : G) (x : ↥A) := c s x.val
  have inj : Set.InjOn e (sums A : Set G) := by
    intro s hs t ht he
    rw [←(hc s hs).1,←(hc t ht).1]
    apply sum_congr rfl
    intro x hx
    rw [show c s x = c t x from congrFun he ⟨x,hx⟩]
  let T : Finset (↥A → ℕ) := Fintype.piFinset (fun _ => range (A.card+1))
  let w (v : ↥A → ℕ) := ∏ x, wt a b (v x)
  have hs : (sums A).image e ⊆ T := by
    intro v hv
    obtain ⟨s,hs,rfl⟩ := mem_image.mp hv
    refine Fintype.mem_piFinset.mpr fun x => mem_range.mpr (Nat.lt_succ_of_le ?_)
    exact (single_le_sum (f := c s) (fun _ _ => Nat.zero_le _) x.property).trans (hc s hs).2.1
  have hw (s : G) (hs : s ∈ sums A) : exp (-a*A.card - r*b) ≤ w (e s) := by
    unfold w e
    rw [wt_prod,exp_le_exp]
    have hl := (hc s hs).2.1
    have hd := hr (supp A (c s)) (filter_subset _ _) (hc s hs).2.2
    have h₁ := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr hl) ha.le
    have h₂ := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hd) hb.le
    linarith
  have hx := sum_le_sum_of_injOn (s := sums A) (t := T) (g := w)
    (f := fun _ => exp (-a*A.card - r*b)) e inj hs hw
    (fun v _ _ => prod_nonneg (fun x _ => (exp_pos _).le))
  rw [sum_const,nsmul_eq_mul] at hx
  have hu : (∑ v ∈ T, w v) ≤ exp (A.card * a) := by
    unfold T w
    rw [sum_prod_piFinset _ (fun _ : ↥A => wt a b),prod_const,card_univ,Fintype.card_coe,
      exp_nat_mul]
    exact pow_le_pow_left₀ (sum_nonneg fun _ _ => (exp_pos _).le) (wt_sum ha ht _) _
  apply le_of_mul_le_mul_right _ (exp_pos (-a*A.card - r*b))
  refine (hx.trans hu).trans (le_of_eq ?_)
  rw [←exp_add]
  congr 1
  ring

end Arithmetic
end Sidon
end
