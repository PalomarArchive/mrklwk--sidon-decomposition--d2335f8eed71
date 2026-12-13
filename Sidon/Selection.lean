module
public import Sidon.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Select one level for all repetitions. A weighted Cauchy–Schwarz estimate controls the number
of occurrences at every other level, and the total increase of the heights guarantees a
level of positive weight.
-/

@[expose] public section
noncomputable section
open Finset Real
namespace Sidon.Process
variable {G Ω : Type*} [DecidableEq G] (p : Process G Ω)

theorem occ_zero {n j : ℕ} (i : ℕ) {x : G} (h : p.reach n j x = 0) :
    p.occ n i j x = 0 := by
  refine sum_eq_zero fun t ht => ?_
  refine sum_eq_zero fun w hw => ?_
  split
  · rename_i hall
    have hp := (p.reach_pos hw hall.2).trans_le (p.reach_mono (mem_range.mp ht).le j x)
    exact (ne_of_gt hp h).elim
  · rfl

theorem occ_cauchy (n i j : ℕ) :
    (∑ x ∈ p.A, √(p.occ n i j x))^2 ≤
      p.S n j * (∑ x ∈ p.A, p.occ n i j x * (1 / √(p.reach n j x))) := by
  let f (x : G) := √(p.reach n j x)
  let g (x : G) := p.occ n i j x * (1 / f x)
  have hf (x : G) : 0 ≤ f x := sqrt_nonneg _
  have hg (x : G) : 0 ≤ g x := mul_nonneg (p.occ_nonneg n i j x) (by unfold f; positivity)
  have he (x : G) : √(p.occ n i j x) = √(f x) * √(g x) := by
    rw [← sqrt_mul (hf x)]
    by_cases h : p.reach n j x = 0
    · simp [g,f,p.occ_zero i h,h]
    have hp : f x ≠ 0 := (sqrt_pos_of_pos (lt_of_le_of_ne (p.reach_nonneg n j x) (Ne.symm h))).ne'
    unfold g
    congr 1
    field_simp
  rw [sum_congr rfl (fun x _ => he x)]
  apply le_trans (pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (Real.sum_sqrt_mul_sqrt_le p.A hf hg) 2)
  rw [mul_pow, sq_sqrt (sum_nonneg fun x _ => hf x), sq_sqrt (sum_nonneg fun x _ => hg x)]
  exact le_rfl

/-- Once the reaching estimates are known, the occurrence estimates follow
from the step comparisons by Cauchy–Schwarz. -/
theorem bound_occ (n i j : ℕ)
    (h : (2:ℝ)^j * p.S n j ≤ 2^i * (2 * p.S n (i+1))) :
    (2:ℝ)^i * (∑ x ∈ p.A, √(p.occ n i j x)) ≤ 2^j * (2 * p.S n (i+1)) := by
  let L := ∑ x ∈ p.A, √(p.occ n i j x)
  let V := ∑ x ∈ p.A, p.occ n i j x * (1 / √(p.reach n j x))
  have hV : 0 ≤ V := sum_nonneg fun x _ => mul_nonneg (p.occ_nonneg _ _ _ _) (by positivity)
  have hs (j : ℕ) : 0 ≤ p.S n j := sum_nonneg fun _ _ => sqrt_nonneg _
  have h8 (m : ℕ) : (8:ℝ)^m = (2^m)^3 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  have hm : (8:ℝ)^i * V ≤ 8^j * (2 * p.S n (i+1)) := p.weighted_occ _ _ _
  rw [h8 i, h8 j] at hm
  have hprod := mul_le_mul h hm (by positivity)
    (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hs _)))
  have hsq : ((2:ℝ)^i * L)^2 ≤ (2^j * (2 * p.S n (i+1)))^2 := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (2:ℝ)^i * 2^j)
    calc
      _ = (2:ℝ)^j * ((2^i)^3 * L^2) := by ring
      _ ≤ 2^j * ((2^i)^3 * (p.S n j * V)) := by
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (p.occ_cauchy n i j) (by positivity)) (by positivity)
      _ = _ := by ring
      _ ≤ _ := hprod
      _ = _ := by ring
  have hr := hs (i+1)
  exact le_of_sq_le_sq hsq (by positivity)

/-- At least one point advances at each step, for every outcome. -/
theorem total_height {w : Ω} (hw : w ∈ p.W) (t : ℕ) :
    t ≤ ∑ x ∈ p.A, p.height t w x := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    obtain ⟨x,hx⟩ := (p.choice_spec hw t).1
    apply Nat.succ_le_of_lt
    apply lt_of_le_of_lt ih
    apply sum_lt_sum (fun y _ => p.height_mono (Nat.le_succ t) w y)
    exact ⟨x,p.layer_subset hw _ _ hx,by rw [p.height_step, ite_eq_left hx]; omega⟩

theorem sum_reach (n : ℕ) :
    (n : ℝ) * p.W.card ≤ ∑ j ∈ range n, ∑ x ∈ p.A, p.reach n (j+1) x := by
  have hid (w : Ω) (x : G) :
      (∑ j ∈ range n, if j+1 ≤ p.height n w x then (1:ℝ) else 0) = p.height n w x := by
    have hf : (range n).filter (fun j => j+1 ≤ p.height n w x) = range (p.height n w x) := by
      have h := p.height_le n w x
      ext j
      simp only [mem_filter,mem_range]
      omega
    rw [sum_boole, hf, card_range]
  unfold reach visits
  simp_rw [sum_comm (s := p.A) (t := p.W)]
  rw [sum_comm]
  simp_rw [sum_comm (s := range n) (t := p.A), hid]
  calc
    _ = ∑ _w ∈ p.W, (n : ℝ) := by simp [mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro w hw
      exact_mod_cast p.total_height hw n

theorem sum_levels (n : ℕ) (hn : n = p.A.card) (hw : p.W.Nonempty) :
    p.S n 0 ≤ ∑ j ∈ range n, p.S n (j+1) := by
  have hW : 0 < (p.W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos hW)
  calc
    _ = (n:ℝ) * p.W.card := by
      unfold S
      simp only [reach_zero,sum_const,nsmul_eq_mul]
      rw [mul_assoc, ← sq, sq_sqrt hW.le, hn]
    _ ≤ _ := p.sum_reach n
    _ ≤ _ := by
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro j _
      unfold S
      rw [Finset.sum_mul]
      apply sum_le_sum
      intro x _
      have h : p.reach n (j+1) x ≤ (p.W.card : ℝ) := by
        unfold reach visits
        rw [sum_boole]
        exact_mod_cast card_le_card (filter_subset _ _)
      have hl := p.reach_nonneg n (j+1) x
      simpa only [← sq,sq_sqrt hl] using
        mul_le_mul_of_nonneg_left (sqrt_le_sqrt h) (sqrt_nonneg (p.reach n (j+1) x))

/-- The selection lemma. If n is the cardinality of A, there is a single
i < n for which the reach counts and the occurrence counts obey geometric
bounds in opposite directions. The same i works for the entire population. -/
theorem selection (n : ℕ) (hn : n = p.A.card) (ha : p.A.Nonempty) (hw : p.W.Nonempty) :
    ∃ i < n, 0 < p.S n (i+1) ∧ ∀ j : ℕ,
      (2:ℝ)^j * p.S n j ≤ 2^i * (2 * p.S n (i+1)) ∧
      (2:ℝ)^i * (∑ x ∈ p.A, √(p.occ n i j x)) ≤ 2^j * (2 * p.S n (i+1)) := by
  have hn' : 0 < n := by rw [hn]; exact card_pos.mpr ha
  have h0 : 0 < p.S n 0 := by
    have hA : 0 < (p.A.card : ℝ) := by exact_mod_cast card_pos.mpr ha
    have hW : 0 < (p.W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
    simp only [S,reach_zero,sum_const,nsmul_eq_mul]
    positivity
  obtain ⟨i,hi,hm⟩ := exists_max_image (range n)
    (fun j => (2:ℝ)^j * (2 * p.S n (j+1))) ⟨0,mem_range.mpr hn'⟩
  let T := (2:ℝ)^i * (2 * p.S n (i+1))
  have ht : 0 ≤ T := by
    have hs : 0 ≤ p.S n (i+1) := sum_nonneg fun _ _ => sqrt_nonneg _
    unfold T
    positivity
  have h0' : p.S n 0 ≤ T := by
    calc
      _ ≤ ∑ j ∈ range n, p.S n (j+1) := p.sum_levels _ hn hw
      _ ≤ ∑ j ∈ range n, (T / 2^j - T / 2^(j+1)) := by
        apply sum_le_sum
        intro j hj
        have h : (2:ℝ)^j * (2 * p.S n (j+1)) ≤ T := hm j hj
        rw [pow_succ]
        field_simp
        linarith
      _ ≤ T := by
        rw [sum_range_sub' (fun j => T / 2^j),pow_zero,div_one]
        exact sub_le_self _ (by positivity)
  have hp : 0 < p.S n (i+1) := by
    have hp' := h0.trans_le h0'
    unfold T at hp'
    by_contra! h
    exact (not_le_of_gt hp') (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h))
  refine ⟨i,mem_range.mp hi,hp,fun j => ?_⟩
  have hj : (2:ℝ)^j * p.S n j ≤ T := by
    cases j with
    | zero => simpa using h0'
    | succ j =>
      by_cases h : j < n
      · rw [pow_succ,mul_assoc]
        exact hm j (mem_range.mpr h)
      · have hz (x : G) : p.reach n (j+1) x = 0 := by
          unfold reach visits
          apply sum_eq_zero
          intro w _
          have := p.height_le n w x
          split <;> first | rfl | omega
        simpa [S,hz] using ht
  exact ⟨hj,p.bound_occ n i j hj⟩

end Sidon.Process
end
