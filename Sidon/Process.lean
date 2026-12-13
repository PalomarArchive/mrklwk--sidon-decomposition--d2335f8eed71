module
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! The adaptive choice in the proof of the finite decomposition theorem.
A finite population W represents all equally likely outcomes. Reach and occurrence
counts are not divided by the population size. The estimates are homogeneous. -/

@[expose] public section
noncomputable section
open Finset Real
namespace Sidon

/-- B w h is the support available in outcome w at the current levels h.
The selection argument uses only nonemptiness and containment in A. -/
structure Process (G Ω : Type*) where
  A : Finset G
  W : Finset Ω
  B : Ω → (G → ℕ) → Finset G
  valid : ∀ w ∈ W, ∀ h, B w h ⊆ A
  exists_point : ∀ w ∈ W, ∀ h, (B w h).Nonempty

namespace Process
variable {G Ω : Type*} [DecidableEq G] (p : Process G Ω)

def visits (H : Ω → G → ℕ) (j : ℕ) (x : G) : ℝ :=
  ∑ w ∈ p.W, if j ≤ H w x then (1:ℝ) else 0

def score (H : Ω → G → ℕ) (w : Ω) (j : ℕ) : ℝ :=
  (∑ x ∈ (p.B w (H w)).filter (fun x => H w x = j),
    1 / √(p.visits H j x)) / 8 ^ j

def choices (H : Ω → G → ℕ) (w : Ω) := (p.B w (H w)).image (H w)

/-- A single deterministic choice, depending only on the present levels and
the available support in this outcome. -/
def pick (H : Ω → G → ℕ) (w : Ω) : ℕ :=
  if h : (p.choices H w).Nonempty then
    (exists_max_image _ (p.score H w) h).choose
  else 0

def height : ℕ → Ω → G → ℕ
  | 0 => fun _ _ => 0
  | t+1 => fun w x =>
    let H := height t
    if x ∈ p.B w (H w) ∧ H w x = p.pick H w then H w x + 1 else H w x

def chosen (t : ℕ) (w : Ω) := p.pick (p.height t) w

def layer (t : ℕ) (w : Ω) (j : ℕ) :=
  (p.B w (p.height t w)).filter fun x => p.height t w x = j

def reach (t j : ℕ) (x : G) := p.visits (p.height t) j x

/-- Occurrences at level j in steps which advance level i. -/
def count (t i j : ℕ) (x : G) : ℝ :=
  ∑ w ∈ p.W, if p.chosen t w = i ∧ x ∈ p.layer t w j then (1:ℝ) else 0

def occ (n i j : ℕ) (x : G) := ∑ t ∈ range n, p.count t i j x

def S (t j : ℕ) : ℝ := ∑ x ∈ p.A, √(p.reach t j x)

theorem height_step (t : ℕ) (w : Ω) (x : G) :
    p.height (t+1) w x = if x ∈ p.layer t w (p.chosen t w)
      then p.height t w x + 1 else p.height t w x := by
  have h : x ∈ p.layer t w (p.chosen t w) ↔
      x ∈ p.B w (p.height t w) ∧ p.height t w x = p.pick (p.height t) w :=
    Finset.mem_filter
  rw [height]
  dsimp only
  split_ifs <;> grind

theorem height_mono {t n : ℕ} (ht : t ≤ n) (w : Ω) (x : G) :
    p.height t w x ≤ p.height n w x := by
  induction n, ht using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => rw [p.height_step]; split <;> omega

theorem height_le (t : ℕ) (w : Ω) (x : G) : p.height t w x ≤ t := by
  induction t with
  | zero => simp [height]
  | succ t ih => rw [p.height_step]; split <;> omega

theorem layer_subset {w : Ω} (hw : w ∈ p.W) (t j : ℕ) : p.layer t w j ⊆ p.A :=
  (filter_subset _ _).trans (p.valid w hw _)

theorem choice_spec {w : Ω} (hw : w ∈ p.W) (t : ℕ) :
    (p.layer t w (p.chosen t w)).Nonempty ∧
      ∀ j ∈ p.choices (p.height t) w, p.score (p.height t) w j ≤
        p.score (p.height t) w (p.chosen t w) := by
  have hn : (p.choices (p.height t) w).Nonempty := (p.exists_point w hw _).image _
  have h : p.chosen t w ∈ p.choices (p.height t) w ∧
      ∀ j ∈ p.choices (p.height t) w, p.score (p.height t) w j ≤
        p.score (p.height t) w (p.chosen t w) := by
    unfold chosen pick
    rw [dite_eq_left hn]
    exact (exists_max_image _ _ hn).choose_spec
  obtain ⟨x,hx,he⟩ := mem_image.mp h.1
  exact ⟨⟨x, mem_filter.mpr ⟨hx,he⟩⟩, h.2⟩

theorem reach_nonneg (t j : ℕ) (x : G) : 0 ≤ p.reach t j x := by
  unfold reach visits
  exact sum_nonneg fun _ _ => by split <;> simp

theorem reach_mono {t n : ℕ} (ht : t ≤ n) (j : ℕ) (x : G) :
    p.reach t j x ≤ p.reach n j x := by
  apply sum_le_sum
  intro w _
  have h := p.height_mono ht w x
  split_ifs <;> first | omega | norm_num

theorem reach_pos {w : Ω} (hw : w ∈ p.W) {t j : ℕ} {x : G}
    (hx : x ∈ p.layer t w j) : 0 < p.reach t j x := by
  have hj := (mem_filter.mp hx).2
  unfold reach visits
  exact sum_pos' (fun _ _ => by split <;> simp) ⟨w,hw,by simp [hj]⟩

theorem reach_zero (t : ℕ) (x : G) : p.reach t 0 x = (p.W.card : ℝ) := by
  simp [reach,visits]

theorem reach_prev (t i : ℕ) (x : G) :
    p.reach (t+1) (i+1) x ≤ p.reach t i x := by
  unfold reach visits
  apply sum_le_sum
  intro w _
  rw [p.height_step]
  split_ifs <;> first | omega | norm_num

/-- Exactly one occurrence advances a point from i to i+1. -/
theorem reach_succ (t i : ℕ) (x : G) :
    p.reach (t+1) (i+1) x = p.reach t (i+1) x + p.count t i i x := by
  unfold reach visits count
  rw [← sum_add_distrib]
  refine sum_congr rfl ?_
  intro w _
  rw [p.height_step]
  simp only [layer,mem_filter]
  split_ifs <;> first | omega | norm_num <;> grind

theorem count_nonneg (t i j : ℕ) (x : G) : 0 ≤ p.count t i j x :=
  sum_nonneg fun _ _ => by split <;> simp

theorem occ_nonneg (n i j : ℕ) (x : G) : 0 ≤ p.occ n i j x :=
  sum_nonneg fun _ _ => p.count_nonneg _ _ _ _

theorem occ_self (n i : ℕ) (x : G) : p.occ n i i x = p.reach n (i+1) x := by
  induction n with
  | zero => simp [occ,reach,visits,height]
  | succ n ih =>
    rw [p.reach_succ, ← ih]
    exact sum_range_succ _ _

end Process
end Sidon
end
