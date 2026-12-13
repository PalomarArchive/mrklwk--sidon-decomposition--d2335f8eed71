module
public import Sidon.Coefficients
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination

/-!
Place the repetitions that use each entry first. At the selected level keep the first
coefficient separately and sum the remaining contributions in each coordinate.
-/

@[expose] public section
noncomputable section
open Finset Real
open scoped BigOperators
namespace Sidon

abbrev Trials {G : Type*} (A : Finset G) (d M : ℕ) := Fin M → Tape A (VectorLabel d)

namespace Fails
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {A : Finset G} {d M : ℕ}
  (h : Fails A (VectorLabel d))
include h

open Requests

def requests (u : Trials A d M) (a : Address A) := (active h.readAt u a).card

def occurrences (i : ℕ) (u : Trials A d M) (a : Address A) :=
  ∑ b, (h.times i a.2.val a.1.val (u b)).card

def ordered (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) : ℤ :=
  h.coeff i a.2.val (u ((reorder (active h.readAt u a)).symm b)) a.1.val

theorem ordered_abs (i : ℕ) (u : Trials A d M) (a : Address A) :
    ∑ b, |h.ordered i u a b| ≤ (h.occurrences i u a : ℤ) := by
  unfold ordered occurrences
  rw [Nat.cast_sum]
  rw [Equiv.sum_comp (reorder (active h.readAt u a)).symm
    (fun b => |h.coeff i a.2.val (u b) a.1.val|)]
  exact sum_le_sum fun b _ => h.coeff_abs _ _ _ _

theorem ordered_zero (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M)
    (hb : h.requests u a ≤ b.val) : h.ordered i u a b = 0 := by
  let s := active h.readAt u a
  let c := (reorder s).symm b
  have hn : c ∉ s := by
    intro hc
    have he := reorder_active hc
    rw [show reorder s c = b from Equiv.apply_symm_apply _ _] at he
    exact (before_lt hc).not_ge (he ▸ hb)
  have he : h.times i a.2.val a.1.val (u c) = ∅ := by
    by_contra he
    exact hn ((mem_active _ _ _ _).mpr (h.times_reach (nonempty_iff_ne_empty.mpr he)))
  change h.coeff _ _ (u c) _ = 0
  simp [coeff,he]

variable [NeZero M]

def sign (i : ℕ) (u : Trials A d M) (a : Address A) : ℤ :=
  if a.2.val = i then h.ordered i u a 0 else 0

def rest (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) : ℤ :=
  if a.2.val = i ∧ b = 0 then 0 else h.ordered i u a b

def vec (i : ℕ) (u : Trials A d M) (a : Address A) (z : Fin d) : ℤ :=
  ∑ b, h.rest i u a b * bit (h.packed M u b a) z

def payload (i : ℕ) (u : Trials A d M) (a : Address A) : ℤ × (Fin d → ℤ) :=
  (h.sign i u a, h.vec i u a)

lemma sign_abs (i : ℕ) (u : Trials A d M) (a : Address A) : |h.sign i u a| ≤ 1 := by
  unfold sign
  split
  · rename_i he
    subst i
    exact h.self_le _ _ _
  · norm_num

lemma rest_le (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) :
    |h.rest i u a b| ≤ |h.ordered i u a b| := by
  unfold rest
  split <;> simp

omit [NeZero M] in
lemma ordered_le (i : ℕ) (u : Trials A d M) (a : Address A) (b : Fin M) :
    |h.ordered i u a b| ≤ (h.occurrences i u a : ℤ) :=
  (single_le_sum (f := fun c => |h.ordered i u a c|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans
    (h.ordered_abs i u a)

theorem vec_abs (i : ℕ) (u : Trials A d M) (a : Address A) (z : Fin d) :
    |h.vec i u a z| ≤ (h.occurrences i u a : ℤ) := by
  unfold vec
  refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (h.ordered_abs i u a))
  apply sum_le_sum
  intro b _
  apply le_trans _ (h.rest_le i u a b)
  unfold bit
  split <;> simp

theorem payload_zero {i : ℕ} {u : Trials A d M} {a : Address A}
    (he : h.occurrences i u a = 0) : h.payload i u a = 0 := by
  apply Prod.ext
  · change h.sign i u a = 0
    have hz := h.ordered_le i u a 0
    simp [he] at hz
    simp [sign,hz]
  · funext z
    have hz := h.vec_abs i u a z
    simpa [he,payload] using hz

lemma first_iff (u : Trials A d M) (a : Address A) (b : Fin M)
    (hb : h.readAt (u b) a) :
    reorder (active h.readAt u a) b = 0 ↔ ∀ c < b, ¬h.readAt (u c) a := by
  rw [Fin.ext_iff,reorder_active ((mem_active _ _ _ _).mpr hb),Fin.val_zero,
    before,card_eq_zero,filter_eq_empty_iff]
  simp only [mem_active]
  exact ⟨fun e c hc hr => e hr hc,fun e _ hr hc => e _ hc hr⟩

theorem sign_ne (u : Trials A d M) (x : ↥A) (q : Fin (A.card+1)) :
    h.sign q.val u (x,q) ≠ 0 ↔ first (h.reached q.val x.val) (h.reached (q.val+1) x.val) u := by
  let e := reorder (active h.readAt u (x,q))
  have act (b : Fin M) (hb : h.reached (q.val+1) x.val (u b)) :
      h.readAt (u b) (x,q) := (Nat.le_succ q.val).trans hb
  simp only [sign,ite_true,ordered,h.self_advances]
  constructor
  · intro hr
    exact ⟨e.symm 0,hr,(h.first_iff u (x,q) _ (act _ hr)).mp (e.apply_symm_apply 0)⟩
  · rintro ⟨b,hb,hc⟩
    have he : e b = 0 := (h.first_iff u (x,q) _ (act _ hb)).mpr hc
    change h.reached _ _ (u (e.symm 0))
    rwa [← he,e.symm_apply_apply]

theorem decompose (i : ℕ) (u : Trials A d M) (a : Address A) (z : Fin d) :
    (∑ b, h.coeff i a.2.val (u b) a.1.val * bit (u b a) z) =
      h.sign i u a * bit (h.packed M u 0 a) z + h.vec i u a z := by
  calc
    _ = ∑ b, h.ordered i u a b * bit (h.packed M u b a) z := by
      apply Fintype.sum_equiv (reorder (active h.readAt u a))
      intro b
      rw [h.packed_at,ordered,Equiv.symm_apply_apply]
    _ = _ := by
      have eq (b : Fin M) : h.ordered i u a b =
          (if b = 0 then h.sign i u a else 0) + h.rest i u a b := by
        by_cases hb : b = 0
        · subst b
          by_cases hi : a.2.val = i <;> simp [sign,rest,hi]
        · simp [rest,hb]
      simp_rw [eq,add_mul,ite_mul,zero_mul]
      rw [sum_add_distrib]
      simp [vec]

end Fails
end Sidon
end
