module
public import Sidon.Selection
public import Sidon.Partial

/-! A failed partition gives a deterministic choice of a signed relation at
each assignment. The next level at each point is chosen using the law of
the preceding steps. Agreement on the entries actually reached suffices to
reproduce all those choices. -/

@[expose] public section
noncomputable section
open Finset
namespace Sidon

namespace Process
variable {G Ω : Type*} [DecidableEq G] (p : Process G Ω)

theorem chosen_eq {w w' : Ω} {t : ℕ}
    (h : p.height t w = p.height t w')
    (e : p.B w (p.height t w) = p.B w' (p.height t w')) :
    p.chosen t w = p.chosen t w' := by
  have eqS : p.score (p.height t) w = p.score (p.height t) w' := by
    funext j
    unfold score
    rw [e,h]
  have eqC : p.choices (p.height t) w = p.choices (p.height t) w' := by
    unfold choices
    rw [e,h]
  unfold chosen pick
  simp only [eqS,eqC]

theorem height_eq {w w' : Ω} (n : ℕ)
    (he : ∀ t < n, p.B w (p.height t w) = p.B w' (p.height t w)) :
    p.height n w = p.height n w' := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hn := ih (fun t ht => he t (by omega))
    have hb := he n (by omega)
    have hb' : p.B w (p.height n w) = p.B w' (p.height n w') := hb.trans (congrArg _ hn)
    have hc := p.chosen_eq hn hb'
    funext x
    rw [height_step,height_step,hc]
    unfold layer
    rw [hb',hn]

end Process

variable {G V : Type*} [AddCommGroup G] [DecidableEq G]

/-- An obstruction to a partition indexed by V. -/
def Fails (A : Finset G) (V : Type*) : Prop :=
  ¬ ∃ f : G → V, ∀ v, AddDissociated {x | x ∈ A ∧ f x = v}

structure Witness (A : Finset G) (f : G → V) where
  pos : Finset G
  neg : Finset G
  sub : pos ∪ neg ⊆ A
  disj : Disjoint pos neg
  nonempty : (pos ∪ neg).Nonempty
  value : V
  common : ∀ x ∈ pos ∪ neg, f x = value
  relation : ∑ x ∈ pos, x = ∑ x ∈ neg, x

namespace Fails
variable {A : Finset G} (h : Fails A V)

theorem witness_exists (f : G → V) (hf : Fails A V) : Nonempty (Witness A f) := by
  have bad : ¬ ∀ v, AddDissociated {x | x ∈ A ∧ f x = v} :=
    fun hh => hf ⟨f,hh⟩
  obtain ⟨v,hv⟩ := not_forall.mp bad
  obtain ⟨P,N,hP,hN,hd,hne,he⟩ := not_addDissociated_iff_exists_disjoint.mp hv
  have hc (x : G) (hx : x ∈ P ∪ N) : x ∈ A ∧ f x = v :=
    (mem_union.mp hx).elim (fun a => hP a) (fun a => hN a)
  have hn : (P ∪ N).Nonempty := by
    by_contra hz
    have h0 := Finset.not_nonempty_iff_eq_empty.mp hz
    simp only [union_eq_empty] at h0
    exact hne (h0.1.trans h0.2.symm)
  exact ⟨⟨P,N,fun {_} hx => (hc _ hx).1,hd,hn,v,fun x hx => (hc x hx).2,he⟩⟩

include h in
def witness (f : G → V) : Witness A f := Classical.choice (witness_exists f h)

end Fails

/-- Addresses are point-level pairs. A tape gives an independent value for
each pair, including the last possible level. -/
abbrev Address (A : Finset G) := ↥A × Fin (A.card+1)
abbrev Tape (A : Finset G) (V : Type*) := Address A → V

variable {A : Finset G} [Inhabited V] [Fintype V]

def view (w : Tape A V) (r : G → ℕ) (x : G) : V :=
  if hx : x ∈ A then
    if hj : r x < A.card + 1 then w (⟨x,hx⟩,⟨r x,hj⟩) else default
  else default

namespace Fails
variable (h : Fails A V)
include h

def process : Process G (Tape A V) where
  A := A
  W := univ
  B w r := (h.witness (view w r)).pos ∪ (h.witness (view w r)).neg
  valid w _ r := (h.witness (view w r)).sub
  exists_point w _ r := (h.witness (view w r)).nonempty

/-- The entry at address a is requested during the procedure. -/
def readAt (w : Tape A V) (a : Address A) : Prop :=
  a.2.val ≤ h.process.height A.card w a.1.val

theorem same_history {w w' : Tape A V}
    (eq : ∀ a, h.readAt w a → h.readAt w' a → w a = w' a) {n : ℕ} (hn : n ≤ A.card) :
    h.process.height n w = h.process.height n w' := by
  induction n with
  | zero => rfl
  | succ t ih =>
    have ht : t ≤ A.card := by omega
    have hpre := ih ht
    suffices e : h.process.B w (h.process.height t w) =
        h.process.B w' (h.process.height t w) by
      have hb' := e.trans (congrArg (h.process.B w') hpre)
      have hc := h.process.chosen_eq hpre hb'
      funext x
      rw [Process.height_step,Process.height_step,hc]
      unfold Process.layer
      rw [hb',hpre]
    have ev : view w (h.process.height t w) = view w' (h.process.height t w) := by
      funext x
      unfold view
      split
      · rename_i hx
        split
        · rename_i hj
          apply eq (⟨x,hx⟩,⟨_,hj⟩) (h.process.height_mono ht w x)
          change h.process.height t w x ≤ h.process.height A.card w' x
          rw [hpre]
          exact h.process.height_mono ht w' x
        · rfl
      · rfl
    change (h.witness (view w _)).pos ∪ (h.witness (view w _)).neg =
      (h.witness (view w' _)).pos ∪ (h.witness (view w' _)).neg
    rw [ev]

theorem same_reads {w w' : Tape A V}
    (eq : ∀ a, h.readAt w a → h.readAt w' a → w a = w' a) :
    h.readAt w = h.readAt w' := by
  funext a
  unfold readAt
  rw [h.same_history eq le_rfl]

end Fails
end Sidon
end
