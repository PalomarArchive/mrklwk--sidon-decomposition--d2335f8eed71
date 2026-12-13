module
public import Sidon.History
import Mathlib.Data.Fintype.EquivFin

/-! Packing all requests to each address at the beginning of its list.
The rearrangement depends on the tapes. Injectivity follows by comparing
the addresses actually requested by *both* runs up to the first disagreement.
This proves that the rearrangement preserves the uniform counting measure. -/

@[expose] public section
noncomputable section
open Finset
namespace Sidon
namespace Requests

variable {M : ℕ}

def before (s : Finset (Fin M)) (b : Fin M) := (s.filter (· < b)).card

theorem before_lt {s : Finset (Fin M)} {b : Fin M} (h : b ∈ s) :
    before s b < s.card := by
  apply card_lt_card
  exact ⟨filter_subset _ _, fun hs => (lt_irrefl b) (mem_filter.mp (hs h)).2⟩

theorem before_mono {s : Finset (Fin M)} {b c : Fin M} (hb : b ∈ s) (h : b < c) :
    before s b < before s c := by
  refine card_lt_card ⟨?_, ?_⟩
  · intro x hx
    obtain ⟨hx,hx'⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hx, hx'.trans h⟩
  · exact fun hs => (lt_irrefl b) (mem_filter.mp (hs (mem_filter.mpr ⟨hb,h⟩))).2

theorem before_inj {s : Finset (Fin M)} {b c : Fin M} (hb : b ∈ s) (hc : c ∈ s)
    (e : before s b = before s c) : b = c := by
  rcases lt_trichotomy b c with h | h | h
  · exact ((before_mono hb h).ne e).elim
  · exact h
  · exact ((before_mono hc h).ne e.symm).elim

/-- Stable ordering of a subset before its complement. -/
def place (s : Finset (Fin M)) (b : Fin M) : Fin M :=
  if h : b ∈ s then
    ⟨before s b, (before_lt h).trans_le (by simpa using card_le_univ s)⟩
  else
    ⟨s.card + before (univ \ s) b, by
      have ht := before_lt (show b ∈ univ \ s by simp [h])
      have hc := card_sdiff_add_card_eq_card (subset_univ s)
      simp only [card_univ,Fintype.card_fin] at hc
      omega⟩

theorem on_set {s : Finset (Fin M)} {b : Fin M} (h : b ∈ s) :
    (place s b).val = before s b := by simp [place,h]

theorem outside {s : Finset (Fin M)} {b : Fin M} (h : b ∉ s) :
    (place s b).val = s.card + before (univ \ s) b := by simp [place,h]

theorem place_injective (s : Finset (Fin M)) : Function.Injective (place s) := by
  intro b c h
  have e := congrArg Fin.val h
  by_cases hb : b ∈ s <;> by_cases hc : c ∈ s
  · rw [on_set hb,on_set hc] at e
    exact before_inj hb hc e
  · rw [on_set hb,outside hc] at e
    have := before_lt hb
    omega
  · rw [outside hb,on_set hc] at e
    have := before_lt hc
    omega
  · rw [outside hb,outside hc] at e
    exact before_inj (by simp [hb] : b ∈ univ \ s) (by simp [hc]) (Nat.add_left_cancel e)

def reorder (s : Finset (Fin M)) : Equiv.Perm (Fin M) :=
  Equiv.ofBijective (place s) (Finite.injective_iff_bijective.mp (place_injective s))

theorem reorder_active {s : Finset (Fin M)} {b : Fin M} (h : b ∈ s) :
    (reorder s b).val = before s b := on_set h

theorem reorder_agree {s t : Finset (Fin M)} {b : Fin M}
    (hs : b ∈ s) (ht : b ∈ t) (e : ∀ c < b, c ∈ s ↔ c ∈ t) :
    reorder s b = reorder t b := by
  apply Fin.ext
  rw [reorder_active hs,reorder_active ht]
  unfold before
  congr 1
  ext c
  by_cases hc : c < b
  · simp [hc,e c hc]
  · simp [hc]

variable {X V : Type*} (readAt : (X → V) → X → Prop)

open scoped Classical in
def active (u : Fin M → X → V) (x : X) : Finset (Fin M) :=
  univ.filter fun b => readAt (u b) x

@[simp] theorem mem_active (u : Fin M → X → V) (x : X) (b : Fin M) :
    b ∈ active readAt u x ↔ readAt (u b) x := by
  classical
  simp [active]

def pack (u : Fin M → X → V) (b : Fin M) (x : X) : V :=
  u ((reorder (active readAt u x)).symm b) x

theorem pack_get (u : Fin M → X → V) (b : Fin M) (x : X) :
    pack readAt u (reorder (active readAt u x) b) x = u b x := by simp [pack]

/-- The read decisions must be determined by the jointly read entries. -/
def Consistent : Prop := ∀ u v : X → V,
  (∀ x, readAt u x → readAt v x → u x = v x) → readAt u = readAt v

theorem pack_injective (h : Consistent readAt) :
    Function.Injective (pack (M := M) readAt) := by
  intro u v e
  have he (b : Fin M) : readAt (u b) = readAt (v b) := by
    induction b using WellFoundedLT.induction with
    | ind b ih =>
      apply h
      intro x hx hx'
      have hs := (mem_active readAt u x b).mpr hx
      have ht := (mem_active readAt v x b).mpr hx'
      have eq := reorder_agree hs ht (fun c hc => by simp only [mem_active, ih c hc])
      rw [← pack_get readAt u b x, ← pack_get readAt v b x, e, eq]
  funext b x
  have hs : active readAt u x = active readAt v x := by
    ext c
    simp only [mem_active, he c]
  rw [← pack_get readAt u b x, ← pack_get readAt v b x, e,hs]

def perm [Finite X] [Finite V] (h : Consistent readAt) :
    Equiv.Perm (Fin M → X → V) :=
  Equiv.ofBijective _ (Finite.injective_iff_bijective.mp (pack_injective readAt h))

end Requests

namespace Fails
variable {G V : Type*} [AddCommGroup G] [DecidableEq G] [Inhabited V] [Fintype V]
  {A : Finset G} (h : Fails A V)
include h

/-- The independent-repetition construction for the actual adaptive procedure. -/
def packed (M : ℕ) : Equiv.Perm (Fin M → Tape A V) :=
  Requests.perm h.readAt (fun _ _ eq => h.same_reads eq)

theorem packed_at {M : ℕ} (u : Fin M → Tape A V) (b : Fin M) (a : Address A) :
    h.packed M u (Requests.reorder (Requests.active h.readAt u a) b) a = u b a :=
  Requests.pack_get _ _ _ _

end Fails
end Sidon
end
