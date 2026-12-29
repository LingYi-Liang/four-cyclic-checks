import OrderFour.Lookback
import OrderFour.Targets
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*} [Fintype X]
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}
variable {a : Trace p} {b : Trace q}

omit [NeZero p] [Fintype X] in
theorem pass_trace {t : Word p → Fin p} {x} (a : P.pass 0 x t) (i : ℕ) :
    Pass t (trace P x i) := by
  induction i with
  | zero => intro _ _ h; simp [trace] at h
  | succ i ih =>
    intro j w h
    rcases List.suffix_cons_iff.mp h with eq|le
    · obtain ⟨he,rfl⟩ := List.cons.inj eq
      obtain ⟨rfl,hh⟩ := Prod.mk.inj he
      rw [trace_digits]
      exact a _ (mem_filter.mpr ⟨of_decide_eq_true hh.symm,Nat.zero_le _⟩)
    · exact ih le

/-- Initial paths for a single sign matrix, down to its first
binary split in a fixed column. The sign labels of the two halves
are allowed to differ between matrices. -/
structure Initial (P : Plan X p) (Q : Plan X q) (u v : ℕ) (pol g : X → Bool) where
  nl : X → ℕ
  nr : X → ℕ
  valid : ∀ i, Valid P Q (side univ g i) 0 0 u v
  path : ∀ x, Walk P Q (trace P x (nl x)) (trace Q x (nr x))
  mono : ∀ x y, y ∈ current P Q (trace P x (nl x)) (trace Q x (nr x)) → pol y=pol x

variable {P' : Plan X p} {Q' : Plan X q} {pol g g' : X → Bool}

theorem meet_signs (hp : 3≤p) (hq : 4<q) (cp : Nat.Coprime p q)
    (h : Initial P Q u v pol g) (h' : Initial P' Q' u v pol g')
    (sameL : P.seq=P'.seq) (sameR : Q.seq=Q'.seq)
    {x y} {r s} (px : P.pass 0 x r) (qx : Q.pass 0 x s)
    (py : P'.pass 0 y r) (qy : Q'.pass 0 y s) : pol x=pol y := by
  have one := ((h.path x).reachable hp (by omega) cp h.valid).2
  have two := ((h'.path y).reachable hp (by omega) cp h'.valid).2
  rw [← sameL,← sameR] at two
  have data := readings P.seq Q.seq u v 2 (by omega) hq (by decide) le_rfl cp
  obtain ⟨a,b,lx,ly,rx,ry,pos⟩ := data.meet one two (pass_trace px _) (pass_trace py _)
    (pass_trace qx _) (pass_trace qy _)
  obtain ⟨z,hz⟩ := card_pos.mp pos
  obtain ⟨l,r⟩ := memBucket.mp hz
  have ez := h.mono x z (memBucket.mpr ⟨l.shorten lx,r.shorten rx⟩)
  have ew := h'.mono y z (by
    unfold current
    rw [← sameL,← sameR]
    exact memBucket.mpr ⟨l.shorten ly,r.shorten ry⟩)
  exact ez.symm.trans ew

end OrderFour.Selections
