import OrderFour.ChooseHalf
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Contrast Tables
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {ρ : ZMod N →+* ZMod (q^b)}
variable {j : Fin a} {k : Fin b}

variable {ι : Type} {P Q : ι → Finset (ZMod N)} {f : ι → ZMod N} {i m : ι}


variable (t : Interior M A B D e P Q f π ρ j k)






open Changes
variable {t} {r s : ZMod N → Bool}

/-- Either the entire wave is already available or a single binary
restoration on two specified members produces it and its mate. -/
def Available (M : ℕ) (A B D : Finset (ZMod N)) (e : Bool)
    (P Q : ι → Finset (ZMod N)) (good : ι → Prop) (U : Finset (ZMod N)) :=
  (∃ m, good m ∧ P m=D ∧ Q m=U) ∨
    ∃ m n, good m ∧ good n ∧ Q n=Q m ∧ ∃ r s, Switch M A B e D (Q m) r s ∧
      half D r false=P m ∧ half D r true=P n ∧ ∃ l, U=half (Q m) s l

def Offered (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z : ZMod N)
    (L : ZMod (index p q j k)) (U : Finset (ZMod N)) :=
  Available M A B D e P Q (sameGroup t.dep j k D) U ∧ Saturated A B (twisted (shearPhase e)) D U ∧
    U ⊆ matchedSet t i x z ∧ ∀ y ∈ U, (y.val:ZMod (index p q j k))=L

variable [Fintype ι] (v : Witness t i x z) (red : t.Reduced) (full : P i=D)
    (g : Restoration t i x z)
include v red full

theorem Witness.direct {u : Fin p} {s : Fin q}
    (agree : panel t i x z u s=panel t i x z 0 0) :
    ∃ U, Offered t i x z (location t i u s) U ∧ (u=0 → s=0 → U=Q i) := by
  have base : panel t i x z 0 0=t.coeff x z (t.key i) := by
    simp [panel,orbit]
  obtain ⟨m,gm,eq,pm⟩ := v.locate red (full_support full)
    ((agree.trans base).trans_ne (v.positive red))
  have sat := t.partition.sat m
  rw [pm,full] at sat
  have sub := (v.copy red m gm (by rw [pm]) (by rw [eq];exact agree.trans base)).2
  refine ⟨Q m,⟨Or.inl ⟨m,gm,pm.trans full,rfl⟩,sat,sub,fun _ hy =>
    (t.address gm hy).trans eq⟩,?_⟩
  rintro rfl rfl
  have key : t.key m=t.key i := by simpa [location] using eq
  rw [red m gm (pm.trans full) i v.group full key]

include g

theorem Witness.offer (u : Fin p) (s : Fin q)
    (good : (g.plus u s=1 ∧ g.plus 0 0=1) ∨ (g.minus u s=1 ∧ g.minus 0 0=1)) :
    ∃ U, Offered t i x z (location t i u s) U ∧ (u=0 → s=0 → U=Q i) := by
  have ne : panel t i x z 0 0≠0 := by
    simpa [panel,orbit] using v.positive red
  obtain ⟨a,b,h⟩ := g.data 0 0
  have o : g.plus 0 0≠g.minus 0 0 := by intro e;rw [h,e,sub_self,mul_zero] at ne;exact ne rfl
  obtain ⟨c,d,k⟩ := g.data u s
  by_cases mix : g.plus u s=1 ∧ g.minus u s=1
  case neg =>
    apply v.direct red full
    rw [k,h,show g.plus u s=g.plus 0 0 by omega,show g.minus u s=g.minus 0 0 by omega]
  obtain ⟨m,n,gm,eq,_,gn,_,qt,r,t0,gate,l,f⟩ := g.restore u s mix.1 mix.2
  obtain ⟨b0,sub⟩ := v.pick gate full
  refine ⟨half (Q m) t0 b0,⟨Or.inr ⟨m,n,gm,gn,qt,r,t0,gate,l,f,b0,rfl⟩,
    gate.cols b0,sub,fun _ hy => (t.address gm (mem_filter.mp hy).1).trans eq⟩,?_⟩
  rintro rfl rfl
  exact (o (mix.1.trans mix.2.symm)).elim

theorem Witness.offered_line :
    (∀ u, ∃ U, Offered t i x z (location t i u 0) U ∧ (u=0 → U=Q i)) ∨
    (∀ s, ∃ U, Offered t i x z (location t i 0 s) U ∧ (s=0 → U=Q i)) := by
  have nz : panel t i x z 0 0≠0 := by simpa [panel,orbit] using v.positive red
  obtain ⟨a,b,h⟩ := g.data 0 0
  have origin : g.plus 0 0=1 ∨ g.minus 0 0=1 := by
    by_contra! no
    rw [h,a.resolve_right no.1,b.resolve_right no.2,sub_self,mul_zero] at nz
    exact nz rfl
  have chooseRay (f : Fin p → Fin q → ℤ) (h : Parallel f) (a : f 0 0=1) :
      (∀ u, f u 0=1) ∨ (∀ s, f 0 s=1) :=
    h.imp (fun l u => (l u 0 0).trans a) (fun r s => (r 0 s 0).trans a)
  rcases origin with p|m
  · rcases chooseRay _ g.pLines p with l|r
    · left;intro u
      obtain ⟨U,o,s⟩ := v.offer red full g u 0 (Or.inl ⟨l u,p⟩)
      exact ⟨U,o,fun e => s e rfl⟩
    · right;intro a
      obtain ⟨U,o,s⟩ := v.offer red full g 0 a (Or.inl ⟨r a,p⟩)
      exact ⟨U,o,s rfl⟩
  · rcases chooseRay _ g.mLines m with l|r
    · left;intro u
      obtain ⟨U,o,s⟩ := v.offer red full g u 0 (Or.inr ⟨l u,m⟩)
      exact ⟨U,o,fun e => s e rfl⟩
    · right;intro a
      obtain ⟨U,o,s⟩ := v.offer red full g 0 a (Or.inr ⟨r a,m⟩)
      exact ⟨U,o,s rfl⟩

end OrderFour.Advance
