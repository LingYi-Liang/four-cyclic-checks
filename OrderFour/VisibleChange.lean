import OrderFour.Repeated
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






variable {t}

variable [Fintype ι] {u : Fin p} {s : Fin q} (c : Corners t i u s)



open Changes

variable (g : ManyColours t i)

def Visible (_t : Interior M A B D e P Q f π ρ j k) (y w : ZMod N) :=
  ∃ x ∈ D, ∃ z ∈ D, digitsOf π x j.rev.val≠digitsOf π z j.rev.val ∧
    digitsOf ρ x k.rev.val≠digitsOf ρ z k.rev.val ∧
    contrast M e x z y≠contrast M e x z w

def ThreeDistinct (t : Interior M A B D e P Q f π ρ j k) (r : Fin p → ι) :=
  p=3 ∧ Function.Injective (fun a => colour t.eq (f (r a)))

def ColumnRun (t : Interior M A B D e P Q f π ρ j k) (i : ι)
    (s : Fin q) (r : Fin p → ι) :=
  ∀ u, sameGroup t.dep j k D (r u) ∧ P (r u)=D ∧ t.key (r u)=location t i u s

def RowRun (t : Interior M A B D e P Q f π ρ j k) (i : ι)
    (u : Fin p) (r : Fin q → ι) :=
  ∀ s, sameGroup t.dep j k D (r s) ∧ P (r s)=D ∧ t.key (r s)=location t i u s

include g
omit [Fintype ι] in
theorem ManyColours.horizontal (pr : Primes p q) {r : Fin p → ι} (h : ColumnRun t i s r) :
    ThreeDistinct t r ∨ (Balanced D (fun x => digitsOf π x j.rev.val) ∧
    ∀ u v, colour t.eq (f (r u))≠colour t.eq (f (r v)) → Visible t (f (r u)) (f (r v))) := by
  refine repeated (e:=e) t.eq t.odd g.many pr.odd (Nat.coprime_two_left.mp pr.cp)
    _ (fun x => digitsOf ρ x k.rev.val) g.hx g.hz g.right (fun u => f (r u)) ?_
  intro u v ne
  exact relative_counts t (by rw [(h u).2.1];exact g.hx) (by rw [(h v).2.1];exact g.hx)
    (h v).2.1 (t.near_p (Subset.refl D) (y:=f (r u)) (w:=f (r v))
      (h u).2.2 (h v).2.2 ne)

omit [Fintype ι] in
theorem ManyColours.vertical (pr : Primes p q) {r : Fin q → ι} (h : RowRun t i u r) :
    Balanced D (fun x => digitsOf ρ x k.rev.val) ∧
    ∀ s w, colour t.eq (f (r s))≠colour t.eq (f (r w)) → Visible t (f (r s)) (f (r w)) := by
  have all (s w) (ne : s≠w) :=
    relative_counts_q t (by rw [(h s).2.1];exact g.hx) (by rw [(h w).2.1];exact g.hx)
      (h w).2.1 (t.near_q (Subset.refl D) (y:=f (r s)) (w:=f (r w))
        (h s).2.2 (h w).2.2 ne)
  have test := repeated t.eq t.odd g.many (pr.odd.trans pr.lt)
    (Nat.coprime_two_left.mp pr.cq)
    (fun x => digitsOf ρ x k.rev.val) (fun x => digitsOf π x j.rev.val)
    g.hx g.hz g.left (fun s => f (r s)) all
  have q4 := (Primes_bounds pr).2.1
  rcases test with f|⟨bal,res⟩
  · have := f.1;omega
  refine ⟨bal,fun s w d => ?_⟩
  obtain ⟨x,hx,y,hy,l,k,h⟩ := res _ _ d
  exact ⟨x,hx,y,hy,k,l,h⟩

omit [Fintype ι] in
theorem ManyColours.constant_p {r : Fin p → ι} (run : ColumnRun t i 0 r)
    (same : ∀ u v, colour t.eq (f (r u))=colour t.eq (f (r v))) :
    Move M A B D e P Q i π ρ j k := by
  have base := run 0
  have eq : r 0=i := g.reduced _ base.1 base.2.1 _ g.group g.full (by simpa [location] using base.2.2)
  apply g.line
  left
  exact fun u => ⟨_,(run u).1,(run u).2.1,(run u).2.2,by rw [same u 0,eq]⟩

omit [Fintype ι] in
theorem ManyColours.constant_q {r : Fin q → ι} (run : RowRun t i 0 r)
    (same : ∀ u v, colour t.eq (f (r u))=colour t.eq (f (r v))) :
    Move M A B D e P Q i π ρ j k := by
  have base := run 0
  have eq : r 0=i := g.reduced _ base.1 base.2.1 _ g.group g.full (by simpa [location] using base.2.2)
  apply g.line
  right
  exact fun u => ⟨_,(run u).1,(run u).2.1,(run u).2.2,by rw [same u 0,eq]⟩

end OrderFour.Advance
