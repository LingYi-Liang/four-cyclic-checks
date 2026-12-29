import OrderFour.QPrefixes
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)
variable (t : Stem q b v) (s : Stem 3 a u) (i j : Fin q)

omit [NeZero q] [NeZero N] in
theorem opposite_residue (x : ZMod 4) (p n : Fin 4) (e : evenColour p) (o : ¬evenColour n) :
    (x-(p.val:ZMod 4)=1 ∨ x-(p.val:ZMod 4)=3) ∨
    (x-(n.val:ZMod 4)=1 ∨ x-(n.val:ZMod 4)=3) := by
  unfold evenColour at e o
  revert x p n
  decide

def Layout.both (t : Stem q b v) :=
  hasEven (g.groups (b-(t.r+1))) ∧ hasOdd (g.groups (b-(t.r+1)))

def gapAt (B : Finset (ZMod N)) (q r d h : ℕ) (y : Fin q) : ℤ :=
  totalAt B q r (d+1) h 0-totalAt B q r (d+1) h (child q d 0 y)

def Layout.second : Fin q := ⟨1,g.primes.right.one_lt⟩

def Layout.release3 (s : Stem 3 a u) (k : Fin 3) : ℤ :=
  gapAt B q (a-(s.r+1)+1) d (child 3 (a-(s.r+1)) 0 k) g.second

include g

theorem Layout.dual_column (gt : t.r<b) (active : g.both t)
    (m : s.r<a) {l : Fin 3} (nz : l≠0)
    (left : atNode 3 (a-(s.r+1)+1) (child 3 (a-(s.r+1)) 0 l) x)
    (right : atNode q d 0 x) :
    ∃ z ∈ B, x≠z ∧ (colour eq (x-z)=1 ∨ colour eq (x-z)=3) ∧
      period (x-z)=3^(s.r+1)*q^(t.r+1) := by
  obtain ⟨⟨z,w,p,ev,e⟩,⟨j,h,n,od,o⟩⟩ := active
  have find (k : Fin 4) (j : Fin q) (i : Fin 3)
      (new : newColumn (g.groups (b-(t.r+1))) j i k)
      (diff : colour eq x-(k.val:ZMod 4)=1 ∨ colour eq x-(k.val:ZMod 4)=3) :
      ∃ z ∈ B, x≠z ∧ (colour eq (x-z)=1 ∨ colour eq (x-z)=3) ∧
        period (x-z)=3^(s.r+1)*q^(t.r+1) := by
    obtain ⟨y,hy,c3,cq,key⟩ := g.found new
    have hl := t.lo
    have hr := s.lo
    have sa := g.split3
    have sb := g.splitQ
    have cl := ((at_child _).mp c3).1.before (show a-(s.r+1)+1 ≤ c by omega)
    have cr := right.before (show b-(t.r+1)+1 ≤ d by omega)
    rw [← child_zero (p:=3) (a-(s.r+1))] at cl
    rw [← child_zero (p:=q) (b-(t.r+1))] at cr
    have d1 := child_differ left cl nz
    have d2 := child_differ cr cq new.1.symm
    have law := diff_order g.primes.left g.primes.right g.primes.pq g.size
      (by omega) (by omega) d1 d2
    rw [show a-(a-(s.r+1))=s.r+1 by omega,show b-(b-(t.r+1))=t.r+1 by omega] at law
    exact ⟨y,hy,d1.ne,by rw [map_sub,key];exact diff,law⟩
  exact (opposite_residue (colour eq x) p n e o).elim (find _ _ _ ev) (find _ _ _ od)

theorem Layout.higher (gt : t.r<b) (active : g.both t)
    (m : s.r<a) {l : Fin 3} (nz : l≠0) (hit : g.release3 s l≠0) :
    ∃ x ∈ B, ∃ z ∈ B, x≠z ∧ (colour eq (x-z)=1 ∨ colour eq (x-z)=3) ∧
      period (x-z)=3^(s.r+1)*q^(t.r+1) := by
  unfold Layout.release3 gapAt at hit
  have get : ∃ h, h ≡ 0 [MOD q^d] ∧
      totalAt B q (a-(s.r+1)+1) (d+1) (child 3 (a-(s.r+1)) 0 l) h≠0 := by
    by_cases yes : totalAt B q (a-(s.r+1)+1) (d+1) (child 3 (a-(s.r+1)) 0 l) 0=0
    · exact ⟨_,child_before _ _ _ g.second,by omega⟩
    exact ⟨0,Nat.ModEq.refl _,yes⟩
  obtain ⟨h,low,taken⟩ := get
  obtain ⟨x,hx,d3,e⟩ := total_member taken
  exact ⟨x,hx,g.dual_column t s gt active m nz d3 (e.weaken (Nat.le_succ _) low)⟩

end OrderFour.Ternary
