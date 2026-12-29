import OrderFour.DenseOrigin
set_option autoImplicit false
noncomputable section
namespace OrderFour.Ternary
open Rect Advance Finset Contrast
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {A B D V : Finset (ZMod N)}
variable {eq : N=4*M} {x y z w : ZMod N} {r s h k : ℕ}

variable [NeZero q] {u v c d : ℕ}
variable (g : Layout q a b u v c d eq A B D)
variable {i j : Fin 3} {l : Fin 4} {t : Fin q}
include g

theorem Layout.first_slices (i : Fin 3) (l : Fin 4) (non : i≠0 ∨ l≠0) :
    byColour eq D q (u+1) (v+1) (child 3 u 0 i) 0 l=
      byColour eq D q (u+1) v (child 3 u 0 i) 0 l ∧
    byColour eq D q (u+1) (v+1) (child 3 u 0 i) (child q v 0 g.second) l=0 := by
  have along (x) (hx : x ∈ D) (m : atNode 3 (u+1) (child 3 u 0 i) x)
      (e : (colour eq x).val=l.val) : atNode q (v+1) 0 x := by
    rcases non with k|k
    · apply (g.cross _ hx).resolve_left
      intro bad
      rw [← child_zero (p:=3) u] at bad
      exact (child_differ m bad k).ne rfl
    exact (g.narrow _ hx (fun v => k (Fin.ext (by rw [← e,v];rfl)))).2
  constructor
  · unfold byColour
    congr 2
    ext x
    rw [mem_filter,mem_filter]
    apply and_congr_right
    intro hx
    exact ⟨fun m => ⟨⟨m.1.1,(g.row hx).2⟩,m.2⟩,fun m =>
      ⟨⟨m.1.1,along _ hx m.1.1 m.2⟩,m.2⟩⟩
  by_contra bad
  obtain ⟨x,hx,⟨r,s⟩,col⟩ := in_box bad
  have n := along x hx r (by rw [col,ZMod.val_natCast_of_lt l.isLt])
  rw [← child_zero (p:=q) v] at n
  exact (child_differ s n (show g.second≠0 from fun e => by
    have k : (1:ℕ)=0 := congrArg Fin.val e;omega)).ne rfl

theorem Layout.row_seed {m l : ℤ} (cnt : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩) :
    ∃ r s, six eq D q u (v+1) 0=⟨r,m,m,l,l,l⟩ ∧
      six eq D q u (v+1) (child q v 0 g.second)=⟨s,0,0,0,0,0⟩ := by
  obtain ⟨a,a'⟩ := g.first_slices 1 0 (by decide)
  obtain ⟨b,b'⟩ := g.first_slices 2 0 (by decide)
  obtain ⟨p,p'⟩ := g.first_slices 0 1 (by decide)
  obtain ⟨j,j'⟩ := g.first_slices 0 2 (by decide)
  obtain ⟨r,r'⟩ := g.first_slices 0 3 (by decide)
  refine ⟨(six eq D q u (v+1) 0).h0,(six eq D q u (v+1) (child q v 0 g.second)).h0,?_,?_⟩
  · simp only [six,a,b,p,j,r]
    simp only [six,Counts.mk.injEq] at cnt
    simp only [cnt]
  · simp only [six,a',b',p',j',r']

theorem Layout.no_near {m l : ℤ} (pos : 0<m) (lp : 0<l)
    (res : (3*m+4*l)%4=2) (cnt : six eq D q u v 0=⟨m+l,m,m,l,l,l⟩)
    (z : Fin q) (nz : z≠0) (i : Fin 3) (k : Fin 4) :
    g.groups d z i k=0 := by
  by_contra ne
  have sp := g.splitQ
  have news : newColumn (g.groups (b-(v+1))) z i k := by
    rw [show b-(v+1)=d by omega];exact ⟨nz,ne⟩
  let h := fun o : Bool => child q v 0 (if o then g.second else 0)
  have hit := g.released (Nat.le_refl v) (by omega) news h
    (siblings.kids 0 (fun o : Bool => if o then g.second else 0))
  obtain ⟨y,hy,p⟩ := hit
  have e := anchor_from_spectrum (v:=fun o => six eq D q u (v+1) (h o))
    g.sp g.odd g.primes.right hy p
  obtain ⟨r,s,a,b⟩ := g.row_seed cnt
  have e0 : h false=0 := child_zero _
  have e1 : h true=child q v 0 g.second := rfl
  simp only [e0,e1,a,b,delta,sub_zero] at e
  have no := (initial m l r pos lp res).no_even e rfl rfl
  have test := (e.odd no).2.2
  dsimp only [sign] at test
  split at test <;> omega

end OrderFour.Ternary
