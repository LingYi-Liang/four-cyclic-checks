import OrderFour.BothMarginals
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


variable {g} (blocks : DoublePattern g) (opposite : Opposite g) {l n : ι}

def occupied (t : Interior M A B D e P Q f π ρ j k) (i : ι) (u : Fin p) (s : Fin q) :=
  ∃ m, sameGroup t.dep j k D m ∧ t.key m=location t i u s

def Hollow (g : ManyColours t i) : Prop :=
  ∀ u s, g.row u ≠ g.col s → ¬occupied t i u s

theorem Hollow.signs (h : Hollow g) {v : Fin p} {w : Fin q}
    (a : StateAt t i l u s) (b : StateAt t i n v w)
    (d : g.row u≠g.row v) (pair : Joint t x z) :
    contrast M e x z (f l)= -contrast M e x z (f n) := by
  have law : Additive (panel t i x z) := t.additive pair.hx pair.hz pair.left pair.right _
  have m (k j) (ne : g.row k≠g.col j) : panel t i x z k j=0 :=
    t.absent pair.hx pair.left pair.right _ (fun l gl key => (h k j ne ⟨l,gl,key⟩).elim)
  have eq := law u v s w
  rw [m u w (by rw [← b.cell g];exact d),m v s (by rw [← a.cell g];exact d.symm),zero_add] at eq
  change t.coeff x z (location t i u s)+t.coeff x z (location t i v w)=0 at eq
  rw [g.full_value pair a.1 a.2.1 a.2.2,g.full_value pair b.1 b.2.1 b.2.2] at eq
  apply mul_left_cancel₀ (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne')
  rw [mul_neg]
  exact eq_neg_iff_add_eq_zero.mpr eq

include blocks in
theorem DoublePattern.not_hollow (pr : Primes p q) : ¬Hollow g := by
  intro h
  have opposed : Opposite g :=
    fun _ _ _ _ _ _ a b d _ _ joint _ => h.signs a b d joint
  obtain ⟨v,d⟩ := onto_bool blocks.rows (!(g.row 0))
  obtain ⟨w,f'⟩ := onto_bool blocks.cols (!(g.row 0))
  obtain ⟨n,gn,pn,key⟩ := g.point v w (d.trans f'.symm)
  have a : StateAt t i i 0 0 := ⟨g.group,g.full,by simp [location]⟩
  have b : StateAt t i n v w := ⟨gn,pn,key⟩
  have diff : g.row 0≠g.row v := by rw [d];simp
  have dis (x z) (pair : Joint t x z) :
      contrast M e x z (f i) ≠ contrast M e x z (f n) := by
    have val := h.signs a b diff pair
    have := pair_values x z (f n) M e
    omega
  have pair : Joint t g.x g.z := ⟨g.hx,g.hz,g.left,g.right⟩
  have change : colour t.eq g.x ≠ colour t.eq g.z := by
    intro eq
    apply dis _ _ pair
    rw [contrast,contrast,same_sign t.eq e eq,same_sign t.eq e eq,sign_square,sign_square]
  have p0 := Opposite.uniform_p blocks opposed pr pair change
  have q0 := Opposite.uniform_q blocks opposed pr pair change
  obtain ⟨a,ha,b,hb,m,l,k⟩ := same_weight_pair pr.odd (pr.odd.trans pr.lt) p0 q0
    ⟨g.x,g.hx⟩ (score e M (f i) (f n)) (fun x => score_values _ _ x _ _)
  exact dis a b ⟨ha,hb,m,l⟩ ((compare_sign _ _).mpr k)

include blocks in
theorem DoublePattern.corner (pr : Primes p q) :
    ∃ m u v s w, OpenCorner g m u v s w := by
  have h := blocks.not_hollow pr
  unfold Hollow at h
  push Not at h
  obtain ⟨u,s,d,⟨m,g0,whereAt⟩⟩ := h
  obtain ⟨v,lv⟩ := onto_bool blocks.rows (g.col s)
  obtain ⟨w,lw⟩ := onto_bool blocks.cols (g.row u)
  exact ⟨m,u,v,s,w,g0,whereAt,d,lv,lw.symm⟩

end OrderFour.Advance
