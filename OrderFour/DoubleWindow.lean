import OrderFour.ShoreCounts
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


variable {v : Fin p} {w' : Fin q} (a0 : OpenCorner g m u v s w')


/-- A double position and its two single neighbours. Both halves
come from the original partition. -/
structure Window (a0 : OpenCorner g m u v s w') (l n : ι) where
  left : StateAt t i l v s
  right : StateAt t i n u w'
  r : ZMod N → Bool
  b : ZMod N → Bool
  gate : Switch M A B e D (Q m) r b
  fst : half D r false=P m
  snd : ∃ k, half D r true=P k ∧ Q k=Q m

variable {a0} (W₀ : Window a0 l n)

theorem OpenCorner.window (a0 : OpenCorner g m u v s w') (pr : Primes p q)
    (hl : StateAt t i l v s) (hn : StateAt t i n u w') :
    Nonempty (Window a0 l n) := by
  obtain ⟨⟨m',_,pm,qm⟩,r,b,h,fst,snd⟩ := a0.restorable pr
  exact ⟨⟨hl,hn,r,b,h,fst,m',snd.trans pm.symm,qm⟩⟩

omit [Fintype ι] [NeZero p] [NeZero q] in
theorem three_tones {a' : ZMod N} (eq : N=4*M) (odd : Odd M)
    (ab : colour eq y≠colour eq w) (ac : colour eq y≠colour eq a')
    (bc : colour eq w≠colour eq a')
    (one : contrast M e x z y=contrast M e x z w)
    (two : contrast M e x z y=contrast M e x z a') :
    colour eq x=colour eq z := by
  have sw (a b : ZMod N) : colourSign M e a b=colourSign M e b a := by
    have h : vertical M e a b=vertical M e b a := by
      unfold vertical shearPhase;rw [mul_comm a,mul_comm (lowBit a)]
    unfold colourSign;split_ifs <;> first | rfl | grind
  have cv (u v : ZMod N) (h : contrast M e x z u=contrast M e x z v) :
      contrast M e u v x=contrast M e u v z := by
    rw [contrast,contrast,sw u x,sw v x,sw u z,sw v z]
    exact (compare_sign _ _).mp h
  exact three_labels eq odd ab ac bc (cv y w one) (cv y a' two)

include W₀
omit [Fintype ι] in
theorem Window.parts (a : Bool) : ∃ l', P l'=half D W₀.r a ∧ Q l'=Q m := by
  cases a
  · exact ⟨m,W₀.fst.symm,rfl⟩
  obtain ⟨k,h,p⟩ := W₀.snd
  exact ⟨k,h.symm,p⟩

omit [Fintype ι] in
theorem Window.column_pair :
    ∃ a ∈ Q m, ∃ b ∈ Q m, colour t.eq a≠colour t.eq b := by
  obtain ⟨a,ha⟩ := (W₀.gate.cols false).nt
  obtain ⟨b,hb⟩ := (W₀.gate.cols true).nt
  obtain ⟨ma,ea⟩ := mem_filter.mp ha
  obtain ⟨mb,eb⟩ := mem_filter.mp hb
  have r := W₀.gate.reverse t.sp t.eq
  exact ⟨a,ma,b,mb,fun h => by
    have e := r.same_colour t.sp.symm t.eq t.odd ma mb h
    rw [ea,eb] at e;contradiction⟩

omit [Fintype ι] in
theorem Window.tone {a : Bool} (hx : x ∈ half D W₀.r a) (hz : z ∈ half D W₀.r a)
    (hy : y ∈ Q m) (hw : w ∈ Q m) : contrast M e x z y=contrast M e x z w := by
  have h := (on_label t.eq t.odd e (W₀.gate.sub x (mem_filter.mp hx).1 z
    (mem_filter.mp hz).1 y hy w hw)).mp ((W₀.gate.rows a).rank x hx z hz y hy w hw)
  exact (vertical_cross t.eq t.odd e _ _ _ _).mp h

omit [Fintype ι] in
theorem Window.separates {a : Bool} (hx : x ∈ half D W₀.r a) (hz : z ∈ half D W₀.r a)
    (hy : y ∈ Q m) (out : colour t.eq w ∉ palette t.eq (Q m))
    (same : score e M w y x=score e M w y z) : colour t.eq x=colour t.eq z := by
  obtain ⟨b,mb,c,mc,ne⟩ := W₀.column_pair
  have no (u) (hu : u ∈ Q m) : colour t.eq u ≠ colour t.eq w :=
    fun h => out (mem_image.mpr ⟨u,hu,h⟩)
  have eq : contrast M e x z w=contrast M e x z y := (compare_sign w y).mpr same
  exact three_tones t.eq t.odd ne (no b mb) (no c mc) (W₀.tone hx hz mb mc)
    ((W₀.tone hx hz mb hy).trans eq.symm)

end OrderFour.Advance
