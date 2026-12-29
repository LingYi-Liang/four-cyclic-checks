import OrderFour.RestorePair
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
variable [Fintype ι]



variable {t} {H : Fin p → Fin q → ℤ}

variable (v : Witness t i x z) (red : t.Reduced) (full : P i=D) {c : ZMod 4}

variable (diag : Diagonal H)
    (scale : ∀ u s, panel t i x z u s=((Q i).card:ℤ)*H u s)

open Changes

def Restorable (t : Interior M A B D e P Q f π ρ j k) (L : ZMod (index p q j k))
    (c : ZMod 4) :=
  ∃ m n, sameGroup t.dep j k D m ∧ t.key m=L ∧ P m=patch t.eq D c ∧
    sameGroup t.dep j k D n ∧ P n=D \ P m ∧ Q n=Q m ∧
    ∃ r s, Switch M A B e D (Q m) r s ∧ half D r false=P m ∧ half D r true=P n

/-- Both rectangle indices at each restoration refer to members
of the given partition. The two tables separate the signs. -/
structure Restoration (t : Interior M A B D e P Q f π ρ j k) (i : ι) (x z : ZMod N) where
  c : ZMod 4
  even : D.card=2*(patch t.eq D c).card
  plus : Fin p → Fin q → ℤ
  minus : Fin p → Fin q → ℤ
  pLines : Parallel plus
  mLines : Parallel minus
  data : ∀ u s, (plus u s=0 ∨ plus u s=1) ∧ (minus u s=0 ∨ minus u s=1) ∧
    panel t i x z u s=((Q i).card:ℤ)*(plus u s-minus u s)
  restore : ∀ u s, plus u s=1 → minus u s=1 → Restorable t (location t i u s) c
  needed : ∃ u s, plus u s=1 ∧ minus u s=1

include v red full diag scale in
theorem Witness.plan (p0 : Primes p q) (diff : colour t.eq x≠colour t.eq z) :
    Nonempty (Restoration t i x z) := by
  obtain ⟨c,_,lt,ge⟩ := v.bigger full diff
  have sub : patch t.eq D c ⊆ P i := by rw [full];exact filter_subset _ _
  obtain ⟨y,hy,w,hw,l,r⟩ := v.major red (full_support full) p0.odd (p0.odd.trans p0.lt)
    diag scale sub (by rw [full];exact ge)
  obtain ⟨equal,g,h,pg,ph,details⟩ := v.counted red full hy hw l r lt diag scale
  refine ⟨⟨c,equal,g,h,pg,ph,?_,?_,?_⟩⟩
  · intro u s
    obtain ⟨ga,ha,sg,_⟩ := details u s
    exact ⟨ga,ha,(scale u s).trans (congrArg (fun k => ((Q i).card:ℤ)*k) sg)⟩
  · intro u s gu hu
    obtain ⟨_,_,sg,count⟩ := details u s
    rw [gu,hu] at sg count
    have zero : panel t i x z u s=0 := by rw [scale,sg,sub_self,mul_zero]
    have nz : panel t i y w u s≠0 := by
      rw [count]
      exact mul_ne_zero (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne')
        (by decide)
    obtain ⟨m,gm,eq,pc,_⟩ := v.off_diag red full hy hw l r zero nz
    obtain ⟨⟨n,gn,pp,qq⟩,a,b,z,l,r⟩ := v.restore red full diag scale p0 gm pc
      (by rw [pc];exact equal) eq
    exact ⟨m,n,gm,eq,pc,gn,pp,qq,a,b,z,l,r.trans pp.symm⟩
  · obtain ⟨u,u',s,s',a,b,c,d⟩ := diag.corners
    have val (i k) : (g i k=0 ∨ g i k=1) ∧ (h i k=0 ∨ h i k=1) ∧ H i k=g i k-h i k :=
      ⟨(details i k).1,(details i k).2.1,(details i k).2.2.1⟩
    have := val u s
    have := val u' s'
    have := val u s'
    have := val u' s
    have eq : g u s + g u' s' = g u s' + g u' s := by
      rcases pg with p|p
      · rw [p u u' s,p u u' s',add_comm]
      · rw [p u s s',p u' s s']
    rcases show g u s'=1 ∧ h u s'=1 ∨ g u' s=1 ∧ h u' s=1 by omega with e|e
    · exact ⟨u,s',e⟩
    · exact ⟨u',s,e⟩

include v red full in
theorem Witness.two_colour (p0 : Primes p q) (diff : colour t.eq x≠colour t.eq z) :
    Move M A B D e P Q i π ρ j k ∨ Nonempty (Restoration t i x z) := by
  rcases v.alternative red (full_support full) with yes|⟨_,d,s⟩
  · exact Or.inl yes
  · exact Or.inr (v.plan red full d s p0 diff)

end OrderFour.Advance
