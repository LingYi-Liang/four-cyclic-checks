import OrderFour.DoubleWindow
import OrderFour.DiagonalCounts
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



variable {a0} (W₀ : Window a0 l n) (pr : Primes p q)
include W₀

include pr
theorem Window.equation (h : Joint t x z) :
    t.coeff x z (t.key m) = ((Q i).card:ℤ) *
      (contrast M e x z (f l)+contrast M e x z (f n)) := by
  have ad : Tables.Additive (panel t i x z) :=
    t.additive h.hx h.hz h.left h.right (t.key i)
  have zero : t.coeff x z (location t i v w')=0 :=
    t.absent h.hx h.left h.right _ (fun a ga ea => (a0.blank_across pr ⟨a,ga,ea⟩).elim)
  have eq : t.coeff x z (location t i u s)+t.coeff x z (location t i v w') =
      t.coeff x z (location t i v s)+t.coeff x z (location t i u w') :=
    (ad u v s w').trans (add_comm _ _)
  rw [zero,add_zero,← a0.key,g.full_value h W₀.left.1 W₀.left.2.1 W₀.left.2.2,
    g.full_value h W₀.right.1 W₀.right.2.1 W₀.right.2.2,← mul_add] at eq
  exact eq

theorem Window.same_half (h : Joint t x z) (same : W₀.r x=W₀.r z)
    (hy : y ∈ Q m) :
    contrast M e x z (f l)=contrast M e x z y ∧ contrast M e x z (f n)=contrast M e x z y := by
  have xx : x ∈ half D W₀.r (W₀.r z) := mem_filter.mpr ⟨h.hx,same⟩
  have zz : z ∈ half D W₀.r (W₀.r z) := mem_filter.mpr ⟨h.hz,rfl⟩
  obtain ⟨p,pp,pq⟩ := W₀.parts (W₀.r z)
  have mx : x ∈ P p := by rw [pp];exact xx
  have mz : z ∈ P p := by rw [pp];exact zz
  have gp := t.rel h.hx h.left h.right mx mz
  have hit : f p ∈ Q m := by rw [← pq];exact t.repr p
  have lab : t.key p=t.key m := t.address a0.group hit
  have size := W₀.equation pr h
  rw [← lab,t.single g.reduced h.hx h.left h.right gp mx,Rect.weight,if_pos ⟨mx,mz⟩,
    pq,a0.twice,Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:ℤ),mul_assoc] at size
  have val := mul_left_cancel₀ (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne') size
  change 2*contrast M e x z (f p)=_ at val
  rw [← W₀.tone xx zz hit hy]
  have := pair_values x z (f l) M e
  have := pair_values x z (f n) M e
  have := pair_values x z (f p) M e
  omega

theorem Window.across (h : Joint t x z) (diff : W₀.r x≠W₀.r z) :
    contrast M e x z (f l)= -contrast M e x z (f n) := by
  have zero : t.coeff x z (t.key m)=0 := by
    apply t.absent h.hx h.left h.right
    intro k gk key kx kz
    have clash (u) (hu : u ∈ P k) : W₀.r u≠false := by
      intro e
      have um : u ∈ P m := by
        rw [← W₀.fst];exact mem_filter.mpr ⟨gk.2.2 hu,e⟩
      have eq := t.separate g.reduced gk a0.group key hu um
      apply diff
      rw [eq,← W₀.fst] at kx kz
      exact (mem_filter.mp kx).2.trans (mem_filter.mp kz).2.symm
    have a := clash x kx
    have b := clash z kz
    cases h1 : W₀.r x <;> cases h2 : W₀.r z <;> simp_all
  rw [W₀.equation pr h] at zero
  exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp zero).resolve_left
    (Int.natCast_ne_zero.mpr (card_pos.mpr (t.partition.sat i).nt).ne'))

theorem Window.invisible (h : Joint t x z) (same : W₀.r x=W₀.r z)
    (out : colour t.eq (f l) ∉ palette t.eq (Q m) ∨ colour t.eq (f n) ∉ palette t.eq (Q m)) :
    colour t.eq x=colour t.eq z := by
  have xx : x ∈ half D W₀.r (W₀.r z) := mem_filter.mpr ⟨h.hx,same⟩
  have zz : z ∈ half D W₀.r (W₀.r z) := mem_filter.mpr ⟨h.hz,rfl⟩
  have occ := t.repr m
  obtain ⟨left,right⟩ := W₀.same_half pr h same occ
  rcases out with o|o
  · exact W₀.separates xx zz occ o ((compare_sign _ _).mp left)
  · exact W₀.separates xx zz occ o ((compare_sign _ _).mp right)

end OrderFour.Advance
