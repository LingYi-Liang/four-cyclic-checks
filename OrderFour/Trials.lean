import OrderFour.FirstCuts

/- A common pair of filtered runs for each assignment of targets.
The degree and physical label conclusions are derived from the
actual Gram equation for those runs. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {P : Plan (↥A) p} {Q : Plan (↥A) q}

def highBit {N : ℕ} (x : ZMod N) := decide (x.val/2%2=1)

def groupBit {N : ℕ} (x : ZMod N) (b : Bool) := if b then highBit x else bit x

def PassTogether {X : Type*} (P : Plan X p) (Q : Plan X q) (x z : X) :=
  ¬P.clash 0 x z ∧ ¬Q.clash 0 x z

structure Trials (B : Finset (Cyclic p q a b)) (y : ↥B)
    (P : Plan (↥A) p) (Q : Plan (↥A) q) (t : ↥A → Bool) : Prop where
  run : ∀ l r, ∃ k live, A.card=2*k ∧
    (∀ i ∈ A, live i ⊆ B) ∧
    (∀ e, Run A B (twisted (shearPhase e)) (Filtering.start A B) (finish A live k)) ∧
    (∀ x : ↥A, y.val ∈ live x.val ↔ P.pass 0 x l ∧ Q.pass 0 x r) ∧
    (∀ x z : ↥A, x ≠ z → y.val ∈ live x.val → y.val ∈ live z.val →
      (t x=false → lowBit x.val ≠ lowBit z.val) ∧
      (t x=true → ∀ w ∈ live x.val, y.val ≠ w → lowBit y.val ≠ lowBit w))

variable {y : ↥B} {t : ↥A → Bool}

theorem Trials.gate (tst : Trials B y P Q t) {x z : ↥A} (ne : x ≠ z)
    (pass : PassTogether P Q x z) : Gate A B x.val z.val y.val (t x) := by
  obtain ⟨l,hx,hz⟩ := Plan.common pass.1
  obtain ⟨r,kx,kz⟩ := Plan.common pass.2
  obtain ⟨k,w,n,sub,runs,matched,orient⟩ := tst.run l r
  have tx := (matched x).mpr ⟨hx,kx⟩
  have tz := (matched z).mpr ⟨hz,kz⟩
  exact ⟨k,w,n,sub,runs,tx,tz,orient x z ne tx tz⟩

theorem Trials.outputs (sp : Spectral A B)
    (tst : Trials B y P Q t) (l r) :
    ∃ x z : ↥A, x ≠ z ∧ P.pass 0 x l ∧ Q.pass 0 x r ∧ P.pass 0 z l ∧ Q.pass 0 z r := by
  obtain ⟨k,w,n,sub,runs,matched,_⟩ := tst.run l r
  have eq := Nat.mul_assoc 4 (p^a) (q^b)
  have pk : 0 < k := by have := card_pos.mpr sp.1; omega
  have f := (runs false).sparse (Rect.Pairing.signed sp eq false) pk n sub
  obtain ⟨x,z,diff,mem⟩ := card_eq_two.mp (f.column y.property)
  have a : x ∈ fibre A w y.val := by rw [mem];simp
  have b : z ∈ fibre A w y.val := by rw [mem];simp
  obtain ⟨xa,wx⟩ := mem_filter.mp a
  obtain ⟨za,wz⟩ := mem_filter.mp b
  have px := (matched ⟨x,xa⟩).mp wx
  have pz := (matched ⟨z,za⟩).mp wz
  exact ⟨⟨x,xa⟩,⟨z,za⟩,fun e => diff (congrArg Subtype.val e),px.1,px.2,pz⟩

omit [NeZero p] [NeZero q] in
theorem binary_labels {N M : ℕ} [NeZero N] (eq : N=4*M) (x z : ZMod N) (t : Bool)
    (test : Digits.Hit (p:=2) (binary t) (Rect.colour eq x) (Rect.colour eq z)) :
    (t=true ↔ bit x=bit z) ∧ groupBit x t ≠ groupBit z t := by
  obtain ⟨⟨i,hi⟩,pre,diff⟩ := test
  obtain rfl := mem_singleton.mp hi
  have ex : ZMod.val (n:=2^2) (Rect.colour eq x) = x.val%4 := Rect.colour_val eq x
  have ez : ZMod.val (n:=2^2) (Rect.colour eq z) = z.val%4 := Rect.colour_val eq z
  cases t
  · change ((Rect.colour eq x).val / 1)%2 ≠ ((Rect.colour eq z).val / 1)%2 at diff
    rw [Nat.div_one,Nat.div_one,ex,ez] at diff
    simp [bit,groupBit]
    unfold lowBit
    omega
  · change (Rect.colour eq x).val%2 = (Rect.colour eq z).val%2 at pre
    change ((Rect.colour eq x).val / 2)%2 ≠ ((Rect.colour eq z).val / 2)%2 at diff
    rw [ex,ez] at pre diff
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4)] at pre
    rw [show (4:ℕ)=2*2 from rfl,Nat.mod_mul_right_div_self,Nat.mod_mul_right_div_self,
      Nat.mod_mod,Nat.mod_mod] at diff
    simp [bit,groupBit,highBit]
    unfold lowBit
    omega

theorem Trials.different (h : Primes p q) (sp : Spectral A B)
    (tst : Trials B y P Q t) {x z : ↥A} (ne : x ≠ z) (pass : PassTogether P Q x z) :
    t x=t z ∧ groupBit x.val (t x) ≠ groupBit z.val (t z) ∧
    label t (fun a => bit a.val) x=label t (fun a => bit a.val) z := by
  have rule (j k : ↥A) (n : j ≠ k) (p0 : PassTogether P Q j k) :
      (t j=true ↔ bit j.val=bit k.val) ∧
      groupBit j.val (t j) ≠ groupBit k.val (t j) := by
    have z := (tst.gate n p0).test h sp j.property k.property (fun e => n (Subtype.ext e))
    rw [binary_colour,binary_colour] at z
    exact binary_labels _ _ _ _ z
  obtain ⟨r,s⟩ := rule x z ne pass
  have g := (rule z x ne.symm
    ⟨fun l => pass.1 (Plan.flip l),fun m => pass.2 (Plan.flip m)⟩).1
  have eq := Bool.eq_iff_iff.mpr (r.trans (eq_comm.trans g.symm))
  refine ⟨eq,by rw [← eq];exact s,?_⟩
  unfold label
  rw [← eq]
  cases b : t x
  · rfl
  · simp [r.mp b]

end OrderFour.Selections
