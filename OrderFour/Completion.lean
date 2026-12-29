import OrderFour.Program
set_option autoImplicit false
noncomputable section
namespace OrderFour.History
open Changes Rect Finset Selections Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {e : Bool}
variable {A B : Finset (Tiling.Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

def extendMask {N n : ℕ} {A B : Finset (ZMod N)}
    (m : ↥A → ↥B → Finset (Fin n)) (x y : ZMod N) : Finset (Fin n) :=
  if hx : x ∈ A then if hy : y ∈ B then OrderFour.Pure.flip (m ⟨x,hx⟩ ⟨y,hy⟩)
    else ∅ else ∅

theorem sink_filter (h : Primes p q) (τ : Perms p) (σ : Perms q) :
    (sink A B (extendMask l) (extendMask r) u v).map
      (Box.filter (lettersP h) (lettersQ h) τ σ) =
    finish A (Live h A B l r τ σ) (p^u*q^v) := by
  rw [sink,batch,Multiset.map_map,finish,packets]
  congr 1
  funext i
  let z := box {i.val} {i.val} B (extendMask l) (extendMask r) u v
  have hs : (z.filter (lettersP h) (lettersQ h) τ σ).live = Live h A B l r τ σ i.val := by
    ext y
    by_cases hy : y ∈ B
    · let j : ↥B := ⟨y,hy⟩
      rw [Box.mem,Live.test h τ σ i j]
      dsimp only [z,box,Box.pass]
      rw [and_iff_right hy]
      simp only [mem_singleton,forall_eq]
      simp only [extendMask,dif_pos i.property,dif_pos hy,read_flip]
      rfl
    · exact iff_of_false (fun t => hy (z.sub _ _ _ _ t)) (fun t =>
        hy (Live.sub h _ _ _ i.property t))
  exact congrArg (fun W => Packet.mk {i.val} W (p^u*q^v)) hs

def Sweep (h : Primes p q) (e : Bool) (u v : ℕ)
    (l : ↥A → ↥B → Finset (Fin a)) (r : ↥A → ↥B → Finset (Fin b)) :=
  Program (p^a*q^b) A B e (lettersP h) (lettersQ h)
    (source A B a b) (sink A B (extendMask l) (extendMask r) u v)

theorem Sweep.apply (d : Sweep h e u v l r) (sp : Spectral A B) (two : B.card%4=2)
    (τ : Perms p) (σ : Perms q) :
    Run A B (twisted (shearPhase e)) (Filtering.start A B)
      (finish A (Live h A B l r τ σ) (p^u*q^v)) := by
  have g := (Program.filter h (Nat.mul_assoc _ _ _) sp two d)
    (source_tracked _ _ _)
  have res := g.2 τ σ
  rwa [source_filter,sink_filter] at res

theorem Sweep.counts (d : Sweep h e u v l r) (sp : Spectral A B) (two : B.card%4=2)
    (i : ↥A) (j : ↥B) : (l i j).card=u ∧ (r i j).card=v := by
  have g := (Program.filter h (Nat.mul_assoc _ _ _) sp two d)
    (source_tracked _ _ _)
  have result := (Tracked.batch_iff _).mp g.1 i
  have t := result.each i.val (mem_singleton_self _)
  have hl : (extendMask l i.val j.val).card=u := t.boundL _ j.property
  have hr : (extendMask r i.val j.val).card=v := t.boundR _ j.property
  simpa [extendMask,i.property,j.property] using And.intro hl hr

theorem raw_size {N k : ℕ} {A B : Finset (ZMod N)}
    {live : ZMod N → Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
    (run : Run A B F (Filtering.start A B) (finish A live k)) (f : Pairing A B F)
    (j : ↥B) : A.card=k*(fibre A live j.val).card := by
  have eq := congrFun (congrFun (run.invariant f.row) j.val) j.val
  rw [Filtering.initial f j.property,if_pos rfl,final_kernel] at eq
  have count : (∑ x ∈ A, Filtering.restrict F live x j.val *
      star (Filtering.restrict F live x j.val)) = ((fibre A live j.val).card:ℂ) := by
    have e : ((fibre A live j.val).card:ℂ) = ∑ _x ∈ fibre A live j.val, (1:ℂ) := by simp
    rw [e,fibre,sum_filter]
    refine sum_congr rfl fun x _ => ?_
    by_cases h : j.val ∈ live x
    · rw [Filtering.restrict,if_pos h,if_pos h,f.row.unit]
    · simp [Filtering.restrict,h]
  rw [count] at eq
  exact_mod_cast eq

theorem two_fibres {N k : ℕ} {A B : Finset (ZMod N)}
    {live : ZMod N → Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}
    (run : Run A B F (Filtering.start A B) (finish A live k)) (f : Pairing A B F)
    (odd : Odd k) (two : B.card%4=2) (j : ↥B) (tag : ↥A → Bool)
    (apart : ∀ x z : ↥A, x ≠ z → j.val ∈ live x.val → j.val ∈ live z.val →
      tag x ≠ tag z) : A.card = 2*k := by
  let S := fibre A live j.val
  let key := fun x : ↥S => tag ⟨x.val,(mem_filter.mp x.property).1⟩
  have inj : Function.Injective key := by
    intro x z eq
    by_contra ne
    obtain ⟨hx,hj⟩ := mem_filter.mp x.property
    obtain ⟨hz,hzj⟩ := mem_filter.mp z.property
    exact apart ⟨x.val,hx⟩ ⟨z.val,hz⟩ (fun he => ne (Subtype.ext (congrArg (fun x : ↥A => x.val) he))) hj hzj eq
  have bound := Fintype.card_le_of_injective key inj
  rw [Fintype.card_coe,Fintype.card_bool] at bound
  have sz : A.card=k*S.card := raw_size run f j
  rw [← f.eq] at two
  rw [Nat.odd_iff] at odd
  rcases show S.card=0 ∨ S.card=1 ∨ S.card=2 from by omega with eq|eq|eq
  · rw [eq,mul_zero] at sz;omega
  · rw [eq,mul_one] at sz;omega
  · rw [eq,mul_comm] at sz; exact sz

end OrderFour.History
