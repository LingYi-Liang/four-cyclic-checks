import OrderFour.Children

/- Histories are generated from local moves. Only population,
sample and budget tests are needed at individual nodes. The history
relation contains no comparisons between two runs. -/
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Histories Atoms Finset
variable {p q u v k : ℕ} {X : Type*} [Fintype X]
variable {α : X → Atoms.Stream p} {β : X → Atoms.Stream q}

def mass (α : X → Atoms.Stream p) (β : X → Atoms.Stream q) (i : Word p) (j : Word q) :=
  (bucket α β i j).card

structure Local (α : X → Atoms.Stream p) (β : X → Atoms.Stream q)
    (u v k : ℕ) (a : Trace p) (b : Trace q) : Prop where
  le : weight a ≤ u
  re : weight b ≤ v
  number : mass α β (digits a) (digits b) = k*p^(u-weight a)*q^(v-weight b)
  l : Nonempty (Samples p a u (fun w => mass α β w (digits b)))
  r : Nonempty (Samples q b v (fun w => mass α β (digits a) w))

theorem Local.swap {a b} (g : Local α β u v k a b) : Local β α v u k b a := by
  have sw : ∀ i j, mass β α j i = mass α β i j :=
    fun i j => congrArg Finset.card (bucket_swap _ _ _ _)
  refine ⟨g.re,g.le,?_,?_,?_⟩
  · rw [sw,g.number];ring
  · simp only [sw];exact g.r
  · simp only [sw];exact g.l

def Fixed (α : X → Atoms.Stream p) (β : X → Atoms.Stream q)
    (a : Trace p) (b : Trace q) (i : Fin p) :=
  ∀ x ∈ bucket α β (digits a) (digits b), α x a.length=i

theorem Fixed.all {a b i} (f : Fixed α β a b i) (z : Word q) (le : digits b <:+ z) :
    Concentrated (fun w => mass α β w z) (digits a) i := by
  have val (l : Fin p) : bucket α β (l::digits a) z =
      if i=l then bucket α β (digits a) z else ∅ := by
    ext x
    have main : Fits (digits a) (α x) → Fits z (β x) → α x (digits a).length=i := by
      intro h t
      rw [digits_length]
      exact f x (memBucket.mpr ⟨h,t.shorten le⟩)
    rw [memBucket,fits_cons]
    split
    next e =>
      rw [memBucket]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(main h.1 h.2).trans e⟩,h.2⟩⟩
    next e =>
      simp only [notMem_empty,iff_false]
      exact fun h => e ((main h.1.1 h.2).symm.trans h.1.2)
  exact ⟨by simp only [mass,val,if_true],fun j hj => by
    simp only [mass,val,if_neg hj.symm,card_empty]⟩

inductive Reach (α : X → Atoms.Stream p) (β : X → Atoms.Stream q) (u v k : ℕ) :
    Trace p → Trace q → Prop
  | root (g : Local α β u v k [] []) : Reach α β u v k [] []
  | ls {a b i} (h : Reach α β u v k a b) (fixed : Fixed α β a b i)
      (g : Local α β u v k ((i,false)::a) b) : Reach α β u v k ((i,false)::a) b
  | lb {a b} (h : Reach α β u v k a b) (g : ∀ i, Local α β u v k ((i,true)::a) b)
      (i : Fin p) : Reach α β u v k ((i,true)::a) b
  | rs {a b j} (h : Reach α β u v k a b) (fixed : Fixed β α b a j)
      (g : Local α β u v k a ((j,false)::b)) : Reach α β u v k a ((j,false)::b)
  | rb {a b} (h : Reach α β u v k a b) (g : ∀ j, Local α β u v k a ((j,true)::b))
      (j : Fin q) : Reach α β u v k a ((j,true)::b)

theorem Reach.swap {a b} (h : Reach α β u v k a b) : Reach β α v u k b a := by
  induction h with
  | root g => exact .root g.swap
  | ls _ f g ih => exact .rs ih f g.swap
  | rs _ f g ih => exact .ls ih f g.swap
  | lb _ g i ih => exact .rb ih (fun j => (g j).swap) i
  | rb _ g j ih => exact .lb ih (fun i => (g i).swap) j

theorem Reach.ok {a b} (h : Reach α β u v k a b) : Local α β u v k a b := by
  cases h with
  | root g | ls _ _ g | rs _ _ g => exact g
  | lb _ g i | rb _ g i => exact g i

theorem axis (α : X → Atoms.Stream p) (β : X → Atoms.Stream q) (u v k : ℕ) :
    Axis p q u (mass α β) (Reach α β u v k) := by
  refine ⟨fun h => h.ok.le,bucket_sum α β,fun h => h.ok.l,?_⟩
  intro a b w i s h lt
  induction h with
  | root _ => simp at lt
  | ls prev fixed _ ih =>
    rcases List.suffix_cons_iff.mp lt with he|le
    · obtain ⟨eq,rfl⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨_,List.suffix_rfl,prev,by simp,fun _ => fixed.all⟩
    · exact ih le
  | lb prev g _ ih =>
    rcases List.suffix_cons_iff.mp lt with he|le
    · obtain ⟨eq,rfl⟩ := List.cons.inj he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      exact ⟨_,List.suffix_rfl,prev,fun _ j => .lb prev g j,by simp⟩
    · exact ih le
  | rs _ _ _ ih | rb _ _ _ ih =>
    obtain ⟨z,hz,rest⟩ := ih lt
    exact ⟨z,hz.trans (List.suffix_cons _ _),rest⟩

theorem readings (α : X → Atoms.Stream p) (β : X → Atoms.Stream q) (u v k : ℕ)
    (hp : 2 ≤ p) (hq : 4 < q) (hk : 0 < k) (small : k ≤ 2) (cop : Nat.Coprime p q) :
    Readings p q u v k (mass α β) (Reach α β u v k) := by
  refine ⟨hp,hq,hk,small,cop,axis _ _ _ _ _,?_,fun h => h.ok.number⟩
  have em : (fun y x => mass α β x y) = mass β α :=
    funext fun _ => funext fun _ => congrArg Finset.card (bucket_swap _ _ _ _)
  have eh : (fun b a => Reach α β u v k a b) = Reach β α v u k :=
    funext fun _ => funext fun _ => propext ⟨Reach.swap,Reach.swap⟩
  rw [em,eh]
  exact axis _ _ _ _ _

end OrderFour.Selections
