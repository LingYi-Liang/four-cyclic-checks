import OrderFour.Sections
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {d : Wing N} {j k : Place N}
variable {S U V Z : Finset (Place N)}

variable {I : Type} [Fintype I] {f : I → Place N}
def family (f : I → Place N) := univ.image f

omit [NeZero N] in
theorem mem_family : j ∈ family f ↔ ∃ i, f i=j := by simp [family]

omit [NeZero N] in
theorem in_family (f : I → Place N) (i : I) : f i ∈ family f := mem_family.mpr ⟨i,rfl⟩

omit [NeZero N] in
theorem family_size (inj : Function.Injective f) : (family f).card=Fintype.card I := by
  rw [family,card_image_of_injective _ inj,card_univ]

omit [NeZero N] in
theorem family_sum (inj : Function.Injective f) (m : Place N → ℕ) :
    (∑ j ∈ family f, m j)=∑ i, m (f i) :=
  sum_image (fun _ _ _ _ h => inj h)

omit [NeZero N] in
theorem family_map {X : Type} (inj : Function.Injective f) (m : Place N → X) :
    (family f).val.map m=univ.val.map (fun i => m (f i)) := by
  have h : family f=univ.map (⟨f,inj⟩ : I ↪ Place N) := by
    ext j
    rw [mem_family,mem_map]
    simp
  rw [h,Finset.map_val,Multiset.map_map]
  rfl

omit [NeZero N] in
theorem family_exchange (f : I → Place N) (g : Place N ≃ Place N) :
    (family f).map g.toEmbedding=family (fun i => g (f i)) := by
  ext j
  simp only [mem_map,mem_family,Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨i,⟨l,rfl⟩,rfl⟩;exact ⟨l,rfl⟩
  rintro ⟨i,rfl⟩
  exact ⟨f i,⟨i,rfl⟩,rfl⟩

theorem section_family (f : I → Place N)
    (legal : ∀ i, Valid p q a b A B e (f i))
    (reg : ∀ i, (f i).row.pts ⊆ R ∧ (f i).col.pts ⊆ T)
    (occ : ∀ x ∈ R, ∀ y ∈ T, ∃! i, (f i).has x y) :
    SectionAt p q a b A B e R T (family f) := by
  refine ⟨?_,?_,?_⟩
  · intro j h
    obtain ⟨i,rfl⟩ := mem_family.mp h;exact legal i
  · intro j h
    obtain ⟨i,rfl⟩ := mem_family.mp h;exact reg i
  intro x hx y hy
  obtain ⟨i,hi,d⟩ := occ x hx y hy
  refine ⟨f i,⟨in_family _ _,hi⟩,?_⟩
  rintro j ⟨mj,hj⟩
  obtain ⟨k,rfl⟩ := mem_family.mp mj
  exact congrArg f (d k hj)

theorem place_single (g : Valid p q a b A B e j) :
    SectionAt p q a b A B e j.row.pts j.col.pts {j} := by
  refine ⟨fun k h => ?_,fun k h => ?_,fun x hx y hy =>
    ⟨j,⟨mem_singleton_self _,hx,hy⟩,fun _ hk => mem_singleton.mp hk.1⟩⟩
  · rw [mem_singleton.mp h];exact g
  rw [mem_singleton.mp h];exact ⟨Subset.rfl,Subset.rfl⟩

theorem SectionAt.exchange (g : SectionAt p q a b A B e R T S) :
    SectionAt q p b a A B e R T (S.map (across N).toEmbedding) := by
  refine ⟨?_,?_,?_⟩
  · intro j h
    obtain ⟨i,prev,rfl⟩ := mem_map.mp h;exact (g.legal i prev).exchange
  · intro j h
    obtain ⟨i,prev,rfl⟩ := mem_map.mp h;exact g.region i prev
  intro x hx y hy
  obtain ⟨i,⟨hi,h⟩,u⟩ := g.cover x hx y hy
  refine ⟨i.swap,⟨mem_map.mpr ⟨_,hi,rfl⟩,h⟩,?_⟩
  rintro j ⟨mj,m⟩
  obtain ⟨k,hk,rfl⟩ := mem_map.mp mj
  exact congrArg Place.swap (u k ⟨hk,m⟩)

end OrderFour.Process
