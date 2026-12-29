import OrderFour.TreeStep
set_option autoImplicit false
noncomputable section
namespace OrderFour.Process
open Rect Advance History Changes Finset Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

variable {r s u v : ℕ} {S U V Z : Finset (Place N)}
variable [NeZero p] [NeZero q] {π : ZMod N →+* ZMod (p^a)} {j : Fin a} {i : Fin p}
variable {ρ : ZMod N →+* ZMod (q^b)} {k : Fin b}
variable {f g : ZMod N → Bool}
variable (env : Setting p q a b M A B)
variable {H H' : Marks N a} {G G' : Marks N b}
variable {L K J : Log p q a b M A B e}

variable {n : ℕ} {sched : Fin n → Visit p q a b M A B e} {ids : List (Fin n)}
variable {z0 z1 : Place N}

open Selections
variable {X : Finset ↥A}

include env in
theorem Tape.opening (path : Tape M A B e π ρ H G S Z L) (stage : Stage p q a b A B e S)
    (map : ids.map sched=L) (mem : z0 ∈ S) (c : overColumn X y z0)
    {choose : ↥A → Fin n} (chosen : Initial sched ids y choose X) :
    Opening π ρ H G sched y choose X z0 := by
  induction path generalizing X z0 ids with
  | nil =>
    rw [zero_ids _ map] at chosen
    apply OpeningTree.stop
    intro x hx
    obtain ⟨l,h⟩ := chosen x hx
    simp [visits] at h
  | @cons S U V Z R T L K one sub _ ih =>
    obtain ⟨b,c',rfl,front,tail⟩ := List.map_eq_append_iff.mp map
    have before := (one.action.sections env).1
    have next := (one.action.apply_to env stage sub).1
    by_cases acted : z0 ∈ U
    case neg =>
      have e := mem_sdiff.mpr ⟨mem,acted⟩
      refine ih next tail (mem_union_right _ e) c ?_
      intro x hx
      obtain ⟨ls,h⟩ := chosen x hx
      have out := stage.outside before sub e (x:=x.val) (y:=y) ⟨c.1 _ hx,c.2⟩
      rw [visits_add,one.missed front out,List.nil_append] at h
      exact ⟨_,h⟩
    rcases one.classify env acted c with ⟨nil,odd⟩|⟨d,eq,l,r,all⟩
    · rw [zero_ids _ (front.trans nil),List.nil_append] at chosen
      rcases odd with ⟨read,kids⟩|⟨read,kids⟩
      · apply OpeningTree.lp read
        intro i
        obtain ⟨z,m,zk,zr,loc⟩ := kids i
        have ok := ih next tail (mem_union_left _ m) loc (chosen.smaller (filter_subset _ _))
        unfold Opening at ok
        rw [zk,zr] at ok
        exact ok
      apply OpeningTree.lq read
      intro i
      obtain ⟨z,m,zk,zr,loc⟩ := kids i
      obtain ⟨w,hw,rfl⟩ := mem_map.mp m
      have ok := ih next tail (mem_union_left _ hw) (over_swap loc)
        (chosen.smaller (filter_subset _ _))
      change Opening π ρ H G sched y choose _ w at ok
      change w.row.r=z0.row.r+1 at zk
      change w.row.l=z0.row.l at zr
      unfold Opening at ok
      rw [zk,zr] at ok
      exact ok
    obtain ⟨i,rfl,t⟩ := one_id _ (front.trans eq)
    subst d
    have same := Initial.same (ids:=c') (i:=i) chosen all
    apply OpeningTree.stop
    intro x hx
    rw [same x hx]
    exact ⟨l,r,same⟩

include env in
theorem Tape.initial (path : Tape M A B e π ρ H G (origin p q a b A B) Z L)
    (map : ids.map sched=L) (y : ↥B) {choose : ↥A → Fin n}
    (chosen : Initial sched ids y.val choose univ) :
    OpeningTree (localPlan A π H y.val) (localPlan A ρ G y.val) choose
      (fun i => (sched i).r) (fun i => (sched i).s) univ 0 0 :=
  path.opening env (env.start e) map (in_family (beginAt p q a b A B) y)
    ⟨fun x _ => x.property,mem_singleton_self _⟩ chosen

end OrderFour.Process
