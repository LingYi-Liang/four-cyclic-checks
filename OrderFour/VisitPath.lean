import OrderFour.AtCell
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

omit [NeZero p] [NeZero q] in
theorem visits_add (f : Fin n → Visit p q a b M A B e) (u v : List (Fin n)) (x y) :
    visits f (u++v) x y=visits f u x y ++ visits f v x y := List.filter_append _ _

omit [NeZero p] [NeZero q] [NeZero N] in
theorem end_width (p q a b : ℕ) (A B : Finset (ZMod N))
    (mem : z0 ∈ mirror (origin p q a b B A)) : z0.col.pts=B := by
  obtain ⟨_,hi,rfl⟩ := mem_map.mp mem
  obtain ⟨i,rfl⟩ := mem_family.mp hi
  rfl

include env

theorem Tape.follow (path : Tape M A B e π ρ H G S Z L)
    (finished : Z=mirror (origin p q a b B A))
    (start : Stage p q a b A B e S) (map : ids.map sched=L)
    (mem : z0 ∈ S) (hit : z0.has x y) :
    Remainder sched x y z0 (visits sched ids x y) := by
  induction path generalizing ids z0 with
  | nil =>
    rw [zero_ids _ map]
    exact .finish ⟨1,odd_one,by rw [end_width p q a b A B (finished ▸ mem),one_mul]⟩
  | @cons S U V Z R T L K one sub _ ih =>
    obtain ⟨b,c,rfl,front,tail⟩ := List.map_eq_append_iff.mp map
    rw [visits_add]
    obtain ⟨before,after⟩ := one.action.sections env
    have next := (one.action.apply_to env start sub).1
    by_cases in0 : z0 ∈ U
    case neg =>
      have m := mem_sdiff.mpr ⟨mem,in0⟩
      have no := start.outside before sub m hit
      rw [one.missed front no,List.nil_append]
      exact ih finished next tail (mem_union_right _ m) hit
    obtain ⟨r,s⟩ := before.region z0 in0
    obtain ⟨z1,⟨m,h⟩,_⟩ := after.cover x (r hit.1) y (s hit.2)
    have rest := ih finished next tail (mem_union_left _ m) h
    rcases one.cell env in0 m hit h with ⟨nil,lag⟩|⟨d,eq,atD,old,new⟩
    · rw [zero_ids _ (front.trans nil)]
      exact rest.extend lag
    obtain ⟨i,rfl,p⟩ := one_id _ (front.trans eq)
    subst d
    rw [new] at rest
    rw [old,visits_cons atD]
    exact rest.add

theorem Tape.first (path : Tape M A B e π ρ H G (origin p q a b A B)
    (mirror (origin p q a b B A)) L) (map : ids.map sched=L)
    (x : ↥A) (y : ↥B) :
    ∃ i rest, visits sched ids x.val y.val=i::rest ∧
      Odd ((steps sched i).colBefore y.val).card ∧ Passage (steps sched) x.val y.val (i::rest) := by
  have start : (beginAt p q a b A B y).has x.val y.val := ⟨x.property,mem_singleton_self _⟩
  have chain := path.follow env rfl (env.start _) map (in_family _ _) start
  generalize eq : visits sched ids x.val y.val=w at chain
  cases chain with
  | finish end0 =>
    obtain ⟨m,odd,e⟩ := end0
    change B.card=m*({y.val} : Finset (ZMod N)).card at e
    rw [card_singleton,mul_one] at e
    have := env.two
    rw [Nat.odd_iff] at odd
    omega
  | visit i rest via more =>
    refine ⟨i,rest,rfl,?_,more⟩
    obtain ⟨m,odd,e⟩ := via.size
    change ((steps sched i).colBefore y.val).card=m*({y.val} : Finset (ZMod N)).card at e
    rw [e,card_singleton,mul_one]
    exact odd

end OrderFour.Process
