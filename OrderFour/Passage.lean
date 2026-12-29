import OrderFour.Transit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Changes
open Rect Finset Filtering
open scoped Classical
variable {N M : ℕ} [NeZero N] {A B : Finset (ZMod N)} {e : Bool}
variable {c d : Change M A B e} {x y : ZMod N}

variable {n : ℕ} {s : Fin n → Change M A B e} {i j : Fin n} {l : List (Fin n)}

/-- Follow a cell between consecutive binary operations. The
endpoints of the intervening odd steps are the only data needed. -/
inductive Passage (s : Fin n → Change M A B e) (x y : ZMod N) :
    List (Fin n) → Prop
  | done (i : Fin n) (out : ∃ k, Odd k ∧ B.card=k*((s i).colAfter y).card) : Passage s x y [i]
  | more (i j : Fin n) (l : List (Fin n)) (via : Between x y (s i) (s j)) (rest : Passage s x y (j::l)) :
      Passage s x y (i::j::l)

theorem Passage.finish (sp : Spectral A B) (eq : N=4*M) (two : B.card%4=2)
    (out : ∃ k, Odd k ∧ B.card=k*(c.colAfter y).card) : c.split=true := by
  obtain ⟨k,odd,m⟩ := out
  by_contra! bad
  have even := odd.mul ((c.after_odd sp eq two y).mpr (by simpa using bad))
  rw [← m,Nat.odd_iff] at even
  omega

theorem Passage.alternating (sp : Spectral A B) (eq : N=4*M) (two : B.card%4=2)
    (path : Passage s x y (i::l)) (start : Odd ((s i).colBefore y).card) :
    Alternates (fun j => (s j).split) (i::l) := by
  have aux (k : ℕ) : ∀ (l : List (Fin n)), l.length=k → ∀ i,
      Passage s x y (i::l) → (s i).split=true →
      Alternates (fun j => (s j).split) (i::l) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro l he i pp init
      cases pp with
      | done i out => exact .last _ init
      | more i j l via tail =>
        have a : (s j).split=false := by rw [via.flip sp eq two,init];rfl
        cases tail with
        | done j out =>
          have b := Passage.finish (c:=s j) sp eq two out
          exact absurd b (by simp [a])
        | more j u rest via' step =>
          have b : (s u).split=true := by rw [via'.flip sp eq two,a];rfl
          exact .more i j (u::rest) init a
            (ih rest.length (by simp only [List.length_cons] at he;omega) rest rfl u step b)
  exact aux _ _ rfl i path (((s i).before_odd sp eq two y).mp start)


theorem Passage.nesting (sp : Spectral A B) (eq : N=4*M) (two : B.card%4=2)
    (path : Passage s x y l) (hit : ∀ j ∈ l, (s j).atCell x y) :
    List.IsChain (fun j k => Next (s j) (s k)) l := by
  induction path with
  | done => simp
  | more i j l via _ ih =>
    exact List.isChain_cons_cons.mpr ⟨via.next sp eq two (hit i (by simp))
      (hit j (by simp)),ih (fun k hk => hit k (List.mem_cons_of_mem _ hk))⟩

/-- All chronological operation numbers are retained, including
possible repetitions of the same geometric rectangle. -/
structure Routes (M : ℕ) (A B : Finset (ZMod N)) (e : Bool) where
  n : ℕ
  step : Fin n → Change M A B e
  first : ↥A → ↥B → Fin n
  path : ∀ x y, ∃ l : List (Fin n),
    (first x y::l).Nodup ∧
    (∀ j, j ∈ first x y::l ↔ (step j).atCell x.val y.val) ∧
    Odd ((step (first x y)).colBefore y.val).card ∧
    Passage step x.val y.val (first x y::l)

variable (r : Routes M A B e)

def Routes.polar (x : ↥A) (y : ↥B) := (r.step (r.first x y)).high

def Routes.ledger (sp : Spectral A B) (eq : N=4*M) (two : B.card%4=2) :
    Ledger M A B e r.polar where
  n := r.n
  step := r.step
  path := by
    intro x y
    obtain ⟨l,nd,mem,odd,path⟩ := r.path x y
    exact ⟨_,l,nd,mem,path.alternating sp eq two odd,
      path.nesting sp eq two (fun j hj => (mem j).mp hj),rfl⟩

theorem Routes.constant (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) (two : B.card%4=2)
    (x : ↥A) (y : ↥B) (j : Fin r.n) (hit : (r.step j).atCell x.val y.val) :
    (r.step j).high = r.polar x y := by
  obtain ⟨i,l,_,mem,_,chain,head⟩ := (r.ledger sp eq two).path x y
  exact (along (f:=fun j => (r.step j).high)
    (fun _ _ h => Next.same sp eq odd two h) chain j ((mem j).mpr hit)).trans head

end OrderFour.Changes
