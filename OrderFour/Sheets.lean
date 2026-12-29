import OrderFour.Lookback
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {P : Plan (↥A) p} {Q : Plan (↥A) q}

variable {y : ↥B} {t : ↥A → Bool}

variable {h : Primes p q}

theorem seq_mod (x z : ZMod (p^a)) (i : ℕ)
    (eq : prefixOf (seq x) i = prefixOf (seq z) i) :
    x.val ≡ z.val [MOD p^i] := by
  induction i with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ i ih =>
    obtain ⟨d,e⟩ := List.cons.inj eq
    have val : x.val / p^i%p=z.val/p^i%p := congrArg Fin.val d
    have g := ih e
    unfold Nat.ModEq at g ⊢
    rw [pow_succ,Nat.mod_mul,Nat.mod_mul,g,val]

theorem digit_clash {X : Type*} (c : X → ZMod (p^a)) (L : X → Finset (Fin a)) {x z : X}
    (h : (finite (fun i => seq (c i)) L).clash 0 x z) :
    Digits.Hit (L x ∩ L z) (c x) (c z) := by
  obtain ⟨d,l,r,e,ne⟩ := h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp l).1
  obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_filter.mp r).1
  have ji : j=i := Fin.ext eq
  subst j
  exact ⟨⟨i,mem_inter.mpr ⟨hi,hj⟩⟩,seq_mod _ _ _ e,fun w => ne (Fin.ext w)⟩

abbrev PlanL (h : Primes p q) (A : Finset (Cyclic p q a b)) (l : ↥A → Finset (Fin a)) :=
  planarP (fun x => x.val) h l

abbrev PlanR (h : Primes p q) (A : Finset (Cyclic p q a b)) (r : ↥A → Finset (Fin b)) :=
  planarQ (fun x => x.val) h r

/-- One orientation of the common filter. Lengths refer only to the
initial part before the first binary operation. -/
structure Sheet (h : Primes p q) (u v : ℕ) (A B : Finset (Cyclic p q a b))
    (t : ↥A → ↥B → Bool) (l : ↥A → ↥B → Finset (Fin a)) (r : ↥A → ↥B → Finset (Fin b)) where
  nl : ↥A → ↥B → ℕ
  nr : ↥A → ↥B → ℕ
  test : ∀ j, Trials B j (PlanL h A (fun x => l x j)) (PlanR h A (fun x => r x j))
    (fun x => t x j)
  cl : ∀ i j, (l i j).card=u
  cr : ∀ i j, (r i j).card=v
  route : ∀ i j, let c := PlanL h A (fun x => l x j)
                 let d := PlanR h A (fun x => r x j)
                 Walk c d (trace c i (nl i j)) (trace d i (nr i j))
  first : ∀ i j z, let c := PlanL h A (fun x => l x j)
                   let d := PlanR h A (fun x => r x j)
                   z ∈ current c d (trace c i (nl i j)) (trace d i (nr i j)) →
                    nl z j=nl i j ∧ nr z j=nr i j ∧ t z j=t i j

variable {f : ↥A → ↥B → Bool} {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}
variable (s : Sheet h u v A B f l r)

theorem Sheet.path (sp : Spectral A B) (i : ↥A) (j : ↥B) :
    let c := PlanL h A (fun x => l x j)
    let d := PlanR h A (fun x => r x j)
    Reach c.seq d.seq u v 2 (trace c i (s.nl i j)) (trace d i (s.nr i j)) := by
  obtain ⟨hp,hq,_,_⟩ := Primes_bounds h
  have good := (s.test j).valid h sp
    (u:=u) (v:=v) (fun x => (finite_count _ _ _).trans (s.cl x j))
    (fun x => (finite_count _ _ _).trans (s.cr x j))
  exact ((s.route i j).reachable hp (by omega) h.pq good).2

include s in
theorem Sheet.pass (j : ↥B) (x z : ↥A) (ne : x ≠ z) :
    Passes h A B x.val z.val j.val (f x j) (l x j ∩ l z j) (r x j ∩ r z j) := by
  by_cases d : (PlanL h A (fun i => l i j)).clash 0 x z
  · exact Or.inl (digit_clash (fun i : ↥A => (h.coords a b i.val).1.2) (fun i => l i j) d)
  by_cases e : (PlanR h A (fun i => r i j)).clash 0 x z
  · exact Or.inr (Or.inl (digit_clash (fun i : ↥A => (h.coords a b i.val).2) (fun i => r i j) e))
  exact Or.inr (Or.inr ((s.test j).gate ne ⟨d,e⟩))

include s in
theorem Sheet.opening (sp : Spectral A B) (j : ↥B)
    (skip : ∀ x z : ↥A, x ≠ z →
      PassTogether (PlanL h A (fun i => l i j)) (PlanR h A (fun i => r i j)) x z →
      Refuses (PlanL h A (fun i => l i j)) 0 x z ∧ Refuses (PlanR h A (fun i => r i j)) 0 x z) :
    Nonempty (Opening (PlanL h A (fun i => l i j)) (PlanR h A (fun i => r i j))
      u v (fun x => f x j) (fun x => bit x.val)) := by
  let c := PlanL h A (fun i => l i j)
  let d := PlanR h A (fun i => r i j)
  have g := (s.test j).opening_data h sp (u:=u) (v:=v)
    (fun x => (finite_count _ _ _).trans (s.cl x j))
    (fun x => (finite_count _ _ _).trans (s.cr x j)) skip
  refine ⟨⟨_,g,(fun i => trace c i (s.nl i j)),(fun i => trace d i (s.nr i j)),?_,?_,?_,?_⟩⟩
  · exact fun i => s.route i j
  · exact fun i => in_trace _ _ _ _ _
  · intro i z he
    obtain ⟨el,er,t⟩ := s.first i j z he
    have l0 := s.path sp i j
    have l1 := s.path sp z j
    have hx := current_fits he
    have hl := hx.1
    have hr := hx.2
    simp only [Fits,digits_length,trace_length,← trace_digits] at hl hr
    have m := readings c.seq d.seq u v 2 h.left.two_le (Primes_bounds h).2.1
      (by decide) le_rfl h.pq
    dsimp only at l1
    rw [el,er] at l1
    obtain ⟨e1,e2⟩ := same_history m l0 l1 hl hr
    exact ⟨by rw [el];exact e1.symm,by rw [er];exact e2.symm,t⟩
  · intro x ht
    change f x j = false at ht
    simp [halves,groupBit,ht]

end OrderFour.Selections
