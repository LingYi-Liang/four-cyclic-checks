import OrderFour.RankSplit
set_option autoImplicit false
noncomputable section
namespace OrderFour.Advance
open Rect History Finset Selections Atoms Histories
open scoped Classical
variable {N M p q a b : ℕ} [NeZero N] {e : Bool}
variable {A B D W R T : Finset (ZMod N)} {x y z w : ZMod N}

open Changes
variable {V U S : Finset (ZMod N)} {F : ZMod N → ZMod N → ℂ}

/-- Two disjoint whole waves at a common complementary label
automatically admit the binary split. -/
theorem preliminary (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (v : Saturated A B (twisted (shearPhase e)) D V)
    (w : Saturated A B (twisted (shearPhase e)) D W)
    (dis : Disjoint V W)
    (ann : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ V ∪ W, ∀ w ∈ V ∪ W,
      (↑M : ZMod N) ∣ (x-z)*(y-w)) :
    ∃ r t, Switch M A B e D (V ∪ W) r t ∧ half (V ∪ W) t false=V ∧
      half (V ∪ W) t true=W := by
  have flat := Pairing.signed sp eq e
  obtain ⟨y,hy⟩ := v.nt
  obtain ⟨z,hz⟩ := w.nt
  have signs := sign_on_prefix eq odd e v.nr (u:=y) (v:=z)
    (fun x hx u hu => ann _ hx _ hu _ (mem_union_left _ hy) _ (mem_union_right _ hz))
  obtain ⟨r,rank⟩ := divide_rows flat v.rank w.rank hy hz signs
  let t := fun x => decide (x ∉ V)
  have l : half (V ∪ W) t false=V := by ext x; simp [half,t]
  have k : half (V ∪ W) t true=W := by
    ext x
    simp only [t,half,mem_filter,mem_union,decide_eq_true_eq]
    exact ⟨fun h => h.1.resolve_left h.2,fun m => ⟨Or.inr m,fun a => disjoint_left.mp dis a m⟩⟩
  have total : (V ∪ W).card*D.card=2*A.card := by
    rw [mul_comm,card_union_of_disjoint dis,mul_add,v.size,w.size,two_mul,sp.2.1]
  have ne : false≠true := by decide
  have both := complete_two flat.col v.rows (union_subset v.cols w.cols) sp.1 total
    (halves_union (t:=r) ne) (halves_disjoint ne) (rank false).reverse (rank true).reverse
  refine ⟨r,t,⟨ann,?_,?_⟩,l,k⟩
  · intro i
    cases i
    · exact both.1.reverse flat.reverse
    · exact both.2.reverse flat.reverse
  · intro i
    cases i
    · rw [l];exact v
    · rw [k];exact w

theorem complete_label {r t : ZMod N → Bool}
    (sp : Spectral A B) (eq : N=4*M) (odd : Odd M) (two : B.card%4=2)
    (g : Switch M A B e D T r t)
    (hy : y ∈ B) (hz : z ∈ T)
    (ann : ∀ x ∈ D, ∀ u ∈ D, (↑M : ZMod N) ∣ (x-u)*(y-z)) :
    y ∈ T := by
  by_contra no
  have o := (Nat.odd_mul.mp (g.odd two false false)).1
  have zero := (g.rows false).outside (deformed sp eq e) hz hy no
  have even := sign_even (sign_on_prefix eq odd e (g.rows false).nr
    (u:=y) (v:=z) (fun x hx u hu => ann x (mem_filter.mp hx).1 u (mem_filter.mp hu).1)) zero
  rw [Nat.odd_iff] at o
  omega

theorem preliminary_program {α : ZMod N → Atoms.Stream p} {β : ZMod N → Atoms.Stream q}
    {H : ZMod N → ZMod N → Finset (Fin a)} {G : ZMod N → ZMod N → Finset (Fin b)}
    (sp : Spectral A B) (eq : N=4*M) (odd : Odd M)
    (v : Saturated A B (twisted (shearPhase e)) D V)
    (w : Saturated A B (twisted (shearPhase e)) D W)
    (dis : Disjoint V W)
    (ann : ∀ x ∈ D, ∀ z ∈ D, ∀ y ∈ V ∪ W, ∀ w ∈ V ∪ W,
      (↑M : ZMod N) ∣ (x-z)*(y-w))
    (fp : Frozen α D (V ∪ W) H) (fq : Frozen β D (V ∪ W) G) (u k : ℕ) :
    ∃ r t, Switch M A B e D (V ∪ W) r t ∧
      Program M A B e α β {box D D V H G u k,box D D W H G u k}
        (onRows D (V ∪ W) r H G u k) := by
  obtain ⟨r,t,gate,l,m⟩ := preliminary sp eq odd v w dis ann
  refine ⟨r,t,gate,?_⟩
  have step := Program.binary (u:=u) (v:=k) gate fp fq
  rwa [onCols,l,m] at step

end OrderFour.Advance
