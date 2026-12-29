import OrderFour.Realize
import OrderFour.Synchronized
set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms
open scoped Classical
variable {p q u v d e : ℕ} [NeZero p] [NeZero q] {X : Type*}
variable {P : Plan X p} {Q : Plan X q} {s : Finset X}

def trace (P : Plan X p) (x : X) : ℕ → Trace p
  | 0 => []
  | i+1 => (P.seq x i,decide (i ∈ P.marks x))::trace P x i

omit [NeZero p] in
@[simp] theorem trace_length (P : Plan X p) (x : X) (i : ℕ) : (trace P x i).length=i := by
  induction i with
  | zero => rfl
  | succ i ih => simp [trace,ih]

omit [NeZero p] in
theorem trace_digits (P : Plan X p) (x : X) (i : ℕ) :
    digits (trace P x i) = prefixOf (P.seq x) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [trace,digits_cons,ih,prefixOf]

omit [NeZero p] in
theorem trace_mem (P : Plan X p) (x : X) (m : ℕ) {n : ℕ} (i : Fin n) :
    i ∈ chosen n (trace P x m) ↔ i.val<m ∧ i.val ∈ P.marks x := by
  induction m with
  | zero =>
    rw [chosen,mem_filter]
    constructor
    · rintro ⟨_,w,_,j,h⟩
      have := h.length_le
      simp [trace] at this
    · omega
  | succ m ih =>
    constructor
    · rw [chosen,mem_filter,trace]
      rintro ⟨_,w,len,j,sub⟩
      rcases List.suffix_cons_iff.mp sub with eq|le
      · obtain ⟨h,rfl⟩ := List.cons.inj eq
        rw [trace_length] at len
        have bit := (Prod.mk.inj h).2
        have mem : m ∈ P.marks x := of_decide_eq_true bit.symm
        rw [← len]
        exact ⟨by omega,mem⟩
      · obtain ⟨h,mem⟩ := ih.mp (mem_filter.mpr ⟨mem_univ _,w,len,j,le⟩)
        exact ⟨by omega,mem⟩
    · rintro ⟨le,mem⟩
      rw [trace]
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      by_cases eq : i.val=m
      · rw [eq] at mem
        rw [decide_eq_true mem]
        exact ⟨trace P x m,(trace_length P x m).trans eq.symm,_,List.suffix_rfl⟩
      · obtain ⟨w,len,j,sub⟩ := (mem_filter.mp (ih.mpr ⟨by omega,mem⟩)).2
        exact ⟨w,len,j,sub.trans (List.suffix_cons _ _)⟩

def Bounded (P : Plan X p) (n : ℕ) := ∀ x, ∀ i ∈ P.marks x, i<n

theorem Valid.exhausted (h : Valid P Q s d e u v) (hp : 2 ≤ p)
    (bound : Bounded Q e) : Ready P s d := by
  have ex : ExactOne P s d := by
    have eq : keep Q s e (fun _ => 0) = s := by
      apply filter_true_of_mem
      intro x _ i hi
      have f := mem_filter.mp hi
      exact ((bound x i f.1).not_ge f.2).elim
    have ho := (h.exact.fixRight (fun _ => 0))
    exact eq ▸ (show ExactOne P (keep Q s e (fun _ => 0)) d from ho)
  exact ex.dichotomy hp

variable [Fintype X]

omit [NeZero p] [NeZero q] in
theorem in_trace (P : Plan X p) (Q : Plan X q) (x : X) (i j : ℕ) :
    x ∈ current P Q (trace P x i) (trace Q x j) := by
  rw [current,memBucket]
  simp [Fits,trace_digits]

theorem reach_full {L R : ℕ} (hp : 2≤p) (hq : 2≤q) (cp : Nat.Coprime p q)
    (pl : Bounded P L) (qr : Bounded Q R) (x : X)
    (n i j : ℕ) (il : i ≤ L) (jr : j ≤ R) (sz : L+R ≤ n+i+j)
    (h : At P Q u v (trace P x i) (trace Q x j))
    (prev : Reach P.seq Q.seq u v 1 (trace P x i) (trace Q x j)) :
    Reach P.seq Q.seq u v 1 (trace P x L) (trace Q x R) := by
  induction n generalizing i j with
  | zero =>
    have hi : i=L := by omega
    have hj : j=R := by omega
    rwa [hi,hj] at prev
  | succ n ih =>
    let S := current P Q (trace P x i) (trace Q x j)
    have val : Valid P Q S i j (u-weight (trace P x i)) (v-weight (trace Q x j)) := by
      simpa only [trace_length,S] using h.valid
    have goL (s : i < L) (ready : Ready P S i) :
        Reach P.seq Q.seq u v 1 (trace P x L) (trace Q x R) := by
      have r := h.read prev hp hq cp (by simpa only [trace_length] using ready)
        (in_trace P Q x i j)
      simp only [trace_length] at r
      exact ih (i+1) j s jr (by omega) r.1 r.2.1
    have goR (s : j < R) (ready : Ready Q S j) :
        Reach P.seq Q.seq u v 1 (trace P x L) (trace Q x R) := by
      have r := h.swap.read prev.swap hq hp cp.symm
        (by rw [trace_length,current,bucket_swap]; exact ready)
        (in_trace Q P x j i)
      simp only [trace_length] at r
      exact ih i (j+1) il s (by omega) r.1.swap r.2.1.swap
    by_cases e : i=L
    · by_cases f : j=R
      · rwa [e,f] at prev
      · exact goR (by omega) (val.swap.exhausted hq (e.symm ▸ pl))
    by_cases f : j=R
    · exact goL (by omega) (val.exhausted hp (f.symm ▸ qr))
    have ready := val.ready hp hq (l:=digits (trace P x i)) (r:=digits (trace Q x j))
      (by intro y hy; have g := (current_fits hy).1; simpa [Fits] using Eq.symm g)
      (by intro y hy; have g := (current_fits hy).2; simpa [Fits] using Eq.symm g)
    exact ready.elim (goL (by omega)) (goR (by omega))

theorem Valid.finish {L R : ℕ} (hp : 2≤p) (hq : 2≤q) (cp : Nat.Coprime p q)
    (pl : Bounded P L) (qr : Bounded Q R)
    (valid : Valid P Q univ 0 0 u v) (x : X) :
    Reach P.seq Q.seq u v 1 (trace P x L) (trace Q x R) := by
  have g : At P Q u v [] [] := by
    refine ⟨Nat.zero_le _,Nat.zero_le _,?_⟩
    rw [current,show digits ([] : Trace p)=[] from rfl,show digits ([] : Trace q)=[] from rfl,
      root_bucket]
    exact valid
  exact reach_full hp hq cp pl qr x (L+R) 0 0 (by omega) (by omega) (by omega) g
    (.root (g.produce hp hq cp))

end OrderFour.Selections
