import OrderFour.Join


set_option autoImplicit false
noncomputable section
namespace OrderFour.Selections
open Finset Histories Atoms Tiling Filtering
open scoped Classical
variable {p q a b u v : ℕ} [NeZero p] [NeZero q] {A B : Finset (Cyclic p q a b)}
variable {h : Primes p q} {f : ↥A → ↥B → Bool}
variable {l : ↥A → ↥B → Finset (Fin a)} {r : ↥A → ↥B → Finset (Fin b)}

/-- Two cells in the same retained block go through a common last
binary rectangle. Its depth is complementary to the depth of the
first split read from the other end. The prefix statement here is
the only property of that geometry needed in this direction. -/
def Last {e : Bool} {f' l' r'} (_s : Single h e u v A B f l r) (t : Single h e u v B A f' l' r') :=
  ∀ (c : Perms p) (d : Perms q) (j : ↥B) (x z : ↥A), x ≠ z →
    j.val ∈ Live h A B l r c d x.val → j.val ∈ Live h A B l r c d z.val →
    prefixOf (lettersP h x.val) (a-t.nl j x) = prefixOf (lettersP h z.val) (a-t.nl j x) ∧
    prefixOf (lettersQ h x.val) (b-t.nr j x) = prefixOf (lettersQ h z.val) (b-t.nr j x)

omit [NeZero p] in
theorem depth_test {m n k : ℕ} {X : Type*} (P : Plan X p) (x z : X)
    (h1 : prefixOf (P.seq x) (k-m)=prefixOf (P.seq z) (k-m))
    (h2 : prefixOf (P.seq z) (k-n)=prefixOf (P.seq x) (k-n)) :
    Depth P x z k m n := by
  intro i _ ne
  rw [Fin.val_rev]
  have a : k-m ≤ i.val := le_of_not_gt fun t => ne (prefix_agree h1 t)
  have b : k-n ≤ i.val := le_of_not_gt fun t => ne (prefix_agree h2 t).symm
  omega

theorem Last.overlap {f' l' r'} {s : Single h false u v A B f l r}
    {t : Single h false u v B A f' l' r'}
    (last : Last s t) (sp : Spectral A B)
    (s' : Single h true u v A B f l r) (t' : Single h true u v B A f' l' r') :
    Overlap (s.join sp s') (t.join sp.symm t') := by
  intro j x z ne pass
  obtain ⟨l0,p1,p2⟩ := Plan.common pass.1
  obtain ⟨r0,q1,q2⟩ := Plan.common pass.2
  have hx := (Live.pass (l:=l) (r:=r) h l0 r0 j x).mpr ⟨p1,q1⟩
  have hz := (Live.pass (l:=l) (r:=r) h l0 r0 j z).mpr ⟨p2,q2⟩
  have a1 := last _ _ j x z ne hx hz
  have a2 := last _ _ j z x ne.symm hz hx
  exact ⟨depth_test _ _ _ a1.1 a2.1,depth_test _ _ _ a1.2 a2.2⟩

theorem Oriented.combine (sp : Spectral A B)
    (c : Oriented h false u v A B f) (d : Oriented h true u v A B f)
    (lr : Last c.rows c.cols) (rl : Last c.cols c.rows) :
    Nonempty (Filters h A B) := by
  obtain ⟨le,re⟩ := c.same sp d
  have rows := d.rows
  have cols := d.cols
  rw [← le,← re] at rows cols
  exact ⟨⟨u,v,f,c.l,c.r,c.rows.join sp rows,c.cols.join sp.symm cols,
    lr.overlap sp rows cols,rl.overlap sp.symm cols rows⟩⟩

/-- Two independently filtered systems. The only common labels
are the type mask and the two counts of selected digits. -/
structure Twin (h : Primes p q) (A B : Finset (Cyclic p q a b)) where
  u : ℕ
  v : ℕ
  polar : ↥A → ↥B → Bool
  first : Oriented h false u v A B polar
  second : Oriented h true u v A B polar
  forward : Last first.rows first.cols
  backward : Last first.cols first.rows

theorem Twin.filters (sp : Spectral A B) (data : Twin h A B) : Nonempty (Filters h A B) :=
  data.first.combine sp data.second data.forward data.backward

end OrderFour.Selections
