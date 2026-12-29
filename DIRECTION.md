# Reading the direction directly from signed rectangle covers

This is the argument implemented by [DirectMask](OrderFour/DirectMask.lean) and [TwoSigns](OrderFour/TwoSigns.lean). It replaces the construction of global projections in the direction comparison. The input is a pair of signed rectangle covers for each sign matrix. The covers are supplied by [CompleteDiagram](OrderFour/CompleteDiagram.lean) and [Paper.assemble](OrderFour/Paper.lean).

## Local calculation

Write $F$ for one of the two unnormalised matrices of order $m=2k$ with $k$ odd. Use $I,E$ for the diagonal indicators of the original low and high row digits. Write $J,C$ for the corresponding column indicators. These are zero-one indicators throughout. Set $N=FJF^*$. The entries are algebraic integers. The operation $*$ is always performed in characteristic zero.

For a high binary change on $D\times W$, let $T$ be the part of $W$ with low digit one. Both $D\times T$ and $D\times(W\setminus T)$ are saturated. For a fixed row $x$, let $R$ be the row half agreeing with the high-digit-one test on the low-digit class of $x$. The rectangle $R\times W$ is saturated as well. These are the inputs of [Panel](OrderFour/Panel.lean). Write $H_D$ for $F$ masked to $D\times W$.

In the entry $(x,y)$ of $NEH_D$ one may replace the indicator of the high digit on $D$ by the indicator of $R$. Indeed $N_{xz}=0$ for different low row digits by separate orthogonality. For $y\in W$ the remaining expression is

$$
\sum_{w:\,J_{ww}=1} F_{xw}
     \sum_{z\in R} F_{zy}\overline{F_{zw}}.
$$

Saturation of $R\times W$ kills terms outside $W$. Interchanging the two sums now gives zero if $x\notin D$, by saturation of $D\times T$. If $x\in D$, fix $w_0\in T$ and $z_0\in R$. Rank one on these two rectangles gives

$$
|R||T|\,F_{xw_0} F_{z_0 y}\overline{F_{z_0w_0}}.
$$

The last three factors multiply to $\pm F_{xy}$ because the odd part separates on the whole rectangle. The multiplier $|R||T|=k$ is odd. For $y\notin W$ both sides vanish. Reduction modulo two gives $NEH_D=H_D$.

The implementation uses the quotient by two of the ring of algebraic integers with odd denominators. The quotient is nonzero. Otherwise an algebraic integer would equal half an odd rational integer. Every signed entry is a unit before reduction and remains nonzero afterwards. No conjugation operation on this quotient is needed. See [OddRing](OrderFour/OddRing.lean), [LocalProjection](OrderFour/LocalProjection.lean) and [ReducedKernel](OrderFour/ReducedKernel.lean).

## Transpose and cancellation

Let $H,L$ be the complementary masks of $F$, including the entries of $F$ on the indicated cells. Thus $H+L=F$. Sum the local computation using the signed multiplicities of the high rectangles and repeat for the transpose using the low rectangles. In the quotient this gives

$$
H=NEH,\qquad L=LCF^*IF .
$$

The two identities use the same original high-digit test, since the row half can be chosen separately on the low-digit class of each output row. Orthogonality also gives $F^*F=0$ in the quotient. As $I$ commutes with $N$,

$$
LJF^*=LCF^*IN=LCF^*NI=0.
$$

To transfer this cancellation we first work in characteristic zero. $F^*L$ commutes with $J$ because $F^*H$ has no entries across distinct low column digits. Similarly $LF^*$ commutes with $E$. For rows with different low digits use the transposed cover. For rows with equal low digits and different high digits use the high cover and $LF^*=m\,1-HF^*$. The block zeros in both arguments follow from saturation. Using $F^*F=FF^*=m\,1$ gives

$$
m\,NEL = FJF^*E(LF^*)F
       = FJ(F^*L)F^*EF
       = m\,LJF^*EF.
$$

Cancel $m$ before reduction. After reduction $NEL=LJF^*EF=0$, so $H=NEF$. The right side is unchanged by the shear. Since every reduced entry of $F$ is nonzero, the two high masks are equal cell by cell. The checker for this step is `OrderFour.Direct.same_type`. For the transfer see [ZeroBlocks](OrderFour/ZeroBlocks.lean) and [BlockCommute](OrderFour/BlockCommute.lean).

## Returning to the physical digits

[Single](OrderFour/Single.lean) works with each sign matrix's own permutations, paths, half labels and odd positions. The common direction allows the splice in [Hybrid](OrderFour/Hybrid.lean). The comparison first fixes the low part, then the transpose fixes the high part. The proof in [Join](OrderFour/Join.lean) consequently supplies the same live supports to both runs. [LastGate](OrderFour/LastGate.lean) derives the reverse depth inequalities from complementary prefixes at a shared last gate. The two sets of odd digit counts also coincide by unique factorization.
