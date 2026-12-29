# Direct proof for $m<2q$

This note describes a separate proof of the entire conclusion of the preprint in this range. Its purpose is to make the Lean proof easy to audit. It makes no priority claim. Number physical digits from zero in the code, starting with the least significant digit.

## Entry points

Use [BelowTwice.lean](OrderFour/BelowTwice.lean) and [Endpoint.lean](OrderFour/Endpoint.lean). The hypotheses of `Small.below_twice` are the stated primes and exponents, an actual Fourier spectral pair, $m=2\bmod 4$ and $m<2q$. There is no hypothesis that $m$ divides the order. The other two entry points work with a fixed spectrum before the partner is quantified, and with the bounded measurable set and periodic orthogonal frequencies on the line.

## From cancellation to a full digit

Write $N=4p^a q^b$ and $t_r=N/r$ in the cyclic group. For a row difference $d$, let $f(x)$ count the columns $y$ with $yd=x$. Put $D(x)=f(x)-f(x+t_2)$. The character equation gives an additive table

$$
D(x+i t_p+j t_q)=u(i)+v(j)
$$

for every translate. This follows from the three finite differences in [Arithmetic](OrderFour/Arithmetic.lean) and [Orbit](OrderFour/Orbit.lean).

A **cycle** of length $q$ means actual occurrences of all the values $x+j t_q$. A **full digit** on an axis only asks that all children of some parent occur in that projection. The former condition implies the latter. The two conditions are used separately.

- If the binary component gives no zero, then $D$ is nonzero somewhere. If one of the two odd axes has no full digit at the corresponding order, all the tables have an empty slice perpendicular to that axis. Additivity forces constancy along the other axis. Thus at least one odd axis has a full digit. See [SignedProjection](OrderFour/SignedProjection.lean) and [OmitAxis](OrderFour/OmitAxis.lean).
- More precisely, if the $p$ digit is absent in this sense, $D$ is constant in the $q$ direction. At a positive value this gives an actual $q$-cycle. For a negative value use the translate by $t_2$. Remove these $q$ columns, whose character sum is zero. The remainder is odd and has size below $q$. It cannot give a binary zero, and it cannot have a full $q$ digit. It must have a full $p$ digit, a contradiction. Thus a binary zero or a full $p$ digit is necessary whenever $m<2q$. See [Cycles](OrderFour/Cycles.lean), [ShortSums](OrderFour/ShortSums.lean) and [ResidualCycle](OrderFour/ResidualCycle.lean).

## When a full digit implies a zero

Let $s$ count the pure $p$ zeros of the column set. At any such level all children of every parent have equal cardinality. At an unselected level a single full parent would give at least $p^{s+1}$ columns. Indeed the selected levels below it force the corresponding multiple in every nonempty child, and the earlier selected levels multiply the size of the parent up to the root. This is [FullDigit](OrderFour/FullDigit.lean), stated there as `Small.Full.forced`.

Suppose each nonzero difference between rows of the same colour (their residue modulo four) gives a pure $p$ zero. Encode each row by its colour and the reflected $s$ digits. This is injective, so $m\le 4p^s$. The cyclotomic bound gives $p^s\mid m$. The congruence modulo four now forces $m=2p^s<p^{s+1}$. Thus every full $p$ digit supplies the required zero.

For a same-colour pair the table on the odd subgroup uses the ordinary nonnegative counts. Any variation in the $p$ direction forces a whole $q$-cycle by additivity. Without such a cycle there is a pure $p$ zero. If $m<p+q$, removing a cycle would leave an odd vanishing sum shorter than $p$, which is impossible. If $p\mid m$ and $m<2q$, the remaining nonempty sum would have size below $q$, so would give a pure $p$ zero. That would force $p\mid m-q$. These arguments prove the desired encoding in [BelowSum](OrderFour/BelowSum.lean) and [Divisible](OrderFour/Divisible.lean).

## Excluding the remaining interval

Suppose $p+q\le m<2q$ and $p\nmid m$. Work in either orientation. Call a difference of distinct same-colour points plain.

1. A plain $d$ must give a $q$-cycle on the other shore since a pure $p$ zero would force $p\mid m$. Remove it. Every remaining point belongs to a $p$-cycle in the remainder, by constancy along $t_p$. In particular the remainder is nonempty. See [Gap.long](OrderFour/Gap.lean).
2. Two $q$-cycles overlap in at least two points since $m$ is even and less than $2q$. Their difference multiplied by either defining difference has order $q$. The order of the $q$ component of a plain difference is therefore constant. A smaller primary order would kill the step. Each $q$-cycle contains two points of equal colour since $q>4$. Applying the same order comparison in reverse shows that no two distinct same-colour points have equal $q$ projection after multiplication by $d$. Thus every fibre of that projection has size at most four. A $p$-cycle lies in one fibre, forcing $p=3$. See [Heights](OrderFour/Heights.lean) and [OverlapCycles](OrderFour/OverlapCycles.lean).
3. Suppose plain $d,e$ have strictly increasing $p$ orders. A $p$-cycle for $d$ has constant $q$ projection also for $e$. It meets the chosen $q$-cycle for $e$ in at most one point. Two remaining points lie in $p$-cycles for $e$. Those cycles are disjoint since each is constant in the $p$ projection for $d$ and the two original points differ there. Both lie in the same $q$ fibre for $e$. This contradicts its size bound. See [CommonOrder](OrderFour/CommonOrder.lean).
4. The common $p$ order is nontrivial, so each colour class has at most $p$ points by projecting to one digit. The $p$ projection for $d$ is constant within a colour by the reverse common-order argument, using a same-colour pair from the $q$-cycle. The $p$-cycle therefore uses $p$ different colours, of which the $q$-cycle can use at most one. It has at most $5-p$ colours in total. Thus $q\le(5-p)p=6$. The sole prime possibility is $q=5$, and the interval from $8$ to $10$ excluding $10$ has no size congruent to two modulo four. See [ColourCapacity](OrderFour/ColourCapacity.lean) and [NoGap](OrderFour/NoGap.lean).

This proves the first-difference conclusion in both orientations. The general endpoint and fibre proofs finish the argument. The overlap estimate in step 2 fails at $m=2q$. The [general proof](OrderFour/MainTheorem.lean) uses the partition process and does not rely on this overlap estimate.
