# Twenty-four upper bounds for binary constant-dimension codes

KΛRMA Research · v1.0.2

A binary constant-dimension code consists of distinct $k$-dimensional subspaces of $\mathbb F_2^n$. Its minimum distance is at least $d$ if each pair of distinct words $U,V$ satisfies $2k-2\dim(U\cap V)\ge d$. Write $A_2(n,d;k)$ for the maximum cardinality. We give a proof of each upper bound $B$ below. Each bound holds for every code with these parameters, whether or not the code carries a group structure.

The first row lowers the upper bound of $4977$ in Table 7.1 of [Ku] to $4974$. Its proof combines a count of uncovered lines with a cubic character moment. Six other starting rows use a conditional second moment. The seven starting rows go below the improved Johnson bound of Kiermaier and Kurz ([KK], Theorem 4.45 in [Ku]), which gives the entries of [Ku] in these cells. Applying the same bound to the new values through point sections lowers seventeen more rows. Together these lower 24 upper bounds in Table 7.1 of [Ku] (arXiv:2112.11766v4, posted 21 December 2026, checked 26 December 2026). Whether the new bounds are attained is open.

Table 1. Each row asserts $A_2(n,d;k)\le B$. Here $a$ bounds the number of words through a point and $D$ is the total deficit at size $B+1$. C and M denote the cubic and conditional arguments. S and L denote point counting and the divisible length test.

| n | d | k | B | a | D | Method |
|---:|---:|---:|---:|---:|---:|:---:|
| 10 | 6 | 4 | 4974 | 73 | 54 | C |
| 11 | 4 | 3 | 99716 | 341 | 8 | M |
| 11 | 6 | 5 | 328442 | 4974 | 45 | L |
| 12 | 4 | 4 | 27222468 | 99716 | -15 | S |
| 12 | 6 | 6 | 21348730 | 328442 | -63 | S |
| 13 | 4 | 5 | 7192878560 | 27222468 | -3 | S |
| 13 | 8 | 5 | 72127 | 273 | 175 | M |
| 14 | 4 | 6 | 1870490943624 | 7192878560 | 105 | L |
| 14 | 8 | 6 | 18756451 | 72127 | 165 | L |
| 15 | 4 | 7 | 482601391730136 | 1870490943624 | 209 | L |
| 15 | 8 | 7 | 4839312043 | 18756451 | 329 | L |
| 16 | 4 | 8 | 124028557674644952 | 482601391730136 | -255 | S |
| 16 | 8 | 8 | 1243703195051 | 4839312043 | -255 | S |
| 16 | 10 | 6 | 1099523 | 1057 | 483 | M |
| 17 | 4 | 3 | 409035140 | 21845 | 8 | M |
| 17 | 8 | 5 | 18472549 | 4369 | 149 | M |
| 17 | 10 | 7 | 1134768337 | 1099523 | 207 | L |
| 18 | 4 | 4 | 7148379913668 | 409035140 | -15 | S |
| 18 | 8 | 6 | 76864276389 | 18472549 | -63 | S |
| 18 | 10 | 8 | 1166555200649 | 1134768337 | 441 | L |
| 19 | 4 | 5 | 120896859993459828 | 7148379913668 | 17 | L |
| 19 | 8 | 7 | 317314495079993 | 76864276389 | 405 | L |
| 19 | 10 | 9 | 1196887918752761 | 1166555200649 | 881 | L |
| 19 | 12 | 7 | 17177612 | 4161 | 1356 | M |

## Point sections and deficits

Put $v_j=2^j-1$. To refute a larger code, retain exactly $B+1$ words. Points are nonzero vectors. For a point $p$, let $r_p$ count words through it. In rows C and M the intersection of two words has dimension at most one. The $v_k-1$ other points in each word through $p$ are disjoint across these words, so $r_p\le a=(v_n-1)/(v_k-1)$.

In S and L, intersect all words through $p$ with a hyperplane avoiding $p$. Each word and each pairwise intersection loses one dimension, by pairing vectors $x$ and $x+p$. Distance is preserved, so the earlier row at $(n-1,d;k-1)$ gives $a$. Define $\delta_p=a-r_p$. Counting incidences gives
$$D=\sum_p\delta_p=v_n a-v_k(B+1).$$
A negative value rules out the code immediately. This proves the seven S rows.

For C and M call a line uncovered if no word contains it. Exactly $(v_k-1)\delta_p$ points $q\ne p$ lie with $p$ on such lines. Each has positive deficit, since it too has an uncovered line. Thus $v_k\delta_p\le D$.

## The cubic obstruction

Extend the deficit by $\delta_0=0$. For a uniform binary character $\chi$ write $F=\sum_p\delta_p\chi(p)$ and $Q=\sum_p\delta_p^2$. Orthogonality gives mean zero and second moment $Q$. The third moment is
$$T=\sum_{p,q}\delta_p\delta_q\delta_{p+q}.$$
Each nonzero linear form is negative in character notation on $2^{n-1}$ ambient points and on either zero or $2^{k-1}$ points of each word. Hence $F\equiv D\pmod{2^k}$, also for the trivial character.

For $(10,6;4)$ the mass is $54$ and each deficit is at most three, so $54\le Q\le162$. On an uncovered line the three positive integers satisfy $xyz\ge x+y+z-2$. Summing over ordered pairs there and ignoring nonnegative contributions elsewhere gives $T\ge14(3Q-108)$. But $F\le54$ and $F=54-16j$ with integral $j$. The product $(54-F)(6-F)(-10-F)$ is nonnegative. Averaging yields $T\le50Q-3240$. Together these require $Q\ge216$, impossible.

In the linear certificate take $L=7Q-252$, a lower bound for $T/6$. The rows $Q\le162$, $7Q-L\le252$ and $-25Q+3L\le-1620$ with weights $4,3,1$ give $0\le-216$.

## Conditioning on a point

Take $p$ of maximum deficit $m$ and set $u=(v_k-1)m$. Let $s$ be the support size and $e$ the sum of $\delta_q-1$ over the $u$ points on uncovered lines through $p$, excluding $p$. Sum $\delta_q^2+m\le(m+1)\delta_q$ on the support. Then split the mass into $u+e$ on those $u$ points and at most $m(s-u)$ on the rest. This gives
$$Q+ms\le(m+1)D,\qquad ms+e\ge D+(m-1)u.$$
Put $t=(D+m)\bmod 2^k$. Under the weight $1-\chi(p)$, which has mean one, $F+m$ has mean zero and second moment $Q-m^2-\sum_q\delta_q\delta_{p+q}$. Its values belong to $t+2^k\mathbb Z$. Averaging $(F+m-t)(F+m-t+2^k)\ge0$ gives a lower bound $t(2^k-t)$ for this second moment.

On the uncovered pairs use $xy\ge x+y-1$, giving $\sum_q\delta_q\delta_{p+q}\ge u+2e$. Combining the bounds yields
$$0\le e\le m(D-v_km)-t(2^k-t).$$
In every M row the right side is negative for each integer $1\le m\le\lfloor D/v_k\rfloor$. The certificate list covers this entire interval.

## Divisible length test

For L start with $r=2^{k-1}$. Every character sum is congruent to $D$ modulo $2r$. When $D>0$, some character has negative sum since the average is zero and the trivial sum is positive. Restrict to its positive half. The new mass $H=(D+F)/2$ is nonnegative, strictly below $D/2$ and congruent to $D$ modulo $r$. The restricted sums are half the sum of two character sums, so the divisor $r$ halves. This is the descent behind the length test, the divisibility argument of [KK].

For example $D=45,r=16$ forces $H=13$. The next mass must be $5$ modulo $8$ and below $13/2$, hence $5$. It must then drop to $1$ modulo $4$ and below $5/2$, hence $1$. No nonnegative integer below $1/2$ is odd. The verifier enumerates every admissible mass at each step. The formal derivation uses recursive lower bounds in the required residue classes.

## Formal verification

The Boolean cube supplies points, addition and characters. Adjoining zero to a closed indicator of weight $v_k$ gives a subspace of dimension $k$. Counting common nonzero points gives precisely the distance test. Each conclusion quantifies over lists satisfying that test. All 24 theorems are proved in Lean 4.35.0 with empty axiom lists. The four modules were built twice in dependency order, and both builds passed leanchecker. nanoda accepted an export of the theorems with their dependencies, 1,828 declarations in total, with no axioms permitted. The integer replay independently checks the finite contradictions and their links to the statements.

## References

- [KK] M. Kiermaier and S. Kurz. On the lengths of divisible codes. arXiv:1707.00650, 2017.
- [Ku] S. Kurz. Constructions and bounds for subspace codes. arXiv:2112.11766v4, 2026.
