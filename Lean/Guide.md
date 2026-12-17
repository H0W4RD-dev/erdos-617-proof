# A reading guide to the Lean proof of Erdős 617

The conjecture of Erdős and Gyárfás asks whether every coloring of the edges of $K_{r^2+1}$ with $r\ge 3$ colors has $r+1$ vertices missing some color. The answer proved here is **yes**. Start at [the final case split](Erdos617.lean#L30) and follow the branch for the range of interest. Each line link points to its own module.

| Values of $r$ in the case split | Theorem used | Line |
|---|---|---:|
| 3–16 | `Local617.through_sixteen` | [9,738](Erdos617/Graph.lean#L9738) |
| 17–23 | `Packet617.Cherry.seventeen` | [1,144](Erdos617/LastReduction.lean#L1144) |
| 24–34 | `Packet617.Tundra.allTwentyFour` | [12,196](Erdos617/SecondTables.lean#L12196) |
| 35–45 | `Packet617.Elm.thirtyFive` | [26,109](Erdos617/From35.lean#L26109) |
| 46–55 | `Packet617.Orchid.fortySix` | [3,952](Erdos617/From46.lean#L3952) |
| 56–69 | `Packet617.Yard.fiftySix` | [13,350](Erdos617/From56.lean#L13350) |
| 70–159 | `Packet617.Wall.seventy` | [10,664](Erdos617/From70.lean#L10664) |
| 160–999 | `Packet617.Launch.Initiate.oneSixty` | [3,766](Erdos617/From160.lean#L3766) |
| 1,000 and above | `Packet617.Upper.thousand` | [282](Erdos617/Large.lean#L282) |

The main theorem is `Erdos617.erdos_617`. Supporting declarations are inside the namespace `Bounty`, which is implicit in the names below.

## Why the graph reduction fits the requested type

The function `coloring` takes all unordered pairs, including equal pairs. The proof restricts it to pairs `e` with `¬e.IsDiag`. The witness only compares distinct vertices, so this restriction changes nothing in the conclusion. No condition is imposed on the original values at equal pairs.

Suppose that no witness exists. For each color form the graph of edges of that color. An independent set of size $r+1$ gives a witness, so every color graph has independence number at most $r$. In `Local617.choose_sparse`, the proof takes a graph $G$ with the fewest edges. Its average degree is at most $r$. The pivot argument also gives an $r$-clique in that graph.

The reduction `Local617.get_core` applies from $r=7$ onward. It uses the palette of all colors to reduce the problem to a set $X$ with an independence bound $a$ chosen minimally, subject to

$$
 |X|=ar+1,\qquad \alpha(G[X])\le a,\qquad
 2e(G[X])+ra\le r|X|+r^2.
$$

These three conditions are `Local617.Candidate`. The minimality and the other palette information appear in [`Local617.Core`](Erdos617/Graph.lean#L2623). The first range is settled by discrete arguments, including edge counts on smaller induced subgraphs and bounds for configurations around a minimum-degree vertex. For $r\ge17$, `Core.half17` gives $2a<r$, and `Core.three17` forces at least three missing edges in every $r$-set in the core.

Minimality means that no subset of the **original** vertex set satisfies the same three conditions with a smaller cap. In particular it is stronger than minimality among subsets of $X$. To see that there is an initial candidate with $a\le r-3$, follow the three reductions in [the construction of the core](Erdos617/Graph.lean#L2658).

For an example of how the bounds interact, suppose $2a\ge r$. Write $n=ar+1$ and $M=2e(G[X])$. In this case the lower bound used by [the half-size lemma](Erdos617/Replacement.lean#L1323) gives

$$
 4rn+8ra \le M+7n+(3r^2+5)a.
$$

Substitute $M\le rn+r^2-ra$ and cancel $3ar^2$. This yields $3r+(2r-5)a\le r^2+7$. The left side is at least $r^2+r/2$, which is impossible for $r\ge17$.

The next input is [the minimum-degree lemma](Erdos617/Replacement.lean#L1505). For a minimum-degree vertex $x$ let $Y$ be its closed neighborhood. It has $r+Z$ vertices for an integer $Z\ge1$, with $Z(Z+3)<r$, $Za<r$ and $Z+3\le a$. Every $r$-subset of $X$ has at least $\max(3,Z)$ missing edges. In the initial weighted graph put $z=Z/r$. In particular $z^2<1/r$, which explains the upper bound $0.032$ on $z$ that is used for $r\ge1000$.

## A deletion that keeps some of the deleted weight

For the later ranges the proof turns $G[X]$ into a symmetric relation that includes every diagonal pair. Write $i\sim j$ for this relation, and put

$$
 \delta=1/r,\qquad Q(v)=\sum_{i,j\in X,\ i\sim j}v_i v_j,\qquad
 m=\sum_{i\in X}w_i.
$$

The sum uses **ordered** pairs. The initial weights are $w_i=\delta$ and the initial lengths are $\ell_i=1$. Two quantities used to track the induction are

$$
 A=Q(w)-2m+a,\qquad T=\sum_{i\in X}w_i(\ell_i-1).
$$

At the start, $m=a+\delta$, $T=0$ and $A\le1-\delta+\delta^2$. The last bound follows by substituting $Q(w)=\delta^2(2e(G[X])+|X|)$ in the core inequality. Lean proves these facts in `Packet617.initial`. One more inequality is crucial. The field `Pal` in [`System`](Erdos617/Weights.lean#L765) gives, for every nonnegative vector $v$,

$$
 Q(v)\le (1-\delta)\sum_{i\in X}v_i^2/w_i+
           \delta\left(\sum_{i\in X}\ell_i v_i\right)^2 .
$$

Here is the derivation at the initial weights. For any one of the color graphs $H$ write $Q_H$ for the quadratic form with its diagonal included and $s=\sum_i v_i$. [The weighted independence bound](Erdos617/Weights.lean#L865) gives $Q_H(v)\ge s^2/r$. One can move all of the weight on two adjacent vertices to the endpoint with the smaller sum of neighboring weights. The diagonal is essential. Together with the edge, it makes the contribution on these two vertices the square of their combined weight, so the move cannot increase $Q_H$. Repeat until the support is independent. Its size is at most $r$, and Cauchy–Schwarz finishes the bound.

Now sum $Q_H(v)$ over the $r$ color graphs. Each off-diagonal pair is counted once and each diagonal pair is counted $r$ times. Subtract the lower bounds for the colors other than the one defining $G$. [The resulting inequality](Erdos617/Weights.lean#L949) is

$$
 Q_G(v) \le s^2 + (r-1)\sum_i v_i^2 - (r-1)s^2/r
          = \delta s^2 + (r-1)\sum_i v_i^2,
$$

which is exactly $\mathrm{Pal}$ when $w_i=\delta$ and $\ell_i=1$. The induction has to preserve an analogue of this estimate even after the original coloring is no longer available.

To reduce the independence bound by one, remove the closed neighborhood $Y$ of a vertex $x$. Some of its weight can be retained by adding new vertices for ordered pairs of nonadjacent points of $Y$. Each pair has a first and a second endpoint. The construction controls the total weight charged at either endpoint and imposes a quadratic test that preserves the weighted inequality.

Specifically, for two new vertices $e=(i,j)$ and $e'=(i',j')$, the [ordered relation](Erdos617/Replacement.lean#L24) links them whenever $i\sim i'$. It also links them if $e$ precedes $e'$ and $j\sim i'$, or if the same condition holds with the roles exchanged. A new vertex is linked to an old vertex when either endpoint was linked to it. The only ordering condition needed for the independence argument is that every nonempty set of new vertices has a member preceding all its members. This freedom is useful in minimizing the energy.

The length of a new vertex is $\ell_i+\ell_j$. To understand [the quadratic test](Erdos617/Weights.lean#L1071), write $t_e>0$ for the retained weight of pair $e$. For nonnegative numbers $v_e$ let $b_i$ be their sum over pairs with either endpoint at $i$ and $d_i$ their sum over pairs with second endpoint at $i$. The test asks that

$$
 (1-\delta)\sum_{i\in Y}\frac{b_i^2}{w_i}
 \le (1-\delta)\sum_e\frac{v_e^2}{t_e}+Q_{G[Y]}(d).
$$

Moving the test masses $v_e$ to **both** endpoints preserves the length-weighted sum. The new quadratic form costs at most the old form evaluated on those masses minus the second-endpoint term $Q_{G[Y]}(d)$. The test makes this saving pay for the change of denominators. The formal result that transports all four fields of the system is [the ordered step](Erdos617/Replacement.lean#L167).

The combinatorial reason this works is [`Arcs.Ready.ordered_cap`](Erdos617/Replacement.lean#L49). Take an independent set in the new graph. Keep its old vertices and replace each of its new vertices by its first endpoint. All these points are distinct and independent. If any pair was used, the second endpoint of an earliest such pair can be added as well. The ordered adjacency rule was chosen precisely to make this possible. If no pair was used, add $x$. Either way, an independent set of size $k$ in the new graph gives one of size $k+1$ in the old graph.

If the deleted neighborhood has weight $1+z$ and the replacement pairs have total weight $q$, then the new mass is $m-1-z+q$. The hard part is to retain enough weight while controlling the new $A$ and $T$. See [`Arcs.Valid.ordered_drop`](Erdos617/Replacement.lean#L253) for the energy estimate. The proof uses a finite-dimensional [Kakutani fixed-point theorem](Erdos617/FixedPoint.lean#L3124) to choose compatible pair weights, quadratic tests and vertex parameters. The statements `Game617.saddle_point`, `Packet617.Desk.obtain_book` and `Packet617.Track.acquire` describe successive parts of this construction.

### Why a fixed point helps choose the weights

The pairs have to pass two different tests. Each endpoint has a limited supply of weight. At the same time the quadratic test above must hold for every choice of test masses. There is a useful way of producing both conditions from one minimization.

Let $F$ be the ordered pairs of nonadjacent vertices in $Y$. In this paragraph $u_e$ denotes a proposed weight on a pair, $t_i\in[0,1]$ a vertex parameter and $p_i$ a nonnegative cost. For $\sigma=1-\delta>0$ put

$$
 s=\sum_i w_i t_i^2,\quad B=\max(\sigma,s),\quad
 (Rx)_i=x_i-\frac{t_i\sum_j w_j t_j x_j}{B+\sqrt{B(B-s)}} .
$$

The operator $R$ is self-adjoint for the weighted inner product $\langle x,y\rangle_w=\sum_i w_i x_i y_i$. Its [square identity](Erdos617/FixedPoint.lean#L3784) is

$$
 \|Rx\|_w^2=\|x\|_w^2-\langle t,x\rangle_w^2/B.
$$

Write $R_i$ for row $i$. Introduce nonnegative numbers $c_i$ and a matrix $M$ in the [Gram cone](Erdos617/FixedPoint.lean#L3329). Lean describes this cone by all linear inequalities valid on every $xx^\top$. Put $D_i=R_i M R_i^\top$ and $P_{ij}=(R_i+R_j)M(R_i+R_j)^\top$. The [payoff](Erdos617/FixedPoint.lean#L3508) is

$$
 f(u,(c,M),t)=\sum_i w_i(c_i+M_{ii})+
    \sum_{(i,j)\in F} u_{ij}(1-p_i-p_j-c_i-c_j-P_{ij}).
$$

The pair weights maximize this expression and $(c,M)$ minimizes it. The remaining choice is that $t$ must itself maximize $\sum_i (\theta-2D_i-p_i-c_i)x_i$ over $0\le x\le1$, with the coefficients evaluated at $t$. The [adaptive form](Erdos617/Large.lean#L2247) even allows $p$ to depend continuously on $t$.

For clarity, write $y=(c,M)$ and let $h(y,t,x)$ be that last linear expression. At a point $(u,y,t)$ take the set of maximizers $(v,d,x)$ of

$$
 f(v,y,t)-f(u,d,t)+h(y,t,x).
$$

The competing variables enter affinely. On compact convex domains, the maximizing set is nonempty and convex, and continuity gives a closed graph. The [saddle-point lemma](Erdos617/FixedPoint.lean#L3273) applies Kakutani. At the fixed point, varying the three coordinates separately gives all three desired comparisons.

The compact domains include upper limits of $1+\sum_i w_i$ on each $u_e$, on $\sum_i w_i c_i$ and on $\sum_i w_i M_{ii}$. Comparing with $u=0$ and with $(c,M)=(\mathbf 1,0)$ gives

$$
 \sum_i w_i(c_i+M_{ii})\le f(u,(c,M),t)\le\sum_i w_i-\sum_{e\in F}u_e.
$$

Thus [all three upper limits are slack](Erdos617/FixedPoint.lean#L3660). Increasing one $c_i$ a little gives the [endpoint bound](Erdos617/FixedPoint.lean#L3690). Adding a small positive multiple of $xx^\top$ to $M$ gives the [quadratic bound](Erdos617/FixedPoint.lean#L3704)

$$
 \sum_{(i,j)\in F} u_{ij}((Rx)_i+(Rx)_j)^2\le\|x\|_w^2.
$$

Take the adjoint of this contraction, keeping only pairs of positive weight. For test masses $v_e$ and endpoint sums $b_i$ the [result](Erdos617/FixedPoint.lean#L3881) is

$$
 \sum_i b_i^2/w_i-(\sum_i b_i t_i)^2/B\le\sum_e v_e^2/u_e.
$$

Finally, for $\theta<1/2$ the vertices with $t_i>0$ in $Y$ [form a clique](Erdos617/FixedPoint.lean#L4141). In the basic game each such vertex satisfies $2D_i+p_i+c_i\le\theta$. If two of them were nonadjacent, the maximizing condition for their pair would give $1\le p_i+p_j+c_i+c_j+P_{ij}\le2\theta$, since $P_{ij}\le2D_i+2D_j$. The formal lemma also handles interchangeable copies of vertices.

Orient each pair meeting this clique so that its endpoint there is second. For $v_e\ge0$, $\sum_i b_i t_i$ is at most the mass of second endpoints in the clique. Its square is therefore at most $Q_{G[Y]}(d)$ for the second-endpoint vector $d$. Since $B\ge1-\delta$, the adjoint inequality proves exactly the [required quadratic test](Erdos617/FixedPoint.lean#L4503). See [Track.acquire](Erdos617/Large.lean#L2287) for its use with a cost depending on the vertex parameters.

## How the large range closes

For the large-$r$ branch, a useful quantitative statement is [the ordering estimate](Erdos617/Large.lean#L146). At a minimum-load vertex, for a replacement satisfying the stated pattern conditions, an order exists for which the new energy $A'$ obeys

$$
 A'+2q+z^2-\tfrac{11}{3}q^2\le A.
$$

The order matters because the test for adjacency between two pairs need only use the second endpoint of the earlier pair. There is also an estimate on $T'$. These two estimates allow the argument to spend a little of the available energy on retained weight.

The branch for $r\ge1000$ illustrates the gap that yields a contradiction. Under $A+1.914T\le1$, the induction [`Packet617.Upper.target`](Erdos617/Large.lean#L202) bounds the mass at independence cap $a$ by $a+\delta\Phi(A,T)$, where

$$
 \Phi(A,T)=1.404A+0.294A^2+(2.64+0.72A)T\le1.698 .
$$

The **first** replacement has an extra advantage from the original unweighted graph. For an initial cap $a+1$ the proof obtains $q=z+0.7\delta$ and establishes the required bound on the new energy and length cost. The new mass is exactly $a+1.7\delta$. This exceeds $a+1.698\delta$ because $\delta>0$. The contradiction is [`Packet617.Upper.launch`](Erdos617/Large.lean#L225). The other ranges need stronger local estimates. Their proofs separately establish the required bounds.

## What changes between 24 and 999 colors

Write $b$ for the current independence cap, $d=m-b$ for the mass above it and $E=A+d=Q(w)-m$. The key change at 69 colors is to bound $d$ by a function of $E$ and $T$. The inequality now involves $d$ on both sides. This gives a reason to keep a second, simpler bound on $d$. After a replacement of weight $q$ the new excess is exactly

$$
 d'=m-(1+z)+q-(b-1)=d-z+q.
$$

In particular, the new energy can fall while $d$ rises. Keeping track of $E$ records their combined change.

Here are the five polynomials behind the six middle branches. The form of the estimate is $d\le\delta\Phi(x,T)$, with

$$
 \Phi(x,T)=x(\alpha+\beta x)+T(\gamma+\lambda x+\mu T).
$$

The first column links to the actual definitions. All decimals are exact rationals.

| Colors | $x$ | $\alpha$ | $\beta$ | $\gamma$ | $\lambda$ | $\mu$ |
|---|---|---|---|---|---|---|
| [160–999](Erdos617/From160.lean#L2348) | $A$ | $1.2$ | $0.49$ | $2.052$ | $1.44$ | $1$ |
| [70–159](Erdos617/From70.lean#L6513) | $A$ | $1.042+2.78\delta$ | $0.708+0.67\delta$ | $2.0716$ | $1.397+36.94\delta$ | $0.896+16.72\delta$ |
| [46–69](Erdos617/From56.lean#L7581) | $E$ | $1.08$ | $0.515+8.2\delta$ | $2.023$ | $1.52+11.53\delta$ | $1$ |
| [35–45](Erdos617/From35.lean#L17833) | $E$ | $1.062$ | $0.564+5.8\delta$ | $2+1.04\delta$ | $1.7$ | $1$ |
| [24–34](Erdos617/Comparison.lean#L3559) | $E$ | $1.06$ | $0.545+5.29\delta$ | $2+1.04\delta$ | $1.606-0.38\delta$ | $1$ |

The 46–55 and 56–69 branches differ in how they prove that the **first** replacement works. Both use the same weighted estimate and the additional bound $d\le2\delta$. See [the application in the lower branch](Erdos617/From46.lean#L2957). The 35–45 and 24–34 branches use $d\le2.08\delta$.

Each polynomial comes with hypotheses. For example, the [24–34 induction](Erdos617/Comparison.lean#L13107) requires both $A+1.53T\le1.012$ and $E+1.53T\le1.012$. In addition to the system conditions, lengths are either one or at least two. The [box inequality](Erdos617/Replacement.lean#L554) must hold for every vector $0\le v\le w$. If $L=\sum_i \ell_i v_i$, it reads $Q(v)\le L^2-2(1-\delta)(L-1)$. The [clique inequality](Erdos617/From24.lean#L30) bounds the weight of all length-one vertices of any clique by $1-\delta$.

### How the two tables for 24 through 34 are used

The weighted argument leaves [a region](Erdos617/Comparison.lean#L12583) with cap $b=4$ or $5$, a real parameter $1.85\le u\le4.001$ and $z\ge0.098$. Here $u$ is called $a$ in `Corridor`. [The reduction to the tables](Erdos617/Comparison.lean#L13313) starts from a supposed failure $\delta\Phi(E,T)<m-b$. Since $E\ge mz\ge4z\ge0.392$, substitution in the polynomial gives

$$
 \Phi(E,T)\ge5.25z+2.65T,\qquad m\ge b+\delta(5.25z+2.65T).
$$

For $b=5$ and $2.42\le u\le3$, the stronger inequality $E\ge5z\ge0.49$ gives $\Phi(E,T)\ge7z+2.79T$. Both estimates help bound the quantity $H=E-mz$ for the next step.

For [cap four](Erdos617/SecondTables.lean#L12158), the table covers $0.098\le z\le0.165$ and $0\le T\le0.41$, splitting at $u=2.42,3$. For [cap five](Erdos617/SecondTables.lean#L12174), it covers $0.098\le z\le0.19$ and $0\le T\le0.345$. The middle strip in $u$ uses the second rule and is cut at $z=0.121,0.128,0.136$. The proof checks every real point in each of these boxes and the full interval $0.02941\le\delta\le0.04167$, which contains $1/r$ for all eleven integers in the range.

### A small strict inequality at 25 colors

One configuration in [Tundra.rescue](Erdos617/Comparison.lean#L18327) has $r=25$ and $Z=1$. The first replacement uses the three integers $76334,400000,1913000$ in units of $1/100000$. Here $\delta=z=0.04$, so $q=z+0.76334\delta=0.0705336$. The new length cost and the new mass above the cap are both $q$. The energy estimate for this configuration is

$$
 A'+2q+z^2-4q^2+19.13\delta^2\le1-\delta+\delta^2.
$$

Consequently $E'=A'+q\le e_*=0.87875835491584$. We have $e_*+1.53q=0.98667476291584<1.012$, so both required energy bounds hold. The decisive comparison is

$$
 0.00001999515 < 1.76334-\Phi(e_*,q) < 0.00001999516 .
$$

The polynomial increases with its first argument here. The induction would therefore give $q\le\delta\Phi(E',q)<1.76334\delta=q$. The main proof uses [the integer test](Erdos617/Comparison.lean#L13179) and [the contradiction after replacement](Erdos617/Comparison.lean#L18286).

## Inside the proof for 17 through 23 colors

This branch illustrates why there are separate ranges. With $\delta=1/r$ as large as $1/17$, the induction uses more information about small independence numbers. For a system with cap $b$, put $E=Q(w)-m=A+m-b$. The symbol $Q$ in the Lean code of this branch often denotes this scalar $E$.

The statement [Forest.Holds](Erdos617/From17.lean#L9764) uses $m\ge b>0$ and the two bounds

$$
 E+1.53T\le1.026,\qquad E+2.53\delta\le1.026 .
$$

There are also three structural hypotheses. Each length is either one or at least two. In every clique the vertices of length one have total weight at most $1-\delta$. Whenever $0\le v\le w$ and $L=\sum_i\ell_i v_i$, one has $Q(v)\le L^2-2(1-\delta)(L-1)$. These hypotheses are preserved by the replacement step. The desired conclusion is

$$
 m-b\le\delta\Phi_b(E,T),\qquad
 \Phi_b(E,T)=(f_b+g_b E+h_bT)E+(2+1.04\delta+T)T.
$$

| Cap $b$ | $f_b$ | $g_b$ | $h_b$ |
|---|---:|---:|---:|
| 1 | 0 | 0 | 0 |
| 2 | 0.8 | 0 | 0 |
| 3 | 1.08 | 0.22 | 0.865 |
| 4 or more | 1.27 | 0.454 | 0.89 |

**How this rules out the original graph.** [Cherry.withoutCore](Erdos617/LastReduction.lean#L1124) writes the original cap as $a+1$ and excludes cap five, so $a\ge5$. The initial minimum closed neighborhood has $r+Z$ vertices with $1\le Z$ and $6Z\le(a+1)Z<r$. This leaves $Z=1,2,3$. [Hatch.checked](Erdos617/From17.lean#L9637) supplies a replacement plan for every possible pair $(r,Z)$ except $(19,3)$. In the exception the cap must be six. There are 115 vertices, minimum degree at least 21 and total degree at most $21\cdot115+17$. [Home.nineteen](Erdos617/From17.lean#L8976) uses these stronger discrete constraints to reach a contradiction directly.

In each remaining case put $z=Z\delta$. A plan provides a number $\eta$ and pairs of total weight $q=z+\eta\delta$. The first replacement gives

$$
 m'=a+1+\delta-(1+z)+q=a+(1+\eta)\delta,\qquad T'=q .
$$

[Cherry.launch](Erdos617/From17.lean#L10075) establishes both bounds on the new $E'$ and the strict inequality $\Phi_a(E',T')<1+\eta$. The induction would give $m'-a\le\delta\Phi_a(E',T')$, a contradiction.

**Where the tables enter the induction.** [Forest.Silo.holds](Erdos617/LastReduction.lean#L1096) uses strong induction on the cap. Caps one and two have separate arguments. A reduction by decreasing weights allows $m\le b+1.98\delta$. If a minimum closed neighborhood has weight $1+z\le1$, it can be deleted outright. For $z>0$ split each vertex into 2,000 copies, dividing its weight equally and keeping its length. This preserves the relevant totals and makes each individual weight small. A failure of the bound now gives [Forest.Board](Erdos617/From17.lean#L9880), which includes the inequalities

$$
 bz\le mz\le E\le\delta((m+T)^2-m).
$$

For the resulting weighted replacement problem [Silo.choose](Erdos617/LastReduction.lean#L903) considers a ratio $u=k/z$, where $k$ is a parameter of the replacement plan. If $u$ is at most $1.1$ for cap three or $1.12$ for larger caps, it uses one estimate. Otherwise it uses a second estimate for $z\le0.06$. The remaining region $z\ge0.06$ with $u\le4.001$ is where [Kite.Ready](Erdos617/LastReduction.lean#L582) is needed. All three estimates feed the same [induction step](Erdos617/LastReduction.lean#L994), which controls the new $E$ and $T$ and uses the bound for cap $b-1$.

### A certificate at 19 colors

Take $b=4$, $\delta=1/19$, $m=4.09$, $z=0.166$, $T=0.1$, $E=0.7$ and $u=2.72$. Then $E-mz=0.02106$. These numbers satisfy the scalar hypotheses of the induction under a supposed failure. No existence of a graph realizing them is asserted.

[Ledger.localCases](Erdos617/Certificates.lean#L1772) uses a second rule for $r=18,19,20$ on the central box $2.28\le u\le3.16$, $0.15\le z\le0.202$, $0\le T\le0.24$. In the [table for 19](Erdos617/Certificates.lean#L7259), the coordinate $\delta$ lies between $5263/100000$ and $5264/100000$. One [smaller box](Erdos617/Certificates.lean#L3713) contains our point on its face $u=2.72$. Its remaining bounds are $2.28\le u$, $0.163\le z\le0.176$ and $0.08885\le T\le0.13327$.

For these four coordinates a bid must work for **every** fifth coordinate $f\in[0,1]$. The command below displays its ten subintervals and their associated integers.

```sh
python trees617.py --file Erdos617/Certificates.lean plot422r19LLLRRLv0
```

Following the lower branch six times gives the interval $[0,0.01562]$. The first integer decodes to the eleven entries $0,0,0,14230,85684,100000,0,24473,0,0,49885$. The proof of coverage runs the integer test for that box and applies [Bid.sound](Erdos617/LastReduction.lean#L224) to deduce the real inequalities for **every** point in the box.

## Why the numerical part is a proof

The searches supply integers and trees of subboxes. All required inequalities are checked inside Lean. For a variable rescaled to the unit interval the factors $x^e(1-x)^{d-e}$ are nonnegative when $0\le e\le d$. The checker uses products of these factors. It can prove an inequality by comparing coefficient arrays after clearing denominators and matching degrees.

To make this tractable, `Bits` stores many coefficients in one natural number. In base $2^{b+1}$, each nonnegative coefficient is proved smaller than $2^b$. Adding a high bit in every digit before subtraction prevents borrowing between digits. A mask then tests all the comparisons at once. [`Bits.compareWords_sound`](Erdos617/Coefficients.lean#L83) proves that this test implies every coefficient comparison. `Bits.Rep.sound` passes to the real polynomial inequality. The signed representation `Bits.IntWord` is justified via positive and negative expansions.

[`Bits.Tree.good`](Erdos617/Coefficients.lean#L482) proves coverage of a parent box from the two subboxes. At each split the proof uses the total order on the reals, so points on the splitting plane are covered too. Successful decisions such as `by decide +kernel` are checked by kernel reduction. Hexadecimal integers in the data are ordinary Lean natural-number literals.

There are two other checkable details behind the faster tables. [Grid.reorder](Erdos617/Comparison.lean#L181) permits several related polynomials to share a layout even when their degrees differ. It requires two inverse index permutations, a bound for each individual degree and a correctly packed grid for the larger degree bounds. [Tree.point](Erdos617/Comparison.lean#L207) verifies the final one-dimensional subdivision when four other coordinates stay fixed. If the coordinate lies to the left of the split, use the left subtree, and otherwise use the right subtree. No approximation of that coordinate is made.

In the $17$ through $23$ branch, `Packet617.Cherry.seventeen` takes a certificate hypothesis. The proof supplies every one of the 54 fields of [`Packet617.Kite.ledger`](Erdos617/Certificates.lean#L7276). The chain `Ledger.panel` and `Panel.ready` discharges that hypothesis for the actual value $\delta=1/r$. The final theorem has exactly the hypotheses in the challenge.

For the most expensive comparisons, the file uses a further integer representation. `SignedDigit` has two possible tags, positive and negative, each storing a natural magnitude. Either sign may represent zero. The code never needs to infer equality of representations from equality of values. Instead [the operation lemmas](Erdos617/Comparison.lean#L65) show that reading the result gives the right integer for each operation, and [the final test](Erdos617/Comparison.lean#L114) implies the original signed test. Thus `SR.yes` reduces to `QR.yes`.

### Reading the integer tables

The compact trees in this proof use [Bits.readTree](Erdos617/From56.lean#L380). The low four bits of a leaf are zero. The rest of its integer is a payload. For a fork the low four bits give the coordinate plus one. Then come the 24-bit split value, the 16-bit width of the left child and the two children, with the left one in the lower bits. A natural number bounds the recursion depth. The result is always a tree, even if the input is malformed. **Coverage is proved after decoding.** No claim about how an integer was constructed is needed to prove the bound.

The helper `python trees617.py --file Erdos617/FirstTables.lean wave14LLLPage0` in this package reads a specific table and displays it as an indented list. At each split the lower interval comes first. For this table the last coordinate varies from 0 to 100000 in integer units. Its first split is 50000. The first terminal interval is $[0,3125]$, corresponding to $[0,0.03125]$ before scaling. The seven entries at this leaf are $0,2420,0,10070,82731,100000,18008$. These are a proposed choice. The proof of `Page.good` only applies once the eight polynomial tests and the required comparisons on the choice have succeeded.

For `Move.read` the fields have twenty bits each. In the final range `Kite.unpack` instead uses eleven base-1000000 digits. This encoding permits a single test to certify many different choices on different subboxes. Omit the tree name to check that every compact tree in the indicated file decodes and re-encodes to the same number. The script is for human inspection. All arithmetic needed by the theorem is also checked in Lean.

## Why one more vertex can be necessary

The code at the end of [Erdos617.lean](Erdos617.lean) proves the lower-bound variant from the original problem file. If $r$ is a prime power, take the field $F$ of order $r$ and use $F^2$ as the vertex set. Color each pair by its slope. Send the vertical direction to color zero. For any fixed $k\in F$, the intercept $y-kx$ takes at most $r$ values. Among any $r+1$ points there are two distinct points with the same intercept. Their first coordinates must differ, and the edge between them has slope $k$. This works for every $k$.

The construction restricts to any set of at most $r^2$ vertices. Conversely, any larger set contains an embedded copy of the $r^2+1$ vertices of the main theorem. Thus for a prime power $r\ge3$, [the threshold theorem](Erdos617.lean#L156) gives the exact criterion for the existence of a balanced coloring on a finite vertex set $V$,

$$
 \exists\,\text{balanced }r\text{-coloring on }V
 \quad\Longleftrightarrow\quad |V|\le r^2.
$$

### Why the hypothesis starts at three

Two colors behave differently. Color the sides of a pentagon with one color and its diagonals with the other. Every triangle uses both colors, even though $5=2^2+1$. On six vertices, a vertex has three incident edges of one color. The other three endpoints must have an edge of that same color if every triangle uses both. This gives a monochromatic triangle through the original vertex, a contradiction. The theorem `Erdos617Boundary.two_colors` proves that a finite vertex set admits a balanced two-coloring exactly when it has at most five elements.

