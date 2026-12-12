# Prescribed colour classes and a common order for endpoint colours

**QingCaiA · Research preprint · 13 December 2026**

[Statements in Lean](CLAIMS.md) · [Comparison and sources](PRIORITY.md) · [中文说明](README.zh-CN.md)

## Abstract

At every order $n\ge 8k$ we realize arbitrary prescribed colour counts on $K_n$ using a single vertex order and two types of vertices. An edge takes a label at its earlier endpoint, using the secondary label exactly when both endpoints have the second type. The construction couples opposite rows before the residual distribution is known. Complementary column cuts then preserve all row bills while allowing the columns to be sorted. Combining this realization with a different realization of the same quotas reduces the known seven-label condition to five. We determine the sharp constant for the resulting pair of structural tests. For one-subdivisions we compute the joint test exactly on the underlying multigraph. This gives a linear versus superlinear dichotomy including all positive multiplicities at least three and a class allowing multiplicity two. We also obtain a single deletion set valid in all cyclic induced subgraphs, and a local obstruction when rooted pieces meet.

## 1. The question and the scope of the results

Fix a finite simple graph $H$. Use the labels $1,\ldots,k$ with $k\ge 1$. Write $U_H(k,N)$ when for **every** $n\ge N$ and **every** ordered vector $w$ of $k$ nonnegative integers summing to $\binom n2$, some symmetric edge colouring of $K_n$ has precisely $w_i$ edges of label $i$ and avoids rainbow $H$. A rainbow copy is an injection preserving edges with pairwise distinct colours on the entire edge set. Extra edges are permitted. The parameter $g(H,k)$ is the least qualifying start, or infinity if none exists. This is [Wu and Yan, Definition 1.3 and Question 1.5](https://arxiv.org/pdf/2309.05606v1#page=2). Their Theorems 1.7–1.9 leave a range of orders for graphs of degeneracy two. All asymptotic assertions fix the graph first.

We call the following the **ordered partition test**. There must exist a partition $L,R$ into induced forests. In every nonempty $T\subseteq L$ some $x\in T$ has at most one neighbour in $T$ and at most two in $T\cup R$. In particular every vertex of $L$ has at most two neighbours in $R$. This last condition together with the two forests is called Split in earlier work.

The **ordered endpoint test** asks for a partition into types $A,B$ and an order of all vertices with these properties.

* A vertex of type $A$ has at most one later neighbour.
* A vertex of type $B$ has at most one later neighbour of each type.

Call the two conditions together $J(H)$. They can be witnessed by unrelated partitions and orders. In Lean, ranks may tie and a neighbour of equal rank counts as later. Ordering tied vertices arbitrarily only removes constraints. The two possible payments at $x$ will be denoted by $p_x,q_x$, the second one for a $B$–$B$ edge.

For $S_p(H)$ one asks for two induced forests $L,R$ and at most $p$ labels on $R$ such that at every vertex of $L$ its neighbours in $R$ all have distinct labels. No order is part of this definition. The labels are vertex labels for this test, independent of the $k$ edge colours.

**Theorem A.** If $U_H(k,8k)$ fails for even one $k\ge1$, then $J(H)$ holds. Moreover $J(H)$ implies $S_5(H)$. There is a 109-vertex graph of degeneracy two satisfying $J$ and failing $S_4$. In particular failure of $S_p$ for any $p\ge5$, or failure of $J$, implies $U_H(k,8k)$ for every positive $k$ and $g(H,k)=\Theta_H(k)$.

The sharpness assertion concerns the implication from $J$. Whether the set of targets with superlinear thresholds actually requires five labels is open here. The [previous seven-label proof](https://github.com/QingCaiA/rainbow-quota-obstructions/tree/4ba894334073863bfe1d67983500446f28618f86) gave the better numerical start $4k$ where its older hypotheses suffice. We make no claim that 8 is optimal.

**Theorem B.** Let $F$ be any finite loopless multigraph with at least one edge. Write $S(F)$ for the simple graph obtained by subdividing each edge once, with a separate new vertex per index. Let $m(x,y)$ be the multiplicity of the unordered pair, including both index orientations. Say that $F$ is covered if each positive pair $xy$ has multiplicity at least three, or has multiplicity at least two and there are distinct $u,v$ with
$$
m(u,v)\ge2,\qquad m(x,u)\ge3,\qquad m(y,v)\ge3 .
$$
For covered $F$,
$$
g(S(F),k)=\Theta_F(k)\quad\Longleftrightarrow\quad F\text{ is nonbipartite},
\qquad
g(S(F),k)/k\longrightarrow\infty\quad\Longleftrightarrow\quad F\text{ is bipartite}.
$$
In the first case $g\le8k$ for every $k\ge1$. In the second case $g=\Omega_F(k^{4/3})$. If some nonempty $U\subseteq V(F)$ supports at least $2|U|$ edge indices, the bipartite case has order exactly $k^{4/3}$. In particular all positive multiplicities at least three suffice for the dichotomy, even when the density clause is unavailable. Every covered target has degeneracy two. Section 6 gives more general tests without a lower bound on multiplicity.

**Theorem C.** The ordered endpoint test is exactly an order with a *fixed* marking in the sense of the earlier nested marking test. The edges touching $A$ and those induced by $B$ are two forests on the same order. One fixed set works in the deficit bounds for every cyclic induced subgraph. The combined earlier tests, even including growing markings, are strictly weaker than $J$. Sections 5 and 7 specify the bounds and witnesses.

## 2. Realizing every vector in a common order

**The new allocation lemma.** For every input of Theorem A with $n\ge8k$, one can choose two types, one order, and vertex labels such that for $x$ earlier than $y$ the edge $xy$ has colour
$$
  c(x,y)=\begin{cases}q_x& x,y\in B,\\ p_x&\text{otherwise.}\end{cases}
$$
All labels are among the prescribed $k$. Labels may coincide. The [Lean proof](Rainbow/Sync.lean#L52) keeps the histogram equality for each label separately.

Put $b=n-4k$, take $b$ ordered rows of type $A$, and $4k$ columns of type $B$. Index each side from zero. Column $j$ will fall after exactly $u_j$ rows. Thus it pays $p$ on its suffix of $b-u_j$ rows. Within the columns it pays $q$ on the $4k-1-j$ columns following it **in the sorted order**. We can pay these internal column bills before deciding which cut will take each position.

Pair row $x$ with row $\bar x=b-1-x$ and give them the same primary colour. Plan for row $x$ its internal star of size $b-1-x$ and a provisional $2k$ crossing entries. A distinct pair costs $b-1+4k=n-1$. A middle row on its own costs $(n-1)/2$. After the internal column stars and these row bills the amount left is exactly $2kb$. Indeed we paid the two internal complete graphs and half the rectangle. No bill exceeds $n$, and
$$
 k n=k(b+4k)\le2kb.
$$
Before each payment the maximum remaining balance therefore covers the bill. Deduct the bill from such a balance. This proves [reserve](Rainbow/Mirror.lean) including odd $b$.

Split the residual amount into $2k$ payments of $b$ units, each using at most two labels. When $r$ payments remain, at most $r$ balances are positive, and some balance is at least $b$. If there is a positive balance below $b$, exhaust it on this payment and complete the payment from a largest balance. Otherwise pay $b$ from one balance. In the tight case of $r$ positive balances all are then exactly $b$. This is the equal-cost case of [the earlier assignment lemma](Rainbow/RowShares.lean).

For a payment of $d$ units of colour $s$ and $b-d$ of colour $t$, create two columns with pairs (cut, primary label) equal to $(b-d,s)$ and $(d,t)$. Their suffixes pay precisely the required amounts. Row $x$ pays on the first column precisely if $x<b-d$. Its reflection pays on the second precisely if $b-1-x<d$. These are complementary. For a fixed row colour $i$, summing the first indicator over rows of colour $i$ and the second over their reflections gives exactly the number of rows of colour $i$. This remains true for the middle row. All $2k$ payments reproduce the provisional row totals **by colour**, even though an individual row may pay on more or fewer than $2k$ columns.

Sort the columns by cut, carrying the primary label with each cut. Give them the prepaid secondary labels in rank order. The crossing counts are invariant under this permutation, and the internal counts are unchanged since the bills were indexed by rank. Insert equal-cut columns consecutively just before the row of that index, appending cut $b$ at the end. This proves the lemma. See [staircase](Rainbow/Staircase.lean) and [interleave](Rainbow/Sync.lean).

The old arbitrary placement of two complementary payments per column pair need not give nested suffixes. Simply sorting those columns cannot force them to be suffixes. Insisting on suffixes from the beginning would change individual row bills. Sharing one label on reflected rows is the step that removes this dependence.

## 3. Two copies on a common abstract graph

The negation of $U_H(k,8k)$ supplies **one** order $n\ge8k$ and **one** vector $w$ for which all exact realizations contain rainbow $H$. In the realization from Section 2, two edges at a vertex going to later neighbours of the same payment type would repeat a colour. Pulling the order and types back along a rainbow injection gives the ordered endpoint test.

Apply also the earlier [ordered partition construction](https://github.com/QingCaiA/rainbow-quota-separations/tree/6eb414e5caa0d1c5fb2df77e5ce1b7cbe0cc10ae). For clarity we recall its proof. Take $k$ rows and $n-k=h$ columns, each part ordered. Prepay the column stars, feasible since the untouched rectangle has $kh$ positions. Each remaining row owes its $h$ crossing edges and its star to later rows, in all a cost in $[h,2h]$. While $r$ rows remain, maintain at most $r$ positive balances. Some balance covers the minimum cost. With spare rows one can use this alone. When exactly $r$ balances are positive, exhaust a balance below the minimum if one exists, completing a cheapest row from the maximum. Otherwise every positive balance is at least the minimum. Some balance is at most the maximum cost by summation. Exhaust that balance on a most expensive row. Any unfilled amount is at most $h$ and can be taken from another balance. With only one remaining row equality of totals suffices. Give the larger share the internal row star and put the smaller share entirely in the crossing edges. The first vertex on any internal cycle would repeat its colour. On any set of rows the earliest has only one internal label towards later rows and at most two labels altogether towards later rows and columns. The rainbow copy thus supplies the ordered partition. This is [Graph.simultaneous_ordered](Rainbow/Frame.lean).

The two injections can have unrelated images. Only adjacency in the abstract target is shared. This proves [joint](Rainbow/JointRoot.lean#L39).

### A bound on witnesses counted by their first endpoint

In the second test fix a vertex $x$. Consider all $z$ adjacent to $x$ which are also adjacent to some other vertex $y$ of the same type as $x$ at least as late as $x$. If $z$ precedes $x$, the edges to $x$ and $y$ both use the same position at $z$. Hence every such $z$ follows $x$. There are at most one or two distinct such vertices in total according as $x$ has type $A$ or $B$. This **union** over all $y$ matters. Counting paths separately for each pair loses information. Denote the existence of types and ranks meeting this bound by Local. See [local_of_slot](Rainbow/JointRoot.lean#L13).

Now take any row set $L$ and column set $R$ in the target, with each row incident to at most two columns. Join distinct columns when a row sees both. For any nonempty subset of the columns of one type take its earliest member $x$. Distinct neighbours of $x$ in the induced conflict graph require distinct witness rows, since a row already seeing $x$ has room for only one other column. Local bounds their count by one in type $A$ and two in type $B$. Successively remove these vertices and colour in reverse order. Two labels on the first type and three fresh ones on the second suffice. The same type assignment works for every binary row system. For $S_5$ take the two forests of the first test. Only the weak Split condition is needed at this step. This is [peel through five](Rainbow/Five.lean).

Failure implies a linear upper bound by contraposition. For the lower bound we use the general linear estimate [Graph.linear_lower](Rainbow/LinearLower.lean). Here is the counting argument. For $h=|H|$, put $D=4(h^4+1)$, $n=\lfloor k/D\rfloor$. Balance the $\binom n2$ edges among the colours to within one. In any exact realization each colour has at most $M=\lfloor\binom n2/k\rfloor+1$ edges, so it has degree at most $M$ at every vertex. Expose a uniformly random map of the vertices of $H$ into $K_n$. Each identification of two distinct vertices costs probability $1/n$. For two distinct edges, expose everything except the image of a vertex exclusive to the first edge. At most $M$ choices off the diagonal yield the colour already exposed on the other edge, and one further choice is diagonal. For $h\ge2$ the union bound is at most $h^4(M+2)/n$, strictly below one for large $k$ by $n\le k/D$ and $n\to\infty$. For smaller $h$ the map exists directly at these orders. This proves that a qualifying start exceeds $n$. Taking the least start proves Theorem A apart from sharpness.

### What the single realization characterizes

Allow the quotas to be chosen after the colouring. The endpoint test holds if and only if some fixed positive palette size works at **every** host order at least the ambient vertex count, in the sense that a colouring of the form in Section 2 exists containing a rainbow copy. Necessity follows by pullback. Conversely order the target using its ranks and break ties. Extend to a larger host with the original order preserved, assign distinct colours to the two positions at each original vertex, and reuse two spare colours at all extra vertices. A repeated colour on target edges would give the same earlier vertex and the same position. Therefore the two edges coincide. Count the colours to obtain a legal vector, allowing unused labels. See [model_iff](Rainbow/Model.lean#L99). This quantifier reversal is important in Section 7.

## 4. Sharpness under both tests

A first example is the ordinary one-subdivision of $K_5$. Label the five branch vertices in order $0,1,2,3,4$, of types $B,A,B,A,B$. For a cross-type pair put its new vertex first, of type $B$. It uses both positions. For a same-type pair put the new vertex strictly between the endpoints. Use type $B$ on pairs $02,24$, and $A$ on pairs $04,13$. At 0 the two payments have different types. The other branch vertices have at most one later neighbour. This passes the endpoint test. Taking the branch vertices as columns gives a complete conflict graph. The row system is fixed in this observation.

To make the bound persist under **every** choice of forests, add a second midpoint between each consecutive pair, of type $B$ earlier than the branch vertices. These four new vertices and the five branch vertices form a specified nine-vertex path. At each of the nine path vertices $v$, attach five triangles sharing only $v$ and otherwise using fresh vertices. Place the two new vertices of each triangle before the entire core, the first of type $B$ and the second of type opposite to $v$. The first sees two later vertices of different types, the second only its root. This proves the endpoint test. The path as $R$ witnesses the ordered partition, since the remaining vertices induce a matching and isolated vertices and each has total degree two.

Suppose there were a partition witnessing $S_4$. Each path vertex must lie in $R$. Otherwise every private triangle would put at least one foot in $R$, since the other part is a forest. The five selected feet would have a common row and require five labels. Once the path lies in $R$, none of the ten original midpoints can lie there, since each would close a cycle with a path segment. Thus the five branch vertices must be labelled differently. This is impossible with four labels. Theorem A's implication supplies five. The graph has $15+4+9\cdot10=109$ vertices, admits an order with at most two later neighbours, and contains a triangle. See [sharp, sizes and degeneracy](Rainbow/Sharp.lean#L388).

![The path, ten subdivided pairs and the private attachments.](sharp.svg)

The bare 15-vertex example establishes optimality for a **specified** row system. The 109-vertex example establishes optimality for **choosing** the forests under the two tests. Neither provides an adversarial histogram forcing the target.

## 5. A common set in all cyclic restrictions

In the [growing marking condition](https://github.com/QingCaiA/rainbow-cone-obstruction/tree/e19cdb01e460b471b49c12adf6e275c7af6a5a81) each row of the vertex order marks a set, these sets grow under inclusion, and a vertex with two distinct later neighbours is never marked by anyone and marks precisely one of those neighbours. The ordered endpoint condition is equivalent to this rule with the same marked set $A$ on every row. Indeed a vertex with two later neighbours must belong to $B$ and have one neighbour of each type. Conversely the same statement for every pair of later neighbours enforces both capacities. This also precludes three later neighbours. See [static_iff](Rainbow/Unification.lean).

All edges incident to $A$ form one forest including the cut. All edges with both endpoints in $B$ form another. In either set a first vertex on a cycle would have two later neighbours charged to the same position. This uses a **common** order for the two forests. Merely finding two unrelated forest decompositions loses that order.

Write $e(S)$ for the number of edges induced by $S$. Put
$$
  c_A(S)=|A\cap S|+|\{v\in S\setminus A:N(v)\cap A\cap S=\varnothing\}|.
$$
There is a single $A$ for which, on every induced subgraph $S$ with a cycle,
$$
  e(S)+c_A(S)+2\le 2|S|.
$$
Also $e(T)+c_A(T)+1\le 2|T|$ for every nonempty $T\subseteq S$. To see the first inequality, $S$ must contain both types since each induces a forest. The edges incident to $A$ are a forest on the vertices of $A\cap S$ and their neighbours in $S\setminus A$. The other edges are a forest on $B\cap S$. Both vertex sets are nonempty, so summing the two forest bounds saves two units. On any nonempty subset at least one vertex set remains nonempty, saving one. In particular the same $A$ has at most $d+1$ charged vertices on each cyclic restriction with $e(S)\ge 2|S|-3-d$. In the Lean proof a cyclic restriction is expressed by failure of repeated leaf removal. A pair of later neighbours exists there, so the [earlier reserve argument](https://github.com/QingCaiA/rainbow-defect/blob/b2be428c3744b266f1b0236a9518311f728040b3/Rainbow/Deficit.lean) can always take the same marked set, with the two-unit saving even when $e(S)<|S|$. See [uniform_account](Rainbow/Deficit.lean) and [same_set](Rainbow/Unification.lean).

Here are two consistency checks with earlier boundaries, recorded in [density_tests](Rainbow/Unification.lean). They use structural theorems already available for growing markings.

* On $m\ge2$ vertices the bound is $2m-3$. Equality forces a universal vertex. In an order attaining equality all but the last two vertices have two later neighbours and are of type $B$. The two final vertices are adjacent, and for $m\ge3$ exactly one is of type $A$. Every previous vertex sees that vertex. In particular this recovers the linear obstruction for maximum-size graphs, including 2-trees without a universal vertex.
* For a triangle-free induced subgraph of order $m\ge4$ with at least $2m-4$ edges the last three vertices form a path and every preceding vertex has two later neighbours. The fourth from last joins the two ends, which have opposite types. Remove the end of type $A$ and the middle of the path. All remaining vertices are of type $B$, so induce a forest. The removed edge dominates the graph since each earlier vertex has a later neighbour of type $A$, and the remaining end sees the middle. This recovers the obstruction in [the edge deletion criterion](https://github.com/QingCaiA/rainbow-defect/tree/b2be428c3744b266f1b0236a9518311f728040b3). The lower bound in its converse uses separate two-root forcing.

The test concerns every induced restriction even if the ambient graph is sparse. The older numerical cut conditions by themselves allowed the deleted set to change with the tested vertex set.

## 6. Computing the tests before subdivision

**Weighted deletion criterion.** For a loopless multigraph $F$, the following are equivalent.

1. $J(S(F))$.
2. The ordered endpoint test on $S(F)$.
3. Local on $S(F)$.
4. There are two types and an order on the original vertices such that the total multiplicity from an original vertex to later original vertices of its own type is at most one on $A$ and two on $B$.

This is an equivalence for finite structural tests. In particular (4) is a necessary condition for a superlinear threshold. For any proposed partition one can inspect same-type weighted degrees, deleting vertices subject to the indicated bounds. The condition is insensitive to permuting the names of parallel edges.

Indeed the partition into all new vertices as rows and all original vertices as columns gives the ordered partition for free. We have proved (2) implies (3). Every edge index inside a type gives its own witness at the earlier original vertex. They are distinct, proving (4). In the reverse direction, refine ranks to a strict order. For opposite types give the new vertex type $B$ and place it before all originals. For equal types place it strictly between the two endpoints. At the earlier original of type $B$, use different types for the new vertices on its at most two forward edges of this kind. At an original of type $A$ there is at most one such edge. Each intervening vertex now has just one later neighbour. All crossing midpoints have two later neighbours of opposite types. This proves (2). See [Double](Rainbow/Double.lean) and [Lift](Rainbow/Lift.lean).

For $F_{\ge d}$ keep the simple support of multiplicities at least $d$. Restricting (4) to each type, deleting the earliest vertex, and greedily colouring gives respectively the bounds
$$
  \chi(F_{\ge1})\le 5,\qquad
  \chi(F_{\ge2})\le 3,\qquad
  \chi(F_{\ge3})\le 2 .
$$
Indeed a same-type neighbour costs at least $d$ positions. The two palettes have sizes $(2,3)$, $(1,2)$, $(1,1)$ in the three cases. Failure of any bound gives a linear threshold, with arbitrary extra edge indices allowed. This applies in particular to a single copy of every pair on six vertices or two copies of every pair on four. For an ordinary $K_5$ condition (4) passes, as already witnessed in Section 4. See [chromatic_test to double_clique](Rainbow/Double.lean#L182).

### Mixed multiplicities

An order-free part of (4) is especially useful. Write $A=0,B=1$. Every pair of multiplicity two or more requires $s_x\lor s_y$ and every pair of multiplicity three or more additionally requires $\neg s_x\lor\neg s_y$. The latter pairs therefore have opposite types. These are ordinary two-literal clauses. Call an assignment meeting all of them legal. A bipartition is legal.

Suppose that $xy$ and $uv$ both have multiplicity at least two and that every legal assignment puts $x,u$ in opposite types and $y,v$ in opposite types. If $x,y$ agree they must both be $B$. Then $u,v$ must both be $A$, impossible. Thus $x,y$ are forced opposite. This rule can be iterated. Forced opposition also propagates along odd walks by repeated composition of three oppositions. For a covered base one application per double pair suffices. For every legal assignment each positive pair is then bichromatic. See [direct, chain and rectangle_rule_forced](Rainbow/RoutesTest.lean#L104).

The weakest hypothesis of [mixed](Rainbow/RoutesTest.lean#L165) is that existence of some legal assignment implies bipartiteness. Even requiring *that assignment itself* to be proper would be stronger than what is used. The verifiable local cover condition is a convenient sufficient hypothesis. In full generality failure of (4) is already enough to conclude linearity, including cases with legal assignments.

### From the tests to the actual least start

If $F$ is nonbipartite and the cover condition holds, no legal assignment exists, hence $J$ fails. Theorem A gives the upper bound $8k$ and the lower bound of linear order. More directly the nonbipartiteness of $F_{\ge3}$ alone suffices, whatever the other multiplicities. The step from multiplicity four to three comes from the **earlier** endpoint paying for every same-type witness. Allowing either endpoint to pay is too weak, as Section 7 demonstrates.

For the reverse direction we spell out the inputs used from the existing bipartite theory. No linear-scale construction proves a forcing lower bound by itself.

* [Rectangle forcing](https://github.com/QingCaiA/rainbow-rectangle-forcing/tree/fb01d80b9f96a39d7b8598a333d893428f4b7fbe) gives the following corollary of its budget theorem, included in [subdivision_budget](Rainbow/Orders.lean). For fixed sizes of two disjoint original sets and a fixed edge-index set there is a constant $D>0$. Eventually, at $n=\lfloor k^{4/3}/D\rfloor$, one legal vector forces the one-subdivision for every choice of endpoint maps across those sets. This is the zero-damage case. In the underlying argument the selected rectangle consists of pairs still joined by a two-edge path of distinct colours after forbidding any $q$ labels, with $q$ the sum of the two side sizes plus three times the number of edge indices. For the next path forbid all used colours and the colours from its first endpoint to occupied vertices. This costs at most $q$ and guarantees both a new midpoint and fresh colours. Parallel indices are essential here.
* For a bipartition of $F$ take two copies of its vertex set, and map each vertex to the copy determined by its type. Orient each edge index from the first copy to the second, allowing reversal. Unused duplicates can be ignored. The injection of the resulting target into the larger subdivision preserves every edge, so a rainbow copy of the latter forces the former. Consequently every qualifying start is strictly larger than $k^{4/3}/D$ for all sufficiently large $k$. This step uses the integer floor and works even for disconnected or sparse bases. See [bipartite_lower and beyond_linear](Rainbow/Triple.lean#L43).
* Under the stated density assumption the earlier [short-path capacity bound](https://github.com/QingCaiA/rainbow-short-paths/tree/5c91f6319f5fa8799efec52144fe3c017304b102) applies. Its realization for $n\ge\lceil12288 k^{4/3}\rceil$ charges every two-edge path of two colours between endpoints in $U$ to one of at most $2|U|-1$ colours. There is one private position per endpoint and a label for the smaller endpoint rank, with the greatest rank omitted. A rainbow copy would require $2|U|$ distinct charges. The complete inherited input, including realization, is compiled in [PackingLaw](Rainbow/PackingLaw.lean) and [Dichotomy](Rainbow/Dichotomy.lean). This proves the matching order without the new sorting argument.
* To cover sparse bases as well, choose any positive pair. Its two indices give a four-cycle. Every induced subgraph with a midpoint has a vertex of degree at most two, and those without are independent. The cycle supplies the reverse degree bound. The [zero-column case](Rainbow/Upper.lean) of the existing universal upper theorem supplies a qualifying start of size at most $M k(k/\log k)^{1/2}$ eventually. Indeed a zero-label partition has empty labelled side, so no graph with a cycle can occur. The least start now exists. For every fixed positive constant $C$, the preceding lower bound makes that start exceed $Ck$ eventually. Conversely a linear upper bound contradicts this assertion by uniqueness of the least start. See [Threshold](Rainbow/Threshold.lean), which also treats arbitrary constants in the definition of linear order.

Together these prove Theorem B. When there is no density witness, the gap between the general lower and upper estimates remains in our statement. For instance, a single triple pair produces $K_{2,3}$, whose sharper order is already known from [the biclique result](https://github.com/QingCaiA/rainbow-biclique-quotas/tree/29be077db100d260a7fe0ee16b21e1c094341501).

### Short routes in an arbitrary graph

Replace multiplicity by
$$
 d_H(x,y)=\mathbf{1}_{xy\in E(H)}+|N_H(x)\cap N_H(y)|,\qquad x\ne y.
$$
The same pairwise clauses are necessary for the endpoint test. The earlier of two same-type endpoints pays once for the direct edge, if present, and once for each common neighbour. Their first edges are distinct. This is [check_slot](Rainbow/RoutesTest.lean#L68). Unlike a subdivision, a single neighbour might witness more than one pair. The weighted deletion argument requires distinct witness indices.

In particular if $d(x,y),d(x,z)\ge3$ and $d(y,z)\ge2$, the only possible roles are $x\in A$, $y,z\in B$. If a second such piece requires $x$ as a tip, the roles contradict. Explicitly it suffices also to have $d(u,x),d(u,v)\ge3$ and $d(x,v)\ge2$. This gives $g(H,k)=\Theta_H(k)$ by [glued](Rainbow/RoutesTest.lean#L89). No disjointness between the six route collections is assumed. The proof explains a failure of compatibility at a shared vertex. It does not assign a growth order to an isolated piece.

## 7. Separations and limitations

**What was lost by the former endpoint count.** The [older model](Rainbow/Axis.lean) uses the same internal rules, but a crossing edge may take either endpoint's primary colour. The common-order model satisfies it. The free-histogram realization in Section 3 and [the old pullback](Rainbow/Extraction.lean) therefore recover the earlier two-part counting condition from $J$. The fixed marking gives the old growing marking as well. See [recovers](Rainbow/Unification.lean).

Take three original vertices $0,1,2$, with three indices per pair and subdivide once. The ordered partition is automatic. For a growing marking give every original rank four, each midpoint the smaller endpoint index as rank, and mark the originals of index at most the current rank. Each midpoint marks exactly one endpoint. No midpoint is marked.

For the older endpoint condition, take 0 of type $A$ and 1, 2 of type $B$ in that order. Give each position at each vertex a different label. Each midpoint on pairs $01,02$ is an early $B$ vertex, spending its own primary toward 0 and its secondary toward the other endpoint. On pair $12$ put one $B$ midpoint between the two endpoints, using secondary labels at 1 and at that midpoint. The other two midpoints are $A$ vertices. One path uses the primary at 1 on its first edge and the midpoint's own primary on its second. The other path uses the primary at 2 and its other midpoint's primary. These positions are all distinct. Extend using arbitrary permitted choices on non-target edges. [Three.old_copy](Rainbow/Three.lean) checks the full colouring including the non-target edges. Thus even the two earlier tests together with growing markings pass, yet the new triple constraints would require a bipartition of a triangle. This proves [strict](Rainbow/Unification.lean) and gives a linear threshold.

**The common order alone.** Take a triangle with $t$ private triangles at each of its vertices, all feet fresh. Give the original triangle the order $B,B,A$, and use the private-triangle rule of Section 4. For every $p<t$ the condition $S_p$ fails. Otherwise each central vertex would have to be labelled and the central triangle would lie in a forest. For $t\ge3$ even the weak binary partition fails, since an unlabelled centre would see at least three neighbours across. The graph nevertheless occurs in exact synchronized realizations at all sufficiently large orders for a suitable fixed palette and freely chosen vectors. See [Petals.separated](Rainbow/Petals.lean). Thus a uniform label bound cannot be obtained by taking an arbitrary rainbow copy in that single model.

### Remaining questions

A legal assignment, a weighted deletion order and the two-test condition each have distinct logical roles. We have no proof that passing $J$ implies a superlinear threshold for general targets. In particular the actual order for the one-subdivision of $K_5$ and the minimal universal label cap for targets with superlinear thresholds are not determined here. We assume neither a finite list of attainable orders nor an equivalence between template costs and fixed-target forcing. The [literature report](PRIORITY.md) separates the results above from inherited estimates and indicates limitations of the search.

QingCaiA, 2026. OpenAI Codex contributed to research, proof design, Lean development, verification, experiments and writing. [Credits and licences](NOTICE.md).
