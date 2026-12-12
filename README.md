# Stability for the Brualdi–Quinn bound and exact strong edge coloring of bipartite blocks

**Peiwei Wu** · [ORCID 0009-0008-3096-1669](https://orcid.org/0009-0008-3096-1669)  
**Qian Peng** (corresponding author) · [qianpeng@student.unimelb.edu.au](mailto:qianpeng@student.unimelb.edu.au) · [ORCID 0009-0009-2486-2485](https://orcid.org/0009-0009-2486-2485)

December 13, 2026 · [Preprint](main.pdf) · [LaTeX source](main.tex) · [Citation](CITATION.cff)

Let $G=(A,B,E)$ be a finite simple bipartite graph with degree bounds $a$ on $A$ and $b$ on $B$. Put $P=ab$. A strong edge coloring partitions the edges into induced matchings. When only some edges are colored, all edges of $G$ still count as witnesses of conflicts.

**Scope.** The unrestricted Brualdi–Quinn bound $\chi'_s(G)\le P$ and its list variant remain open, including the balanced and bounded-ratio cases. The preprint gives no counterexample to either conjecture.

## The two templates

Divide vertex counts by $b$ on $A$ and by $a$ on $B$, and edge counts by $P$. A rectangle has ideal sizes $1,1$. An alternating eight-cycle blow-up has consecutive sizes

$$
1-d,\ t,\ d,\ 1-t,\ 1-d,\ t,\ d,\ 1-t
\qquad (0<d,t<1)
$$

starting in $A$. An $\varepsilon$-copy permits error $\varepsilon$ in each size and at most $\varepsilon P$ missing intended edges in total. A vertexwise $\eta$-block permits size errors $\eta$ and at most $\eta k_v$ missing intended neighbors at each vertex, where $k_v$ is its degree bound. A crossing has one end in a block and the other outside that block. The remainder $Z$ consists of vertices in no block.

## Results

1. **Uniform stability.** Excluding both kinds of $\varepsilon$-copy gives $\chi'_{s,f}(G)\le P/(1+\gamma)$ at all degree bounds. A bounded-radius random induced matching realizes the marginal gain. For $a\ge b$, compatible offers at distinct centers are capped by $M/a$ per edge. For large $\min(a,b)$, arbitrary lists of length $\lfloor(1-\gamma')P\rfloor$ suffice. The constants depend only on $\varepsilon$.
2. **Exterior coloring in the full host.** For $a\ge b$, take disjoint $(\sigma/100)$-blocks and allow disjoint enlargements by vertices having at least half their degree bound in neighbors in the original block. Each leaf outside an enlargement must see at most $(1-\sigma)b$ vertices in the intended center parts of each original leaf of that block. If $G[Z]$ after enlargement avoids both $\varepsilon$-copies, a common palette of $\lfloor(1-\gamma(\varepsilon,\sigma))P\rfloor$ colors suffices for all edges outside the enlarged interiors. The tolerances are independent. A greedy extraction always gives such a partition for some absolute constants.
3. **Exact ordinary completion.** Fix minimum ideal cycle size $\rho$, a margin $0<\tau<\rho/10$, and the exclusion tolerance $\varepsilon$ for the remainder. Choose the block error small enough afterwards. Each outside vertex must miss normalized size at least $\tau$ in the opposite rectangle part or in each of two opposite cycle parts on the other shore. The same test applies to the union of the neighborhoods of two distinct same-shore vertices of $Z$ meeting a common rectangle other than the block under test. Then $P$ colors suffice for the whole graph. There is no cap on total attachment across blocks or on exterior degree sums beyond the degree bounds.
4. **Exact arbitrary lists on cycles.** An isolated cycle block with minimum ideal size $\rho>0$ and sufficiently small vertexwise error admits strong coloring from arbitrary $P$-lists, including chords. This holds componentwise for disjoint unions. Eight parts of size $n+1$ with one perfect matching removed on each link give $a=b=2n$ and $8n(n+1)>2P$ edges.
5. **Boundary lists and residual budgets.** Fix $\varepsilon,\rho$ before choosing the block error. With a remainder avoiding both $\varepsilon$-copies and no attachment restriction, arbitrary lists of length $\lfloor(1-\zeta(\varepsilon))P\rfloor$ suffice on $G[Z]$ and all crossings together. For $P$-lists on all edges, write $t$ for the number of crossings at a block $C$ and $d_v$ for the number of neighbors of $v$ outside $C$. Use the local budget

$$
k=P-t-\max_{uv\in E(G[C])}(d_v k_u+d_u k_v).
$$

Completion is guaranteed if each rectangle partitions its edges into at most $k$ singletons or compatible pairs and each cycle with $M$ missing intended pairs has at most $2k+10M$ internal edges, chords included.

Theorems 2–5 require sufficiently large $\min(a,b)$. No degree ratio or graph order bound is imposed. The extraction in Theorem 2 does not supply the error comparison and joint neighborhood condition in Theorem 3 or the internal budgets in Theorem 5.

## Extension obstructions

A single hub meeting half of each of two $K_{n-1,n}$ rectangles permits a product coloring. Add a second hub meeting the complementary halves. For a fixed strong coloring of the crossings, let $l_i$ count colors used twice into rectangle $i$. The residual union there has size $n(n-1)+l_i-l_j$ for $j\ne i$. Both rectangles extend exactly when $l_1=l_2$. Even $2n-1$ boundary colors can give a deficiency of one.

At $d=9/100$, $t=1/2$ and $a=b=200$, the exact cycle has an ideal part below $1/10$, yet the best rectangle of size $195$ by $195$ misses 1,235 pairs. The tolerance $1/40$ permits only 1,000.

## Files and reproduction

| File | Contents |
| --- | --- |
| [main.tex](main.tex) | Self-contained proofs and bibliography |
| [main.pdf](main.pdf) | Compiled preprint |
| [verify_bq_stability.py](verify_bq_stability.py) | Slot rules, neighborhood tests, likelihoods, incidence corrections and finite colorings |
| [verify_bq_exact_blocks.py](verify_bq_exact_blocks.py) | Boundary obstructions, weighted injections, chord repairs, list examples and budget identities |
| [CITATION.cff](CITATION.cff) and [.zenodo.json](.zenodo.json) | Citation and deposit metadata |
| [LICENSE](LICENSE) | License terms |

From the repository root, run the two standalone standard-library checkers in normal and optimized modes.

~~~
python3 -W error -I -B verify_bq_stability.py
python3 -O -W error -I -B verify_bq_stability.py
python3 -W error -I -B verify_bq_exact_blocks.py
python3 -O -W error -I -B verify_bq_exact_blocks.py
~~~

Each successful run ends with **PASS**. The programs use exact integer and rational arithmetic and include 62 and 68 named negative controls respectively, 130 in total. They test finite examples and identities. They do not compute the asymptotic constants or formalize the general theorems.

Build the PDF with Tectonic.

~~~
tectonic main.tex
~~~
