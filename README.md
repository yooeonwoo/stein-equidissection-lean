# Stein's Equidissection Conjecture in Lean 4

A complete, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of the main results of D. Krachun, *A Proof of Stein's Equidissection Conjecture* ([arXiv:2611.20240](https://arxiv.org/abs/2611.20240)): the cancellation theorem for $K^2$-valued flows on trivalent graphs (Theorem 2) and Stein's conjecture that no balanced polygon can be dissected into an odd number of triangles of equal area (Theorem 1). Monsky's theorem for the square is derived as a special case.

> **Theorem 2, discrete valuation rings (`SteinEquidissection.flow_cancellation_dvr`).**
> Let $\mathcal O$ be a discrete valuation ring with fraction field $K$ and residue field of characteristic $2$, with valuation $\nu$. Let $f$ be a $K^2$-valued flow on a finite loopless trivalent multigraph, put $A_v = \pm\,\omega(f(e_1), f(e_2))$ for two of the oriented edges $e_1, e_2$ leaving $v$, and $m = \min_v \nu(A_v)$. If $m < \infty$, then
> $$\nu\Bigl(\sum_{v\,:\,\nu(A_v) = m} A_v\Bigr) > m.$$

> **Theorem 2, number fields (`SteinEquidissection.flow_cancellation_numberField`).**
> The same statement for a number field $K$, a prime $\mathfrak p$ of $\mathcal O_K$ dividing $2$, and $\nu = \nu_{\mathfrak p}$. This is Theorem 2 of the paper verbatim.

> **Theorem 1, Stein's conjecture (`SteinEquidissection.stein_equidissection`).**
> If a balanced polygon in $\mathbb R^2$ is dissected into $n$ triangles of equal area, then $n$ is even.

> **Monsky's theorem (`SteinEquidissection.monsky_square`).**
> If the unit square $[0,1] \times [0,1]$ is dissected into $n$ triangles of equal area, then $n$ is even.

All four statements are proved with no hypotheses beyond those shown, and depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.

## Definitions (`Challenge.lean`, `SteinEquidissection/Defs.lean`)

| Paper | Lean | Meaning |
| --- | --- | --- |
| area form $\omega$ | `areaForm p q` | `p.1 * q.2 - q.1 * p.2` on `K × K` |
| finite multigraph $\Gamma = (V, E)$ | `src dst : E → V` | finite types `V`, `E`; the edge `e` joins `src e` and `dst e` |
| oriented edge | `d : E × Bool` | `(e, false)` runs from `src e` to `dst e`, `(e, true)` back; `dartSrc src dst d` is its source and `dartsAt src dst v` the finite set of oriented edges leaving `v` |
| loopless trivalent graph | `IsTrivalent src dst` | `src e ≠ dst e` for every edge, and `(dartsAt src dst v).card = 3` for every vertex |
| flow with values in $A$ | `IsFlow src dst f` | `f (e, !b) = -f (e, b)`, and `∑ d ∈ dartsAt src dst v, f d = 0` at every vertex |
| $A_v$, up to sign | `IsVertexArea src dst f A` | for every `v` there are distinct `d₁, d₂ ∈ dartsAt src dst v` with `A v = areaForm (f d₁) (f d₂)`; every choice of signs is allowed |
| $\nu(x) > \nu(y)$ | `val x < val y` | Mathlib valuations are multiplicative: `O.valuation` for `O : ValuationSubring K`, and `p.valuation K` for `p : HeightOneSpectrum (𝓞 K)` |
| $\min_v \nu(A_v) < \infty$, attained at $v_0$ | `A v₀ ≠ 0` and `∀ v, val (A v) ≤ val (A v₀)` | the vertices of minimal weight are those with `val (A v) = val (A v₀)` |
| closed triangle | `triangle T` | `convexHull ℝ (Set.range T)` for `T : Fin 3 → ℝ × ℝ` |
| area of a triangle | `triangleArea T` | `\|areaForm (T 1 - T 0) (T 2 - T 0)\| / 2` |
| equidissection of $P$ into $n$ triangles | `IsEquidissection P T` | `T : Fin n → Fin 3 → ℝ × ℝ`; all areas positive and equal, `interior (triangle (T i))` pairwise disjoint, `⋃ i, triangle (T i) = P` |
| polygon with oriented boundary | `IsOrientedBoundary P a b` | segments `a j → b j` with `a j ≠ b j`; `frontier P = ⋃ j, segment ℝ (a j) (b j)`; two different segments meet in at most one point; at every relative interior point `x` of a segment, `x + t • leftNormal (b j - a j) ∈ P` and `x - t • leftNormal (b j - a j) ∉ P` for all small `t > 0` |
| balanced polygon | `BalancedPolygon P` | `P` is compact and has an oriented boundary such that for every `u ≠ 0` the vectors `b j - a j` with `areaForm (b j - a j) u = 0` sum to zero |

Here `leftNormal w = (-w.2, w.1)` is `w` rotated a quarter turn counterclockwise. The plane is `ℝ × ℝ` with its usual topology, and `interior`, `frontier`, `segment`, `openSegment` and `convexHull` are Mathlib's. Nothing in the definition of a balanced polygon refers to a triangulation or to a graph: it is the classical notion (Stein's *special polygon*), stated for a compact set whose topological boundary is a finite union of non-overlapping oriented segments with the set on their left. Polygonal regions with holes or with several components are included, so the formal theorem is slightly more general than the conjecture for simple polygons.

The condition that two boundary segments meet in at most one point cannot be dropped: without it a boundary segment could be listed twice, and the truncated equilateral triangle with side lengths $2,1,2,1,2,1$, which is a union of $13$ congruent equilateral triangles, would count as balanced.

**Sanity checks (`SteinEquidissection/Examples.lean`, `SteinEquidissection/Square.lean`).** The unit square is a balanced polygon (`balancedPolygon_unitSquare`) and has an equidissection into two triangles (`isEquidissection_unitSquare_two`), so the hypotheses of Theorem 1 are satisfiable and its conclusion is sharp. A nondegenerate triangle is not a balanced polygon (`not_balancedPolygon_triangle`), so the hypothesis is a genuine restriction. The theta graph (two vertices joined by three edges) is loopless and trivalent and carries the flow with labels $a, b, -(a+b)$ for any $a, b \in K^2$ (`isTrivalent_theta`, `isFlow_theta`); for it Theorem 2 says that $2\,\omega(a,b)$ has larger valuation than $\omega(a,b)$ (`valuation_add_self_lt`).

## Proof Architecture (`SteinEquidissection/`, 3,877 lines)

Throughout, $\mathcal O$ is a discrete valuation ring with uniformiser $\pi$, fraction field $K$ and residue characteristic $2$. In Lean this is a field with a valuation `val` and an element `π` such that `val π < 1`, every nonzero value is an integral power of `val π` (`IsDiscreteAt`), and `val 2 < 1`; the subgroup `lvl val π m` is $\pi^m \mathcal O$.

1. **Lifting a residue flow (`Lift.lean`, Proposition 5).** `exists_flow_lift`: an antisymmetric labelling of the oriented edges of a finite multigraph by elements of an abelian group $A$, with divergences in a subgroup $A'$, is congruent modulo $A'$ to an $A$-valued flow. The proof is elementary, by induction on the number of non-loop edges: contract an edge, lift on the contracted graph, and correct the value on the contracted edge.
2. **Rank-two lattices, concretely (`Valued.lean`).** A lattice $L \subseteq \mathcal O^2$ with $L \not\subseteq \pi \mathcal O^2$ and $\nu(\det L) = m$ is $\mathcal O a + \pi^m \mathcal O^2 = \{w : \omega(a, w) \in \pi^m \mathcal O\}$ for a primitive vector $a$, and two primitive vectors give the same lattice exactly when $\omega(a, a') \in \pi^m \mathcal O$. This equivalence relation (`primSetoid`), a representative of each class (`primRep`) and a complementary vector with $\omega(a, b) = 1$ (`compl`) replace the Smith normal form of the paper.
3. **The cancellation theorem for arbitrary degrees (`FlowGeneral.lean`, Proposition 3 and the proof of Theorem 2).** For a flow $f$ on any finite multigraph and an injective ranking $r$ of the oriented edges, let `ordArea v` be the sum of $\omega(f(d), f(d'))$ over the pairs of oriented edges $d, d'$ leaving $v$ with $r(d) < r(d')$; at a trivalent vertex this is $\pm A_v$. `sum_ordArea_mem_lvl`: if $\omega(f(d), f(d')) \in \pi^m \mathcal O$ for all pairs of oriented edges with a common source, then the sum of `ordArea v` over the vertices where some pair has valuation exactly $m$ lies in $\pi^{m+1} \mathcal O$. The proof is the induction on $m$ of the paper for flows with values in $\mathcal O^2$:
   - vertices with a primitive label are handled by the residue quadratic form $q(s_1, s_2) = s_1 s_2$ in the adapted basis of their lattice, using $B(s,t) \equiv q(s) + q(t) + q(s+t)$ in characteristic $2$; the two oriented edges of each edge cancel (`ClassData.ordArea_add_mem`, `ClassData.edge_mem`, `ClassData.sum_touched_mem`);
   - the remaining vertices are handled by subtracting a lifted residue flow supported on the edges with primitive labels and dividing by $\pi$ (`exists_cleared`), which lowers $m$ by $2$.
4. **Theorem 2 (`FlowTheorem.lean`).** At a trivalent vertex every $\omega(f(d), f(d'))$ is $0$ or $\pm A_v$ and `ordArea v` $= \pm A_v$ (`areaForm_of_card_three`, `rankedSum_of_card_three`); changing a sign changes the sum by a multiple of $2 A_v$. This gives `flow_cancellation_of_isDiscreteAt`, and then the two compared statements, since the valuation of a discrete valuation subring and the adic valuation at a height-one prime of a Dedekind domain are discrete (`exists_isDiscreteAt_valuationSubring`, `exists_isDiscreteAt_adic`).
5. **Parity from balanced sides (`SideGraph.lean`).** `even_of_balanced_sides`: let $n$ triangles have side vectors $W_{i,0} + W_{i,1} + W_{i,2} = 0$ with $\omega(W_{i,0}, W_{i,1}) = D \ne 0$, and suppose the $3n$ sides are divided into classes of pairwise parallel vectors, each with sum zero. Then $n$ is even. The flow graph has the triangles and the classes as vertices and one edge per side, from its triangle to its class; the class vertices have arbitrary degree and parallel labels, so step 3 applies with $\sum A_v = \pm D \pm \dots \pm D \equiv nD$.
6. **Specialisation to a number field (`Specialization.lean`).** Finitely many real numbers generate a finitely generated $\mathbb Q$-algebra $R \subseteq \mathbb R$; by Zariski's lemma (`finite_of_finite_type_of_isJacobsonRing`) the quotient of $R$ by a maximal ideal is a number field, and a prime above $2$ gives a discrete valuation with residue characteristic $2$ (`exists_specialization`). The hypotheses of step 5 are polynomial identities, and $D \ne 0$ survives because $D^{-1} \in R$, so step 5 holds for real side vectors (`even_of_balanced_sides_real`).
7. **Triangles and germs (`Triangle.lean`, `Germ.lean`, `Sides.lean`).** A positively oriented triangle is the intersection of the three closed half-planes to the left of its sides (`mem_triangle_iff`). For a direction $u$ with left normal $N$ and a point $x$, compare whether a set contains $x + \tau N$, respectively $x - \tau N$, for all small $\tau > 0$. At a generic point $x$ this difference is, for a triangle, the sum of the signed indicators of its sides through $x$ parallel to $u$ (`triangle_germ_identity`); for a union of triangles with disjoint interiors it is additive (`germ_iUnion_eq_sum`); and for a set with an oriented boundary it is the sum of the signed indicators of the boundary segments (`boundary_germ_identity`).
8. **The sides of an equidissection are balanced (`LineSum.lean`).** Integrating the identity of step 7 along a line shows that on every line the counterclockwise side vectors of the triangles and the oriented boundary vectors of the polygon have the same sum (`sum_sides_on_line`). Summing over the lines in a given direction, the side vectors of the triangles parallel to that direction sum to zero if the polygon is balanced (`sum_sides_parallel_eq_zero`).
9. **Theorem 1 and Monsky's theorem (`Main.lean`, `Square.lean`).** After orienting the triangles counterclockwise, steps 8 and 6 give `stein_equidissection_proved`. The four sides of the unit square form a balanced oriented boundary (`balancedPolygon_unitSquare`), which gives `monsky_square_proved`.

### Differences from the paper

The compared statements are those of the paper. The proof of Theorem 2 follows the paper, in a concrete form and for vertices of arbitrary degree. The reduction of Theorem 1 to Theorem 2 is organised differently.

- **No degenerate triangles.** The paper subdivides the sides of the triangles at all vertices and at the points needed to pair the boundary segments, and adds degenerate triangles to obtain a trivalent graph. Here the only geometric input is the identity of step 8, and the flow graph of step 5 has one vertex per direction class instead; this needs the cancellation theorem for vertices of arbitrary degree (step 3), whose proof is the same induction.
- **No Tarski–Seidenberg.** The paper reduces to algebraic coordinates by the Tarski–Seidenberg principle (Proposition 6), or alternatively by a Gauss valuation on the field generated by the coordinates. Here the coordinates are specialised to a number field by Zariski's lemma (step 6).
- **Lattices.** Rank-two lattices appear only through primitive vectors (step 2); Proposition 3 is the statement `ClassData.sum_touched_mem`, summed over all lattices at once.

## Verification

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- **Axioms:** Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`); zero `sorry`, zero `native_decide`
- **Checks:** `lake build`, `lake env leanchecker Solution`, `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, and the Palomar Comparator preflight (`scripts/verify-comparator.sh`, run in CI)

## References

- D. Krachun, *A Proof of Stein's Equidissection Conjecture*, arXiv:2611.20240 [math.CO] (2026), https://arxiv.org/abs/2611.20240.
- D. Rudenko, *A property of trivalent graphs related to equidissections*, arXiv:1411.0285 [math.CO], https://arxiv.org/abs/1411.0285.
- S. Stein, *A generalized conjecture about cutting a polygon into triangles of equal areas*, Discrete Comput. Geom. **24** (2000), 141–145, https://doi.org/10.1007/s004540010021.
- P. Monsky, *On dividing a square into triangles*, Amer. Math. Monthly **77** (1970), 161–164, https://doi.org/10.1080/00029890.1970.11992441.

## License

Apache-2.0 (see `LICENSE`).
