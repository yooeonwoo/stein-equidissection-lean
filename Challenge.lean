/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Field.Lemmas
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import Mathlib.Topology.Algebra.Order.Field

@[expose] public section

/-!
# Stein's Equidissection Conjecture

An *equidissection* of a plane polygon is a dissection into triangles of equal area. Monsky
(1970) proved that a square has no equidissection into an odd number of triangles. A polygon is
*balanced* if, for every direction, the oriented boundary vectors parallel to that direction sum
to zero; centrally symmetric polygons and polyominoes are balanced. Stein (2000) conjectured that
no balanced polygon has an equidissection into an odd number of triangles.

Krachun (2026) proved Stein's conjecture. Following a reduction of Rudenko, the proof rests on a
cancellation theorem for flows on trivalent graphs with values in `K²`, where `K` is a field with
a discrete valuation whose residue field has characteristic `2`.

This file states

* `flow_cancellation_dvr`: Theorem 2 of the paper for a discrete valuation subring `O` of a field
  `K` whose residue field has characteristic `2` (the general form indicated in the remark of
  Section 3 of the paper);
* `flow_cancellation_numberField`: Theorem 2 of the paper in its literal form, for a number field
  `K` and a prime `p` of its ring of integers dividing `2`;
* `stein_equidissection`: Theorem 1 of the paper, Stein's equidissection conjecture;
* `monsky_square`: Monsky's theorem for the unit square, as a special case.

## Conventions

A finite multigraph is given by types `V` and `E` of vertices and edges and maps
`src dst : E → V`. An oriented edge (a *dart*) is a pair `(e, b) : E × Bool`. Valuations are
written multiplicatively, as in Mathlib: the paper's additive valuation `ν` and the valuation
`val` used here are related by `ν(x) > ν(y) ↔ val x < val y`. In particular the vertices of
minimal weight are the vertices `v` at which `val (A v)` is maximal.

The plane is `ℝ × ℝ` with its usual topology. Triangles are closed convex hulls of three points,
the interior and the boundary of a set are its topological interior and frontier.

*References:*
- D. Krachun, *A Proof of Stein's Equidissection Conjecture*, arXiv:2611.20240 (2026),
  https://arxiv.org/abs/2611.20240.
- D. Rudenko, *A property of trivalent graphs related to equidissections*, arXiv:1411.0285,
  https://arxiv.org/abs/1411.0285.
- S. Stein, *A generalized conjecture about cutting a polygon into triangles of equal areas*,
  Discrete Comput. Geom. **24** (2000), 141–145, https://doi.org/10.1007/s004540010021.
- P. Monsky, *On dividing a square into triangles*, Amer. Math. Monthly **77** (1970), 161–164,
  https://doi.org/10.1080/00029890.1970.11992441.
-/

namespace SteinEquidissection

/-- The standard area form `ω((x₁, y₁), (x₂, y₂)) = x₁ y₂ - x₂ y₁` on `K²`. -/
def areaForm {K : Type*} [CommRing K] (p q : K × K) : K :=
  p.1 * q.2 - q.1 * p.2

/-- A finite multigraph is given by two maps `src dst : E → V` sending an edge to its two
endpoints. An oriented edge (a *dart*) is a pair `(e, b) : E × Bool`; the dart `(e, false)` runs
from `src e` to `dst e` and the opposite dart `(e, true)` runs from `dst e` to `src e`.
`dartSrc src dst d` is the source vertex of the dart `d`. -/
def dartSrc {V E : Type*} (src dst : E → V) (d : E × Bool) : V :=
  if d.2 then dst d.1 else src d.1

/-- The finite set of darts (oriented edges) whose source is the vertex `v`. -/
def dartsAt {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V) (v : V) :
    Finset (E × Bool) :=
  Finset.univ.filter fun d => dartSrc src dst d = v

/-- The multigraph `(V, E, src, dst)` is loopless and trivalent: no edge joins a vertex to
itself, and every vertex is the source of exactly three darts. Multiple edges are allowed. -/
def IsTrivalent {V E : Type*} [Fintype E] [DecidableEq V] (src dst : E → V) : Prop :=
  (∀ e, src e ≠ dst e) ∧ ∀ v, (dartsAt src dst v).card = 3

/-- `f` is a flow on the multigraph `(V, E, src, dst)` with values in the abelian group `A`:
opposite darts carry opposite values, and at every vertex the values of the outgoing darts sum
to zero. -/
def IsFlow {V E A : Type*} [Fintype E] [DecidableEq V] [AddCommGroup A] (src dst : E → V)
    (f : E × Bool → A) : Prop :=
  (∀ e b, f (e, !b) = -f (e, b)) ∧ ∀ v, ∑ d ∈ dartsAt src dst v, f d = 0

/-- `A` is a choice of vertex areas for the `K²`-valued labelling `f`: for every vertex `v`,
`A v = ω(f d₁, f d₂)` for two distinct darts `d₁`, `d₂` with source `v`. For a flow on a trivalent
graph this determines `A v` up to sign, and every choice of signs is allowed. -/
def IsVertexArea {V E K : Type*} [Fintype E] [DecidableEq V] [CommRing K] (src dst : E → V)
    (f : E × Bool → K × K) (A : V → K) : Prop :=
  ∀ v, ∃ d₁ ∈ dartsAt src dst v, ∃ d₂ ∈ dartsAt src dst v, d₁ ≠ d₂ ∧ A v = areaForm (f d₁) (f d₂)

/-- The closed triangle in the plane `ℝ²` with vertices `T 0`, `T 1`, `T 2`: their convex hull. -/
def triangle (T : Fin 3 → ℝ × ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (Set.range T)

/-- The area `|det(T 1 - T 0, T 2 - T 0)| / 2` of the triangle with vertices `T 0`, `T 1`,
`T 2`. -/
noncomputable def triangleArea (T : Fin 3 → ℝ × ℝ) : ℝ :=
  |areaForm (T 1 - T 0) (T 2 - T 0)| / 2

/-- The triangles `T 0, …, T (n - 1)` form an equidissection of the set `P ⊆ ℝ²`: they are
nondegenerate (positive area), all have the same area, have pairwise disjoint interiors, and
their union is `P`. -/
def IsEquidissection (P : Set (ℝ × ℝ)) {n : ℕ} (T : Fin n → Fin 3 → ℝ × ℝ) : Prop :=
  (∀ i, 0 < triangleArea (T i)) ∧
  (∀ i j, triangleArea (T i) = triangleArea (T j)) ∧
  (∀ i j, i ≠ j → Disjoint (interior (triangle (T i))) (interior (triangle (T j)))) ∧
  ⋃ i, triangle (T i) = P

/-- The vector `w` rotated by a quarter turn counterclockwise; it points to the left of `w`. -/
def leftNormal (w : ℝ × ℝ) : ℝ × ℝ :=
  (-w.2, w.1)

/-- The oriented segments `a j → b j` form the oriented boundary of the plane set `P`:
the segments are nondegenerate, their union is the topological boundary of `P`, two different
segments meet in at most one point, and at every relative interior point `x` of a segment the set
`P` lies locally to the left and its complement locally to the right: moving from `x` a short
distance along the left normal of the segment stays in `P`, and moving a short distance along the
right normal leaves `P`. -/
def IsOrientedBoundary (P : Set (ℝ × ℝ)) {k : ℕ} (a b : Fin k → ℝ × ℝ) : Prop :=
  (∀ j, a j ≠ b j) ∧
  frontier P = ⋃ j, segment ℝ (a j) (b j) ∧
  (∀ i j, i ≠ j → (segment ℝ (a i) (b i) ∩ segment ℝ (a j) (b j)).Subsingleton) ∧
  ∀ j, ∀ x ∈ openSegment ℝ (a j) (b j), ∃ ε > 0, ∀ t : ℝ, 0 < t → t < ε →
    x + t • leftNormal (b j - a j) ∈ P ∧ x - t • leftNormal (b j - a j) ∉ P

/-- A balanced polygon (Stein's *special polygon*): a compact plane set `P` whose boundary is a
finite union of oriented segments, with `P` on their left, such that for every direction `u` the
oriented boundary vectors parallel to `u` sum to zero. Polygonal regions with holes or with
several components are allowed. -/
def BalancedPolygon (P : Set (ℝ × ℝ)) : Prop :=
  IsCompact P ∧ ∃ (k : ℕ) (a b : Fin k → ℝ × ℝ), IsOrientedBoundary P a b ∧
    ∀ u : ℝ × ℝ, u ≠ 0 → ∑ j with areaForm (b j - a j) u = 0, (b j - a j) = 0

open scoped Classical in
/-- **Theorem 2 of the paper, for a discrete valuation ring** (the general form indicated in the
remark of Section 3). Let `O` be a discrete valuation subring of a field `K` whose residue field
has characteristic `2`, let `f` be a `K²`-valued flow on a finite loopless trivalent multigraph
`(V, E, src, dst)`, and let `A` be a choice of vertex areas `A v = ± ω(f d₁, f d₂)`. Suppose
that not all `A v` vanish, and let `v₀` be a vertex of minimal weight, that is, with
`A v₀ ≠ 0` and `val (A v) ≤ val (A v₀)` for all `v`. Then the sum of `A v` over the vertices of
minimal weight has strictly larger additive valuation than `A v₀`, that is, strictly smaller
`val`. -/
theorem flow_cancellation_dvr {K : Type*} [Field K] (O : ValuationSubring K)
    [IsDiscreteValuationRing O] [CharP (IsLocalRing.ResidueField O) 2] {V E : Type*} [Fintype V]
    [Fintype E] [DecidableEq V] (src dst : E → V) (hΓ : IsTrivalent src dst)
    (f : E × Bool → K × K) (hf : IsFlow src dst f) (A : V → K) (hA : IsVertexArea src dst f A)
    (v₀ : V) (hv₀ : A v₀ ≠ 0) (hmin : ∀ v, O.valuation (A v) ≤ O.valuation (A v₀)) :
    O.valuation (∑ v with O.valuation (A v) = O.valuation (A v₀), A v) <
      O.valuation (A v₀) := by
  sorry

open scoped Classical in
/-- **Theorem 2 of the paper.** Let `K` be a number field, let `p` be a prime ideal of its ring
of integers dividing `2`, with valuation `p.valuation K`, let `f` be a `K²`-valued flow on a
finite loopless trivalent multigraph `(V, E, src, dst)`, and let `A` be a choice of vertex areas
`A v = ± ω(f d₁, f d₂)`. Suppose that not all `A v` vanish, and let `v₀` be a vertex of minimal
weight, that is, with `A v₀ ≠ 0` and `val (A v) ≤ val (A v₀)` for all `v`. Then the sum of
`A v` over the vertices of minimal weight has strictly larger `p`-adic additive valuation than
`A v₀`, that is, strictly smaller `val`. -/
theorem flow_cancellation_numberField {K : Type*} [Field K] [NumberField K]
    (p : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers K))
    (hp : (2 : NumberField.RingOfIntegers K) ∈ p.asIdeal) {V E : Type*} [Fintype V] [Fintype E]
    [DecidableEq V] (src dst : E → V) (hΓ : IsTrivalent src dst) (f : E × Bool → K × K)
    (hf : IsFlow src dst f) (A : V → K) (hA : IsVertexArea src dst f A) (v₀ : V)
    (hv₀ : A v₀ ≠ 0) (hmin : ∀ v, p.valuation K (A v) ≤ p.valuation K (A v₀)) :
    p.valuation K (∑ v with p.valuation K (A v) = p.valuation K (A v₀), A v) <
      p.valuation K (A v₀) := by
  sorry

/-- **Theorem 1 of the paper: Stein's equidissection conjecture.** If a balanced polygon `P` in
the plane is dissected into `n` triangles of equal area, then `n` is even. In other words, no
balanced polygon admits an equidissection into an odd number of triangles. -/
theorem stein_equidissection {P : Set (ℝ × ℝ)} (hP : BalancedPolygon P) {n : ℕ}
    (T : Fin n → Fin 3 → ℝ × ℝ) (hT : IsEquidissection P T) : Even n := by
  sorry

/-- **Monsky's theorem.** If the unit square `[0, 1] × [0, 1]` is dissected into `n` triangles of
equal area, then `n` is even. -/
theorem monsky_square {n : ℕ} (T : Fin n → Fin 3 → ℝ × ℝ)
    (hT : IsEquidissection (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) T) : Even n := by
  sorry

end SteinEquidissection
