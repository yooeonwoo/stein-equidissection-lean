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
# Definitions for Stein's equidissection conjecture

The definitions used in the statements of the main theorems. They are repeated verbatim in
`Challenge.lean`.

* `areaForm`: the standard area form `ω` on `K²`.
* `dartSrc`, `dartsAt`, `IsTrivalent`, `IsFlow`, `IsVertexArea`: finite loopless trivalent
  multigraphs, flows on them, and the vertex areas `A_v` of a `K²`-valued flow.
* `triangle`, `triangleArea`, `IsEquidissection`: closed plane triangles, their areas, and
  dissections of a plane set into triangles of equal area.
* `leftNormal`, `IsOrientedBoundary`, `BalancedPolygon`: plane sets bounded by finitely many
  oriented segments, and Stein's balanced polygons.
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

end SteinEquidissection
