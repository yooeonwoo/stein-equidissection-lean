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

public import SteinEquidissection

@[expose] public section

/-!
# Proved Solution

Supplies complete Lean 4 proofs of `SteinEquidissection.flow_cancellation_dvr`,
`SteinEquidissection.flow_cancellation_numberField`, `SteinEquidissection.stein_equidissection`
and `SteinEquidissection.monsky_square`, matching `Challenge.lean` verbatim. The proofs depend
only on `propext`, `Quot.sound` and `Classical.choice`.
-/

namespace SteinEquidissection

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
      O.valuation (A v₀) :=
  flow_cancellation_dvr_proved O hΓ hf hA v₀ hv₀ hmin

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
      p.valuation K (A v₀) :=
  flow_cancellation_numberField_proved p hp hΓ hf hA v₀ hv₀ hmin

/-- **Theorem 1 of the paper: Stein's equidissection conjecture.** If a balanced polygon `P` in
the plane is dissected into `n` triangles of equal area, then `n` is even. In other words, no
balanced polygon admits an equidissection into an odd number of triangles. -/
theorem stein_equidissection {P : Set (ℝ × ℝ)} (hP : BalancedPolygon P) {n : ℕ}
    (T : Fin n → Fin 3 → ℝ × ℝ) (hT : IsEquidissection P T) : Even n :=
  stein_equidissection_proved hP T hT

/-- **Monsky's theorem.** If the unit square `[0, 1] × [0, 1]` is dissected into `n` triangles of
equal area, then `n` is even. -/
theorem monsky_square {n : ℕ} (T : Fin n → Fin 3 → ℝ × ℝ)
    (hT : IsEquidissection (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) T) : Even n :=
  monsky_square_proved T hT

end SteinEquidissection
