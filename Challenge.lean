module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic


/-!
# Written on the Wall II, Conjecture 268

**Verbatim statement (WOWII #268, status O):**
> If G is a simple connected graph, then gamma_t(G) ≥ FLOOR[1+dist_avg(C)], where C is the set of
> center vertices.

**Source:** E. DeLaViña, *Written on the Wall II (Conjectures of Graffiti.pc)*,
http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html (conjecture 268).

Definitions, following the WOWII glossary:
* `gamma_t(G)` (definition 94, "total domination number"): the least size of a set `D` of vertices
  such that every vertex of the graph is adjacent to a vertex of `D`.
* The *center* `C` is the set of vertices of minimum eccentricity (Mathlib's `SimpleGraph.center`).
* `dist_avg(C)` (definition 61, "average distance between center vertices"): the average of all
  nonzero distances `dist(u,v)` with `u` and `v` in `C`. When there is no such nonzero distance
  (a single center) the average is taken to be `0`; this is the convention given by division by
  zero in `ℝ`.
* `FLOOR` (definition 22): the largest integer `≤ x`.

The graph has at least two vertices, so that `gamma_t(G)` is defined (a connected graph with one
vertex has no total dominating set).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture268

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The total domination number `γ_t(G)`: the least size of a set `D` such that every vertex is
adjacent to some vertex of `D` (and `0` if no such set exists). -/
noncomputable def totalDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, G.Adj v u}

/-- The center of `G` as a finite set: the vertices of minimum eccentricity. -/
noncomputable def centerFinset (G : SimpleGraph V) : Finset V := by
  classical exact univ.filter (· ∈ G.center)

/-- `dist_avg(C)` (WOWII definition 61): the average of all nonzero distances `dist(u,v)` with
`u, v` in the center `C` (taken over ordered pairs; `0` if there is no such pair). -/
noncomputable def distAvgCenter (G : SimpleGraph V) : ℝ := by
  classical exact
    let P := (centerFinset G ×ˢ centerFinset G).filter (fun p => G.dist p.1 p.2 ≠ 0)
    (∑ p ∈ P, (G.dist p.1 p.2 : ℝ)) / (P.card : ℝ)

/-- **WOWII Conjecture 268.** For every connected graph `G` on at least two vertices,
`γ_t(G) ≥ ⌊1 + dist_avg(C)⌋`. -/
theorem conjecture268 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ⌊1 + distAvgCenter G⌋ ≤ (totalDominationNumber G : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture268
