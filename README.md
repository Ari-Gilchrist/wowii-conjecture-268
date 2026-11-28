# Written on the Wall II, Conjecture 268: proof, verified in Lean 4

**Conjecture 268.** Posed by Graffiti.pc and listed with status O in E. DeLaViña's *Written on the Wall II*:

> If G is a simple connected graph, then γ_t(G) ≥ FLOOR[1 + dist_avg(C)], where C is the set of center vertices.

Here:

- γ_t is the total domination number.
- C is the center (the vertices of minimum eccentricity).
- dist_avg(C) is the average of the nonzero distances between center vertices (WOWII definition 61), taken as 0 when there is a single center.

This repository proves the conjecture, both on paper (`PROOF.md`) and in Lean 4 with Mathlib (`Solution.lean`).

## Outline of the proof

Write k = γ_t(G) and r = rad(G).

1. **Key lemma.** If D is a total dominating set of a connected graph, there are two *adjacent* vertices whose distance to every vertex is at most |D|. This refines the known bound rad ≤ γ_t.
   - Pass to a spanning tree T in which D is still totally dominating.
   - In a tree, a vertex dominates at most two vertices of a geodesic, so diam(T) + 1 ≤ 2|D|.
   - On a diametral path of a tree, the distance to a fixed vertex is unimodal. So the vertex at position i has eccentricity at most max(i, d − i), and the two middle vertices work.
2. **Centres are within r of everything,** so dist_avg(C) ≤ r.
3. **Conclusion.**
   - If r < k, then dist_avg(C) ≤ r < k.
   - If r = k, then k ≥ 2 and the two adjacent vertices from the key lemma are both centres. Their distance 1 < r pulls the average strictly below r.
   - Either way dist_avg(C) < k, which is exactly ⌊1 + dist_avg(C)⌋ ≤ k.

## Lean formalisation

| File | Contents |
|---|---|
| `Challenge.lean` | Statement and definitions, with the proof deliberately omitted (Palomar's challenge format); the proof is in `Solution.lean` |
| `Solution.lean` | The complete proof |
| `W268/Tree.lean` | Distances along shortest walks; the centre of a tree via unimodality |
| `W268/Dom.lean` | Spanning trees keeping a total dominating set; the path-counting bound; the key lemma |

The Lean development uses Lean 4 v4.36.0 and Mathlib. It contains no `sorry`, and its only axioms are `propext`, `Classical.choice` and `Quot.sound`. Build with `lake build`.

## Checks

An exhaustive computer check covered all connected graphs with at most 10 vertices (11.7 million graphs), under two readings of dist_avg(C).

## Credit

The proof and the Lean formalisation were found and written by Claude Opus 5.5 (Anthropic), working as an agent in Claude Code under the direction of Ari Gilchrist.
