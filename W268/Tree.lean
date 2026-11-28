module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-!
# Auxiliary lemmas: distances along shortest walks and the centre of a tree

These lemmas are used in `Solution.lean` to prove Written on the Wall II Conjecture 268.
The three tree lemmas `dist_ne_of_adj`, `dist_adj_cases`, `eq_of_closer` and `farther` are copied
from the companion formalisation of WOWII Conjecture 380.
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace W268

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

/-! ### Distances in trees (from the WOWII 380 formalisation) -/

/-- In an acyclic graph every path is a shortest walk. -/
lemma length_eq_dist_of_isPath (hG : G.IsAcyclic) {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.length = G.dist u v := by
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  have hqp : q.IsPath := q.isPath_of_length_eq_dist hq
  have h := (hG.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hqp⟩
  have h2 : p = q := congrArg Subtype.val h
  rw [h2, hq]

/-- A walk through `w` is at least as long as the two distances through `w`. -/
lemma dist_add_dist_le_length [DecidableEq V] {u v w : V} (p : G.Walk u v)
    (hw : w ∈ p.support) : G.dist u w + G.dist w v ≤ p.length := by
  have h := congrArg Walk.length (p.take_spec hw)
  rw [Walk.length_append] at h
  have h1 := dist_le (p.takeUntil w hw)
  have h2 := dist_le (p.dropUntil w hw)
  omega

/-- In a tree, adjacent vertices are at different distances from any vertex. -/
lemma dist_ne_of_adj (hG : G.IsTree) {x y : V} (h : G.Adj x y) (z : V) :
    G.dist x z ≠ G.dist y z := by
  classical
  intro heq
  obtain ⟨P, hP⟩ := hG.connected.exists_walk_length_eq_dist x z
  have hPp : P.IsPath := P.isPath_of_length_eq_dist hP
  by_cases hyP : y ∈ P.support
  · have := dist_add_dist_le_length P hyP
    rw [dist_eq_one_iff_adj.mpr h] at this
    omega
  · have hpath : (Walk.cons h.symm P).IsPath := by
      rw [Walk.cons_isPath_iff]
      exact ⟨hPp, hyP⟩
    have := length_eq_dist_of_isPath hG.isAcyclic hpath
    simp only [Walk.length_cons] at this
    omega

/-- In a tree, of two adjacent vertices exactly one is closer to any given vertex. -/
lemma dist_adj_cases (hG : G.IsTree) {x y : V} (h : G.Adj x y) (z : V) :
    G.dist y z = G.dist x z + 1 ∨ G.dist x z = G.dist y z + 1 := by
  have h1 : G.dist y z ≤ G.dist y x + G.dist x z := hG.connected.dist_triangle
  have h2 : G.dist x z ≤ G.dist x y + G.dist y z := hG.connected.dist_triangle
  have hxy : G.dist x y = 1 := dist_eq_one_iff_adj.mpr h
  have hyx : G.dist y x = 1 := dist_eq_one_iff_adj.mpr h.symm
  have hne := dist_ne_of_adj hG h z
  omega

/-- In a tree, a vertex has at most one neighbour that is closer to a given vertex. -/
lemma eq_of_closer (hG : G.IsTree) {u w₁ w₂ z : V} (h₁ : G.Adj u w₁) (h₂ : G.Adj u w₂)
    (d₁ : G.dist w₁ z + 1 = G.dist u z) (d₂ : G.dist w₂ z + 1 = G.dist u z) : w₁ = w₂ := by
  obtain ⟨P, hP⟩ := hG.connected.exists_walk_length_eq_dist w₁ z
  obtain ⟨Q, hQ⟩ := hG.connected.exists_walk_length_eq_dist w₂ z
  have hc₁ : (Walk.cons h₁ P).IsPath :=
    (Walk.cons h₁ P).isPath_of_length_eq_dist (by simp [hP, d₁])
  have hc₂ : (Walk.cons h₂ Q).IsPath :=
    (Walk.cons h₂ Q).isPath_of_length_eq_dist (by simp [hQ, d₂])
  have h := (hG.isAcyclic.subsingleton_path u z).elim ⟨_, hc₁⟩ ⟨_, hc₂⟩
  have h' := congrArg (fun p : G.Path u z => (p : G.Walk u z).snd) h
  simpa using h'

/-- If `b` is a neighbour of `a` closer to `z`, every other neighbour `c` of `a` is farther. -/
lemma farther (hG : G.IsTree) {a b c z : V} (hb : G.Adj a b) (hc : G.Adj a c) (hbc : b ≠ c)
    (hcl : G.dist b z + 1 = G.dist a z) : G.dist c z = G.dist a z + 1 := by
  rcases dist_adj_cases hG hc z with h | h
  · exact h
  · exact absurd (eq_of_closer hG hb hc hcl h.symm) hbc

/-! ### Shortest walks -/

/-- Along a shortest walk, the distances from the two ends are exact. -/
lemma dist_getVert (hc : G.Connected) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist u (p.getVert i) = i ∧ G.dist (p.getVert i) v = p.length - i := by
  have h1 : G.dist u (p.getVert i) ≤ i := by
    have := dist_le (p.take i)
    simp only [Walk.take_length] at this
    omega
  have h2 : G.dist (p.getVert i) v ≤ p.length - i := by
    have := dist_le (p.drop i)
    simpa using this
  have h3 : G.dist u v ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) v := hc.dist_triangle
  omega

/-- Along a shortest walk, two vertices `j - i` apart are at distance at least `j - i`. -/
lemma le_dist_getVert (hc : G.Connected) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ p.length) :
    j - i ≤ G.dist (p.getVert i) (p.getVert j) := by
  have h1 := (dist_getVert hc p hp (i := i) (by omega)).1
  have h2 := (dist_getVert hc p hp hj).1
  have h3 : G.dist u (p.getVert j) ≤ G.dist u (p.getVert i) + G.dist (p.getVert i) (p.getVert j) :=
    hc.dist_triangle
  omega

/-! ### The centre of a tree -/

/-- In a tree, along a shortest walk, once the distance to `x` increases it keeps increasing. -/
lemma incr_step (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) (x : V)
    {i : ℕ} (hi : i + 2 ≤ p.length)
    (h : G.dist (p.getVert (i + 1)) x = G.dist (p.getVert i) x + 1) :
    G.dist (p.getVert (i + 2)) x = G.dist (p.getVert (i + 1)) x + 1 := by
  have a1 : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
  have a2 : G.Adj (p.getVert (i + 1)) (p.getVert (i + 2)) := p.adj_getVert_succ (by omega)
  have d0 := (dist_getVert hT.connected p hp (i := i) (by omega)).1
  have d2 := (dist_getVert hT.connected p hp (i := i + 2) (by omega)).1
  have hne : p.getVert i ≠ p.getVert (i + 2) := by
    intro e
    rw [e] at d0
    omega
  exact farther hT a1.symm a2 hne (by omega)

/-- Once increasing at step `j`, the distance to `x` increases at every later step. -/
lemma incr_from (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) (x : V)
    {j : ℕ} (hj : j + 1 ≤ p.length)
    (h : G.dist (p.getVert (j + 1)) x = G.dist (p.getVert j) x + 1) :
    ∀ m, j ≤ m → m + 1 ≤ p.length →
      G.dist (p.getVert (m + 1)) x = G.dist (p.getVert m) x + 1 := by
  intro m hm hmL
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m hjm ih => exact incr_step hT p hp x (by omega) (ih (by omega))

/-- **Centre of a tree.** Along a shortest walk `u = w₀, …, w_L = v` whose ends are at distance at
most `L` from every vertex, the vertex `wᵢ` is within `max i (L - i)` of every vertex. -/
lemma dist_getVert_le (hT : G.IsTree) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v)
    (hu : ∀ x, G.dist u x ≤ p.length) (hv : ∀ x, G.dist v x ≤ p.length) (x : V)
    {i : ℕ} (hi : i ≤ p.length) :
    G.dist (p.getVert i) x ≤ max i (p.length - i) := by
  set L := p.length with hL
  by_cases hA : ∃ j, j < i ∧ G.dist (p.getVert (j + 1)) x = G.dist (p.getVert j) x + 1
  · -- the distance increases from `i` on, so `dist (w_i) x = dist v x - (L - i) ≤ i`
    obtain ⟨j, hji, hj⟩ := hA
    have hinc := incr_from hT p hp x (by omega) hj
    have key : ∀ t, i + t ≤ L →
        G.dist (p.getVert (i + t)) x = G.dist (p.getVert i) x + t := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have := hinc (i + t) (by omega) (by omega)
        rw [show i + (t + 1) = i + t + 1 by omega, this, ih (by omega)]
        omega
    have hfin := key (L - i) (by omega)
    rw [show i + (L - i) = L by omega, Walk.getVert_length] at hfin
    have := hv x
    omega
  · -- the distance decreases up to `i`, so `dist (w_i) x = dist u x - i ≤ L - i`
    push Not at hA
    have hdec : ∀ j, j < i → G.dist (p.getVert j) x = G.dist (p.getVert (j + 1)) x + 1 := by
      intro j hj
      have hadj : G.Adj (p.getVert j) (p.getVert (j + 1)) := p.adj_getVert_succ (by omega)
      rcases dist_adj_cases hT hadj x with h | h
      · exact absurd h (hA j hj)
      · exact h
    have key : ∀ t, t ≤ i → G.dist (p.getVert 0) x = G.dist (p.getVert t) x + t := by
      intro t
      induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        rw [ih (by omega), hdec t (by omega)]
        omega
    have hfin := key i le_rfl
    rw [Walk.getVert_zero] at hfin
    have := hu x
    omega

end W268
