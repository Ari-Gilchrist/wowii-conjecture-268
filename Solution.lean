module

public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import W268.Dom
import Mathlib.Tactic

/-!
# Written on the Wall II, Conjecture 268: proof

The statement and definitions are identical to `Challenge.lean`; see `PROOF.md` for the informal
proof formalised here.

Let `k = γ_t(G)` and `r = rad(G)`.

* `W268.exists_adj_dist_le` gives two adjacent vertices `a`, `b` whose distance to every vertex is
  at most `k`. In particular `r ≤ k`, and if `r = k` then `a` and `b` are both centres.
* If `u` is a centre then `dist u v ≤ ecc u = r` for every `v`, so every nonzero distance between
  centres lies in `[1, r]` and `dist_avg(C) ≤ r`.
* If `r < k` then `dist_avg(C) ≤ r < k`. If `r = k` then `k ≥ 2` (a total dominating set has at
  least two vertices) and the pair `(a, b)` contributes a distance `1 < r`, so `dist_avg(C) < r`.
  Either way `dist_avg(C) < k`, i.e. `⌊1 + dist_avg(C)⌋ ≤ k`.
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

/-- An average of values bounded by `r` is bounded by `r`. -/
lemma avg_le {α : Type} (P : Finset α) (d : α → ℕ) (r : ℕ) (hd : ∀ p ∈ P, d p ≤ r) :
    (∑ p ∈ P, (d p : ℝ)) / (P.card : ℝ) ≤ r := by
  rcases Nat.eq_zero_or_pos P.card with h | h
  · rw [h]; simp
  · have hpos : (0 : ℝ) < P.card := by exact_mod_cast h
    rw [div_le_iff₀ hpos]
    calc (∑ p ∈ P, (d p : ℝ)) ≤ ∑ _p ∈ P, (r : ℝ) :=
          Finset.sum_le_sum fun p hp => by exact_mod_cast hd p hp
      _ = r * P.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- If moreover one value equals `1` and `r ≥ 2`, the average is strictly below `r`. -/
lemma avg_lt {α : Type} [DecidableEq α] (P : Finset α) (d : α → ℕ) (r : ℕ)
    (hd : ∀ p ∈ P, d p ≤ r) (q : α) (hq : q ∈ P) (hq1 : d q = 1) (hr : 2 ≤ r) :
    (∑ p ∈ P, (d p : ℝ)) / (P.card : ℝ) < r := by
  have hcard : 0 < P.card := Finset.card_pos.mpr ⟨q, hq⟩
  have hpos : (0 : ℝ) < P.card := by exact_mod_cast hcard
  rw [div_lt_iff₀ hpos]
  have hsplit : ∑ p ∈ P, (d p : ℝ) = (d q : ℝ) + ∑ p ∈ P.erase q, (d p : ℝ) :=
    (Finset.add_sum_erase P (fun p => (d p : ℝ)) hq).symm
  have hrest : ∑ p ∈ P.erase q, (d p : ℝ) ≤ r * (P.card - 1 : ℝ) := by
    calc ∑ p ∈ P.erase q, (d p : ℝ) ≤ ∑ _p ∈ P.erase q, (r : ℝ) :=
          Finset.sum_le_sum fun p hp => by exact_mod_cast hd p (Finset.mem_of_mem_erase hp)
      _ = r * (P.card - 1 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hq, mul_comm]
          push_cast [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hcard.ne')]
          ring
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  rw [hsplit, hq1]
  push_cast
  nlinarith

/-- **WOWII Conjecture 268.** For every connected graph `G` on at least two vertices,
`γ_t(G) ≥ ⌊1 + dist_avg(C)⌋`. -/
theorem conjecture268 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    ⌊1 + distAvgCenter G⌋ ≤ (totalDominationNumber G : ℤ) := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  -- a minimum total dominating set
  have hne : {k | ∃ D : Finset V, D.card = k ∧ ∀ v, ∃ u ∈ D, G.Adj v u}.Nonempty := by
    refine ⟨Finset.univ.card, Finset.univ, rfl, fun v => ?_⟩
    obtain ⟨w, hw⟩ := hG.preconnected.exists_adj_of_nontrivial v
    exact ⟨w, Finset.mem_univ _, hw⟩
  obtain ⟨D, hDk, hD⟩ := Nat.sInf_mem hne
  set k := totalDominationNumber G with hk
  have hDk' : D.card = k := hDk
  -- a total dominating set has at least two vertices
  have hk2 : 2 ≤ k := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    obtain ⟨u, hu, -⟩ := hD v
    obtain ⟨w, hw, huw⟩ := hD u
    have : u ≠ w := G.ne_of_adj huw
    rw [← hDk']
    exact Finset.one_lt_card.mpr ⟨u, hu, w, hw, this⟩
  -- two adjacent vertices of eccentricity at most `k`
  obtain ⟨a, b, hab, habk⟩ := W268.exists_adj_dist_le hG D hD
  rw [hDk'] at habk
  -- the radius as a natural number
  obtain ⟨c, hc⟩ := G.exists_eccent_eq_radius
  have hrad_ne : G.radius ≠ ⊤ := (radius_ne_top_iff).mpr hG
  set r := G.radius.toNat with hr
  have hradr : G.radius = (r : ℕ∞) := (ENat.natCast_toNat hrad_ne).symm
  -- every vertex has eccentricity at least `r`
  have hecc_ge : ∀ w, (r : ℕ∞) ≤ G.eccent w := fun w => hradr ▸ radius_le_eccent
  -- distances bounded by `k` give eccentricity at most `k`
  have hecc_le : ∀ w, (∀ x, G.dist w x ≤ k) → G.eccent w ≤ k := by
    intro w hw
    rw [eccent_le_iff]
    intro x
    rw [← (hG.preconnected w x).coe_dist_eq_edist]
    exact_mod_cast hw x
  -- `r ≤ k`
  have hrk : r ≤ k := by
    have h1 := hecc_ge a
    have h2 := hecc_le a (fun x => (habk x).1)
    exact_mod_cast h1.trans h2
  -- distances from a centre are at most `r`
  have hcen : ∀ u ∈ G.center, ∀ v, G.dist u v ≤ r := by
    intro u hu v
    have h1 : G.edist u v ≤ G.eccent u := edist_le_eccent
    rw [mem_center_iff] at hu
    rw [hu, hradr, ← (hG.preconnected u v).coe_dist_eq_edist] at h1
    exact_mod_cast h1
  -- it suffices to show `dist_avg(C) < k`
  rw [Int.floor_le_iff]
  suffices hA : distAvgCenter G < k by push_cast; linarith
  unfold distAvgCenter centerFinset
  dsimp only
  set P := ((Finset.univ.filter (· ∈ G.center)) ×ˢ (Finset.univ.filter (· ∈ G.center))).filter
    (fun p : V × V => G.dist p.1 p.2 ≠ 0) with hP
  have hd : ∀ p ∈ P, G.dist p.1 p.2 ≤ r := by
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    exact hcen p.1 hp.1.1 p.2
  rcases lt_or_eq_of_le hrk with hlt | heq
  · have := avg_le P (fun p => G.dist p.1 p.2) r hd
    have hlt' : (r : ℝ) < k := by exact_mod_cast hlt
    exact lt_of_le_of_lt this hlt'
  · -- `r = k`: the adjacent pair `(a, b)` consists of centres at distance `1`
    have hacen : a ∈ G.center := by
      rw [mem_center_iff, hradr]
      exact le_antisymm (heq ▸ hecc_le a (fun x => (habk x).1)) (hecc_ge a)
    have hbcen : b ∈ G.center := by
      rw [mem_center_iff, hradr]
      exact le_antisymm (heq ▸ hecc_le b (fun x => (habk x).2)) (hecc_ge b)
    have hab1 : G.dist a b = 1 := dist_eq_one_iff_adj.mpr hab
    have hmem : (a, b) ∈ P := by
      simp only [hP, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact ⟨⟨hacen, hbcen⟩, by omega⟩
    have := avg_lt P (fun p => G.dist p.1 p.2) r hd (a, b) hmem hab1 (by omega)
    rw [← heq]
    exact this

end WrittenOnTheWallII.GraphConjecture268
