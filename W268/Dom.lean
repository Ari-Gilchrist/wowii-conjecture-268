module

public import W268.Tree
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Total domination, spanning trees and two adjacent vertices of small eccentricity

The main result is `exists_adj_dist_le`: in a connected graph with at least two vertices and a
total dominating set `D`, there are two adjacent vertices whose distance to every vertex is at
most `|D|`.

The proof passes to a spanning tree `T` in which `D` is still a total dominating set, bounds the
diameter `d` of `T` by `d + 1 ≤ 2|D|` (each vertex dominates at most two vertices of a diametral
path of a triangle-free graph), and takes the two middle vertices of a diametral path of `T`
(`W268.dist_getVert_le`).
-/

@[expose] public section

set_option linter.unusedSectionVars false

namespace W268

open SimpleGraph Finset

variable {V : Type} {G : SimpleGraph V}

/-- An acyclic graph has no triangle. -/
lemma no_triangle (hA : G.IsAcyclic) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (hbc : G.Adj b c) : False := by
  classical
  exact hA.cliqueFree_three {a, b, c} (is3Clique_triple_iff.mpr ⟨hab, hac, hbc⟩)

/-- **Path counting.** If `D` is a total dominating set of a connected acyclic graph and `p` is a
shortest walk, then `length p + 1 ≤ 2 |D|`. -/
lemma length_add_one_le (hA : G.IsAcyclic) (hc : G.Connected) (D : Finset V)
    (hD : ∀ v, ∃ u ∈ D, G.Adj v u) {u v : V} (p : G.Walk u v) (hp : p.length = G.dist u v) :
    p.length + 1 ≤ 2 * D.card := by
  classical
  choose g hgD hgA using hD
  set f : ℕ → V := fun i => g (p.getVert i) with hf
  set s := Finset.range (p.length + 1) with hs
  -- two indices with the same dominator are exactly two apart
  have diff2 : ∀ i ∈ s, ∀ l ∈ s, f i = f l → i < l → l = i + 2 := by
    intro i hi l hl hil hlt
    simp only [hs, Finset.mem_range] at hi hl
    have hxi : G.Adj (p.getVert i) (f i) := hgA _
    have hxl : G.Adj (p.getVert l) (f i) := by rw [hil]; exact hgA _
    have hd : G.dist (p.getVert i) (p.getVert l) ≤ 2 := by
      have h1 : G.dist (p.getVert i) (p.getVert l) ≤
          G.dist (p.getVert i) (f i) + G.dist (f i) (p.getVert l) := hc.dist_triangle
      rw [dist_eq_one_iff_adj.mpr hxi, dist_eq_one_iff_adj.mpr hxl.symm] at h1
      exact h1
    have hle := le_dist_getVert hc p hp (i := i) (j := l) hlt.le (by omega)
    rcases (show l = i + 1 ∨ l = i + 2 by omega) with h | h
    · subst h
      have hadj : G.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
      exact (no_triangle hA hxi.symm hxl.symm hadj).elim
    · exact h
  have hfib : ∀ b ∈ s.image f, #{a ∈ s | f a = b} ≤ 2 := by
    intro b _
    by_contra hcon
    push Not at hcon
    obtain ⟨a₁, a₂, a₃, h₁, h₂, h₃, h12, h13, h23⟩ := Finset.two_lt_card_iff.mp hcon
    simp only [Finset.mem_filter] at h₁ h₂ h₃
    have k : ∀ i l, i ∈ ({a ∈ s | f a = b} : Finset ℕ) → l ∈ ({a ∈ s | f a = b} : Finset ℕ) →
        i < l → l = i + 2 := by
      intro i l hi hl hlt
      simp only [Finset.mem_filter] at hi hl
      exact diff2 i hi.1 l hl.1 (hi.2.trans hl.2.symm) hlt
    have m₁ : a₁ ∈ ({a ∈ s | f a = b} : Finset ℕ) := Finset.mem_filter.mpr h₁
    have m₂ : a₂ ∈ ({a ∈ s | f a = b} : Finset ℕ) := Finset.mem_filter.mpr h₂
    have m₃ : a₃ ∈ ({a ∈ s | f a = b} : Finset ℕ) := Finset.mem_filter.mpr h₃
    have e12 := k a₁ a₂ m₁ m₂; have e21 := k a₂ a₁ m₂ m₁
    have e13 := k a₁ a₃ m₁ m₃; have e31 := k a₃ a₁ m₃ m₁
    have e23 := k a₂ a₃ m₂ m₃; have e32 := k a₃ a₂ m₃ m₂
    omega
  have h1 := Finset.card_le_mul_card_image s 2 hfib
  have himg : s.image f ⊆ D := by
    intro y hy
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hy
    exact hgD _
  have h2 := Finset.card_le_card himg
  have hsc : s.card = p.length + 1 := by simp [hs]
  omega

/-- **A spanning tree keeping a total dominating set.** If `D` is a total dominating set of a
connected graph `G`, then `G` has a spanning tree in which `D` is still a total dominating set. -/
lemma exists_isTree_tds [DecidableEq V] [Fintype V] (hG : G.Connected) (D : Finset V)
    (hD : ∀ v, ∃ u ∈ D, G.Adj v u) : ∃ T ≤ G, T.IsTree ∧ ∀ v, ∃ u ∈ D, T.Adj v u := by
  classical
  -- the graph of edges inside `D`
  let GD : SimpleGraph V :=
    { Adj := fun a b => G.Adj a b ∧ a ∈ D ∧ b ∈ D
      symm := ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun a h => G.loopless.irrefl a h.1⟩ }
  obtain ⟨F, hFle, hFac, hFr⟩ := GD.exists_isAcyclic_reachable_eq_le
  -- every vertex of `D` has an `F`-neighbour in `D`
  have hFD : ∀ x ∈ D, ∃ y ∈ D, F.Adj x y := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hD x
    have hr : F.Reachable x y := by
      rw [hFr]; exact (show GD.Adj x y from ⟨hxy, hx, hy⟩).reachable
    obtain ⟨q⟩ := hr
    have hne : x ≠ y := G.ne_of_adj hxy
    have hq : ¬ q.Nil := Walk.not_nil_of_ne hne
    have hadj := q.adj_snd hq
    exact ⟨q.snd, (hFle hadj).2.2, hadj⟩
  -- a dominator in `D` for every vertex
  choose g hgD hgA using hD
  -- `H S`: the forest `F` together with the pendant edges `v — g v` for `v ∈ S`
  let H : Finset V → SimpleGraph V := fun S =>
    { Adj := fun a b => F.Adj a b ∨ (a ∈ S ∧ a ∉ D ∧ b = g a) ∨ (b ∈ S ∧ b ∉ D ∧ a = g b)
      symm := ⟨fun a b h => by
        rcases h with h | h | h
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr h)
        · exact Or.inr (Or.inl h)⟩
      loopless := ⟨fun a h => by
        rcases h with h | ⟨_, haD, hb⟩ | ⟨_, haD, hb⟩
        · exact F.loopless.irrefl a h
        · exact haD (hb ▸ hgD a)
        · exact haD (hb ▸ hgD a)⟩ }
  have hHle : ∀ S, H S ≤ G := by
    intro S a b h
    rcases h with h | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact (hFle h).1
    · exact hgA a
    · exact (hgA b).symm
  have hHac : ∀ S, (H S).IsAcyclic := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : H ∅ = F := by
        ext a b
        simp [H]
      rw [this]; exact hFac
    | @insert v S hvS ih =>
      by_cases hvD : v ∈ D
      · have : H (insert v S) = H S := by
          ext a b
          simp only [H, Finset.mem_insert]
          constructor
          · rintro (h | ⟨ha, haD, hb⟩ | ⟨hb, hbD, ha⟩)
            · exact Or.inl h
            · rcases ha with rfl | ha
              · exact absurd hvD haD
              · exact Or.inr (Or.inl ⟨ha, haD, hb⟩)
            · rcases hb with rfl | hb
              · exact absurd hvD hbD
              · exact Or.inr (Or.inr ⟨hb, hbD, ha⟩)
          · rintro (h | ⟨ha, haD, hb⟩ | ⟨hb, hbD, ha⟩)
            · exact Or.inl h
            · exact Or.inr (Or.inl ⟨Or.inr ha, haD, hb⟩)
            · exact Or.inr (Or.inr ⟨Or.inr hb, hbD, ha⟩)
        rw [this]; exact ih
      · have heq : H (insert v S) = H S ⊔ edge v (g v) := by
          have hne : v ≠ g v := fun h => hvD (h ▸ hgD v)
          ext a b
          simp only [H, Finset.mem_insert, sup_adj, edge_adj]
          constructor
          · rintro (h | ⟨ha, haD, hb⟩ | ⟨hb, hbD, ha⟩)
            · exact Or.inl (Or.inl h)
            · rcases ha with rfl | ha
              · exact Or.inr ⟨Or.inl ⟨rfl, hb⟩, hb ▸ hne⟩
              · exact Or.inl (Or.inr (Or.inl ⟨ha, haD, hb⟩))
            · rcases hb with rfl | hb
              · exact Or.inr ⟨Or.inr ⟨ha, rfl⟩, ha ▸ hne.symm⟩
              · exact Or.inl (Or.inr (Or.inr ⟨hb, hbD, ha⟩))
          · rintro (h | h)
            · rcases h with h | ⟨ha, haD, hb⟩ | ⟨hb, hbD, ha⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl ⟨Or.inr ha, haD, hb⟩)
              · exact Or.inr (Or.inr ⟨Or.inr hb, hbD, ha⟩)
            · rcases h with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩
              · exact Or.inr (Or.inl ⟨Or.inl rfl, hvD, rfl⟩)
              · exact Or.inr (Or.inr ⟨Or.inl rfl, hvD, rfl⟩)
        -- `v` is isolated in `H S`, hence not reachable from `g v`
        have hiso : ∀ w, ¬ (H S).Adj v w := by
          rintro w (h | ⟨hv, _, _⟩ | ⟨_, hwD, hvw⟩)
          · exact hvD (hFle h).2.1
          · exact hvS hv
          · exact hvD (hvw ▸ hgD w)
        have hnr : ¬ (H S).Reachable v (g v) := by
          rintro ⟨q⟩
          have hne : v ≠ g v := fun h => hvD (h ▸ hgD v)
          exact hiso _ (q.adj_snd (Walk.not_nil_of_ne hne))
        rw [heq]
        exact ih.sup_edge_of_not_reachable hnr
  obtain ⟨T, hHT, hTG, hT⟩ :=
    hG.exists_isTree_le_of_le_of_isAcyclic (hHle (univ \ D)) (hHac (univ \ D))
  refine ⟨T, hTG, hT, fun v => ?_⟩
  by_cases hv : v ∈ D
  · obtain ⟨y, hy, hxy⟩ := hFD v hv
    exact ⟨y, hy, hHT (Or.inl hxy)⟩
  · exact ⟨g v, hgD v, hHT (Or.inr (Or.inl ⟨by simp [hv], hv, rfl⟩))⟩

/-- **Two adjacent vertices of small eccentricity.** In a connected graph with at least two
vertices, if `D` is a total dominating set then there are adjacent vertices `a`, `b` with
`dist a x ≤ |D|` and `dist b x ≤ |D|` for every vertex `x`. -/
lemma exists_adj_dist_le [DecidableEq V] [Fintype V] [Nontrivial V] (hG : G.Connected)
    (D : Finset V) (hD : ∀ v, ∃ u ∈ D, G.Adj v u) :
    ∃ a b, G.Adj a b ∧ ∀ x, G.dist a x ≤ D.card ∧ G.dist b x ≤ D.card := by
  classical
  obtain ⟨T, hTG, hT, hTD⟩ := exists_isTree_tds hG D hD
  have hfin : T.ediam ≠ ⊤ := (connected_iff_ediam_ne_top).mp hT.connected
  obtain ⟨u, v, huv⟩ := T.exists_dist_eq_diam
  obtain ⟨p, hp⟩ := hT.connected.exists_walk_length_eq_dist u v
  have hdiam : ∀ x y, T.dist x y ≤ p.length := by
    intro x y; rw [hp, huv]; exact dist_le_diam hfin
  have hpos : p.length ≠ 0 := by
    rw [hp, huv]; exact (connected_iff_diam_ne_zero).mp hT.connected
  have hcount := length_add_one_le hT.isAcyclic hT.connected D hTD p hp
  set L := p.length with hL
  set i := L / 2 with hi
  have hiL : i + 1 ≤ L := by omega
  have hab : T.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ (by omega)
  refine ⟨p.getVert i, p.getVert (i + 1), hTG hab, fun x => ⟨?_, ?_⟩⟩
  · have h1 := dist_getVert_le hT p hp (fun y => hdiam u y) (fun y => hdiam v y) x (i := i)
      (by omega)
    have h2 : G.dist (p.getVert i) x ≤ T.dist (p.getVert i) x :=
      (hT.connected _ _).dist_anti hTG
    have : max i (L - i) ≤ D.card := by omega
    omega
  · have h1 := dist_getVert_le hT p hp (fun y => hdiam u y) (fun y => hdiam v y) x
      (i := i + 1) hiL
    have h2 : G.dist (p.getVert (i + 1)) x ≤ T.dist (p.getVert (i + 1)) x :=
      (hT.connected _ _).dist_anti hTG
    have : max (i + 1) (L - (i + 1)) ≤ D.card := by omega
    omega

end W268
