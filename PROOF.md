# Written on the Wall II, Conjecture 268: proof

**Statement** (DeLaViña, *Written on the Wall II*, status O as of the 23 July 2026 archive).

> If G is a simple connected graph, then γ_t(G) ≥ FLOOR[1 + dist_avg(C)], where C is the set of center vertices.

**Reading.** dist_avg(C) is the average of all nonzero distances d(u,v) with u, v ∈ C. This is WOWII definition 61 ("average distance between center vertices"), the notation in force when the conjecture was posted. If |C| = 1 there are no nonzero distances and we take the average to be 0.

The proof below also covers the later definition 109 (average of the positive values dist(C,v) over v ∈ V). Definition 38 is ruled out for this pair of entries: under it the sibling conjecture 269 fails on 5-vertex graphs.

Write n ≥ 2, k = γ_t(G), r = rad(G).

## Lemma 1: centres are within r of everything

If u ∈ C then d(u,v) ≤ ecc(u) = r for every vertex v. Hence every nonzero distance between centres lies in [1, r], so dist_avg(C) ≤ r.

## Lemma 2: two adjacent vertices of eccentricity ≤ γ_t

**Lemma 2.** Let G be connected with at least two vertices and let D be a total dominating set. Then G has two adjacent vertices a, b with d(a, x) ≤ |D| and d(b, x) ≤ |D| for every vertex x.

This is the argument formalised in Lean (`W268/Tree.lean`, `W268/Dom.lean`; the lemma is `W268.exists_adj_dist_le`).

**Step 1: a spanning tree in which D is still totally dominating** (`exists_isTree_tds`).
- Let G_D be the graph of the edges of G with both ends in D. Take a spanning forest F of G_D: F is acyclic and has the same reachability as G_D.
- Every x ∈ D has a G_D-neighbour, because D is totally dominating. So x has an F-neighbour, and that neighbour lies in D.
- For each vertex v ∉ D, add one edge from v to a neighbour g(v) ∈ D. At the moment it is added, v is isolated, so v is not reachable from g(v) and the graph stays acyclic.
- Extend the resulting acyclic subgraph of G to a spanning tree T ≤ G.

In T every vertex has a neighbour in D.

**Step 2: a diametral path of T is short** (`length_add_one_le`). Let w₀, w₁, …, w_d be a shortest walk in T between two vertices at distance d = diam(T). Choose for each wᵢ a neighbour g(wᵢ) ∈ D.
- Suppose two indices i < l have the same dominator x. Then d(wᵢ, w_l) ≤ 2, and along a shortest walk d(wᵢ, w_l) ≥ l − i, so l ∈ {i + 1, i + 2}.
- If l = i + 1, then x, wᵢ, w_{i+1} is a triangle, which is impossible in a tree.

So each dominator serves at most two path vertices, which gives d + 1 ≤ 2|D|.

**Step 3: the centre of the tree** (`dist_getVert_le`). Fix a vertex x and let f(i) = d_T(wᵢ, x).
- Consecutive values differ by exactly 1, because adjacent vertices of a tree are at different distances from x.
- Once f increases it keeps increasing, because a tree vertex has at most one neighbour closer to x.
- Since d_T(w₀, x) ≤ d and d_T(w_d, x) ≤ d (the path is diametral), this unimodality gives f(i) ≤ max(i, d − i).

**Conclusion.** Put i = ⌊d/2⌋. The adjacent vertices a = wᵢ and b = w_{i+1} satisfy d_T(a, x), d_T(b, x) ≤ ⌊d/2⌋ + 1 ≤ |D| for all x, by Step 2. Since T ≤ G, distances in G are at most those in T. ∎

In particular rad(G) ≤ γ_t(G), a known theorem (DeLaViña et al.), here with the extra adjacency information.

### Alternative proof of Lemma 2 (not the one formalised)

Let D be a total dominating set with |D| = k. Every vertex of G[D] has a neighbour in D, so every component of G[D] has at least 2 vertices; hence G[D] has t ≤ k/2 components.

*Joining the components.* Form the auxiliary graph on these components, two components being adjacent when their distance in G is at most 3. This graph is connected. Otherwise, split the components into nonempty classes 𝒜, ℬ with every 𝒜–ℬ distance ≥ 4, and take a shortest path x = u₀, u₁, …, u_ℓ = y from ∪𝒜 to ∪ℬ, so ℓ ≥ 4. The vertex u₂ has a neighbour z ∈ D.
- If z lies in an 𝒜-component, then z, u₂, …, y is a shorter 𝒜–ℬ path.
- If z lies in a ℬ-component, then d(x, z) ≤ 3.

Either way we have a contradiction.

So we can join the components along a spanning tree of the auxiliary graph, adding at most 2 internal vertices per join. The result is a connected subgraph Q ⊇ D with

|Q| ≤ k + 2(t − 1) ≤ 2k − 2.

*The centre of a spanning tree.* Let T_Q be a spanning tree of Q. Then diam(T_Q) ≤ |Q| − 1 ≤ 2k − 3.
- If diam(T_Q) is odd, T_Q has two adjacent centres c₁, c₂ with ecc_{T_Q}(cᵢ) = (diam + 1)/2 ≤ k − 1.
- If it is even, T_Q has one centre c₁ with ecc_{T_Q}(c₁) = diam/2 ≤ k − 2 (because diam ≤ 2k − 4), and any neighbour c₂ of c₁ in T_Q has ecc_{T_Q}(c₂) ≤ k − 1.

(Q has at least 2 vertices, since D does.)

*Back to G.* Every vertex x of G has a neighbour y ∈ D ⊆ Q, so

d_G(cᵢ, x) ≤ d_{T_Q}(cᵢ, y) + 1 ≤ k.

So G has two adjacent vertices c₁, c₂ with ecc_G(cᵢ) ≤ γ_t(G), which is Lemma 2 again by a different route.

## Proof of Conjecture 268

Let a = dist_avg(C), so 0 ≤ a ≤ r by Lemma 1.

1. **r ≤ 1.** Then a ≤ 1, so ⌊1 + a⌋ ≤ 2 ≤ γ_t (n ≥ 2).
2. **r < k.** Then ⌊1 + a⌋ ≤ 1 + r ≤ k.
3. **r = k ≥ 2.** By Lemma 2 there are adjacent c₁, c₂ with ecc(cᵢ) ≤ k = r. Since every eccentricity is ≥ r, both are centres. So the nonzero centre distances (all ≤ r by Lemma 1) include d(c₁, c₂) = 1 < r, giving a < r. Hence ⌊1 + a⌋ ≤ r = k.

In every case γ_t(G) ≥ ⌊1 + dist_avg(C)⌋. ∎

**Remarks.**
- The bound is sharp; there are many tight cases, e.g. paths.
- **Computer check:** 0 violations on all connected graphs with n ≤ 10 (11.7M graphs) under both definitions 61 and 109, and on all 1,006,700,565 connected graphs with n = 11 under definition 109.
- **Status:** not on Palomar, no formal-conjectures issue (28 Nov 2026); AI Village only screened it (clean to n = 8). Desormeaux and Henning (J. Comb. Optim. 31 (2016) 52–66) prove and disprove some Graffiti.pc lower bounds on total domination. The WOWII page credits that paper only with a different entry in this block (the girth-5 bound), and still lists Conjecture 268 as open. We infer from that attribution that the paper probably does not treat Conjecture 268, but we could not access its full text, so this is not certain.
