import SemiCutting.Article

/-! # Proofs of the definitions and claims of `article.tex`

* `definedI : wellDefinedI`: definition `I` makes sense.
* `proofK : obligationK`: claim `K` is meaningful and holds.
* `satisfiedK : satisfiableK`: the hypotheses of claim `K` can hold together.

The first part has the mathematics in the terms of Mathlib: graphs are `SimpleGraph V`, walks are `G.Walk u w`,
distances are `G.edist u w : ℕ∞`. It follows the proofs of the article. Its last section translates the walks of the
vocabulary (`JCWalkOf V`, a walk with its graph and its ends) and the contracted graph of the article. The second part
reduces each claim to it. -/

namespace SemiCutting.Graph
open SimpleGraph Leanify.Types

variable {V V' : Type} {G : SimpleGraph V}

/-- A walk contains a path with the same ends. -/
theorem walk_path {u w : V} (p : G.Walk u w) :
    ∃ q : G.Walk u w, q.IsPath ∧ (∀ e ∈ q.edges, e ∈ p.edges) ∧ q.length ≤ p.length := by
  classical
  exact ⟨p.bypass, p.bypass_isPath, fun e he => p.edges_bypass_subset_edges he, p.length_bypass_le_length⟩

/-- A part of a shortest walk is shortest. -/
theorem sub_shortest {u w x y : V} (p : G.Walk u w) (h : (p.length : ℕ∞) = G.edist u w) (q : G.Walk x y)
    (hq : q.IsSubwalk p) : (q.length : ℕ∞) = G.edist x y := by
  obtain ⟨a, b, rfl⟩ := hq
  refine le_antisymm ?_ (edist_le _)
  by_contra hc
  rw [not_le] at hc
  obtain ⟨r, hr⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hc)
  have hle := edist_le ((a.append r).append b)
  rw [← h] at hle
  simp only [Walk.length_append] at hle
  rw [← hr] at hc
  norm_cast at hc hle
  omega

/-- The geodesic characterization, for one pair. -/
theorem lt_iff (M : Set (Sym2 V)) (u w : V) :
    G.edist u w < (G.deleteEdges M).edist u w ↔
      G.edist u w ≠ ⊤ ∧ ∀ p : G.Walk u w, (p.length : ℕ∞) = G.edist u w → ∃ e ∈ p.edges, e ∈ M := by
  constructor
  · intro h
    refine ⟨ne_top_of_lt h, fun p hp => ?_⟩
    by_contra hc
    push Not at hc
    have hq : ∀ e ∈ p.edges, e ∈ (G.deleteEdges M).edgeSet := fun e he => by
      rw [edgeSet_deleteEdges]; exact ⟨p.edges_subset_edgeSet he, hc e he⟩
    have := edist_le (p.transfer _ hq)
    rw [Walk.length_transfer, hp] at this
    exact absurd h (not_lt.2 this)
  · rintro ⟨h, hp⟩
    by_contra hc
    rw [not_lt] at hc
    have hne : (G.deleteEdges M).edist u w ≠ ⊤ := ne_top_of_le_ne_top h hc
    obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top hne
    have hq' : ∀ e ∈ q.edges, e ∈ G.edgeSet := fun e he => by
      have := q.edges_subset_edgeSet he; rw [edgeSet_deleteEdges] at this; exact this.1
    have h1 : ((q.transfer G hq').length : ℕ∞) = G.edist u w := by
      refine le_antisymm ?_ (edist_le _)
      rw [Walk.length_transfer, hq]; exact hc
    obtain ⟨e, he, heM⟩ := hp _ h1
    rw [Walk.edges_transfer] at he
    have := q.edges_subset_edgeSet he; rw [edgeSet_deleteEdges] at this
    exact this.2 heM

/-- A set of edges is semi-cutting for `T`. -/
def Semi (G : SimpleGraph V) (T : Set V) (F : Set (Sym2 V)) : Prop :=
  ∀ u ∈ T, ∀ w ∈ T, u ≠ w → G.edist u w < (G.deleteEdges F).edist u w

/-- Deleting one terminal with one incident edge. -/
theorem Semi.delete {T : Set V} {F : Set (Sym2 V)} (h : Semi G T F) {t : V} (ht : t ∈ T) {e : Sym2 V}
    (hte : t ∈ e) : Semi G (T \ {t}) (F \ {e}) := by
  classical
  intro u hu w hw huw
  have hu0 := h u hu.1 w hw.1 huw
  rw [lt_iff] at hu0 ⊢
  refine ⟨hu0.1, fun p hp => ?_⟩
  have hpath : p.IsPath := by
    apply Walk.isPath_of_length_eq_dist
    have : ((p.length : ℕ) : ℕ∞) = (G.dist u w : ℕ∞) := by
      rw [hp, Reachable.coe_dist_eq_edist p.reachable]
    exact_mod_cast this
  by_cases hep : e ∈ p.edges
  swap
  · obtain ⟨f, hf, hfF⟩ := hu0.2 p hp
    exact ⟨f, hf, hfF, fun h => hep (h ▸ hf)⟩
  have htp : t ∈ p.support := by
    induction e with | _ a b => ?_
    rcases Sym2.mem_iff.1 hte with rfl | rfl
    · exact p.fst_mem_support_of_mem_edges hep
    · exact p.snd_mem_support_of_mem_edges hep
  -- the two parts are shortest
  have hsum : (p.takeUntil t htp).length + (p.dropUntil t htp).length = p.length := by
    conv_rhs => rw [← p.take_spec htp, Walk.length_append]
  have h1 : ((p.takeUntil t htp).length : ℕ∞) = G.edist u t := by
    refine le_antisymm ?_ (edist_le _)
    by_contra hc
    rw [not_le] at hc
    obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hc)
    have hle := edist_le (q.append (p.dropUntil t htp))
    rw [← hp, Walk.length_append] at hle
    rw [← hq] at hc
    norm_cast at hc hle
    omega
  have h2 : ((p.dropUntil t htp).length : ℕ∞) = G.edist t w := by
    refine le_antisymm ?_ (edist_le _)
    by_contra hc
    rw [not_le] at hc
    obtain ⟨q, hq⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hc)
    have hle := edist_le ((p.takeUntil t htp).append q)
    rw [← hp, Walk.length_append] at hle
    rw [← hq] at hc
    norm_cast at hc hle
    omega
  have hnd : ((p.takeUntil t htp).edges ++ (p.dropUntil t htp).edges).Nodup := by
    rw [← Walk.edges_append, p.take_spec htp]; exact hpath.isTrail.edges_nodup
  by_cases he1 : e ∈ (p.takeUntil t htp).edges
  · have he2 : e ∉ (p.dropUntil t htp).edges := fun h' =>
      (List.nodup_append.1 hnd).2.2 _ he1 _ h' rfl
    have htw : t ≠ w := fun h' => hw.2 h'.symm
    have := h t ht w hw.1 htw
    rw [lt_iff] at this
    obtain ⟨f, hf, hfF⟩ := this.2 _ h2
    exact ⟨f, p.edges_dropUntil_subset_edges htp hf, hfF, fun h => he2 (h ▸ hf)⟩
  · have hut : u ≠ t := hu.2
    have := h u hu.1 t ht hut
    rw [lt_iff] at this
    obtain ⟨f, hf, hfF⟩ := this.2 _ h1
    exact ⟨f, p.edges_takeUntil_subset_edges htp hf, hfF, fun h => he1 (h ▸ hf)⟩

/-- The image of a graph under a map, without loops. -/
def img (π : V → V') (G : SimpleGraph V) : SimpleGraph V' := fromEdgeSet (Sym2.map π '' G.edgeSet)

theorem img_adj {π : V → V'} {a b : V'} :
    (img π G).Adj a b ↔ (∃ x y, G.Adj x y ∧ π x = a ∧ π y = b) ∧ a ≠ b := by
  unfold img
  rw [fromEdgeSet_adj]
  refine and_congr_left fun _ => ?_
  constructor
  · rintro ⟨e, he, h⟩
    induction e with | _ x y => ?_
    rw [Sym2.map_mk, Sym2.eq_iff] at h
    rw [mem_edgeSet] at he
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨x, y, he, h1, h2⟩
    · exact ⟨y, x, he.symm, h2, h1⟩
  · rintro ⟨x, y, h, rfl, rfl⟩
    exact ⟨s(x, y), h, rfl⟩

/-- A walk projects to a walk that is not longer. -/
theorem project (π : V → V') {a b : V} (p : G.Walk a b) :
    ∃ q : (img π G).Walk (π a) (π b), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | @cons x y z hxy p ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases hπ : π x = π y
    · exact ⟨q.copy hπ.symm rfl, by simp; omega⟩
    · exact ⟨.cons (img_adj.2 ⟨⟨x, y, hxy, rfl, rfl⟩, hπ⟩) q, by simpa using hq⟩

/-- Edges between points that the map keeps apart from all others. -/
theorem img_adj_outside {π : V → V'} {t' : V'} (hinj : ∀ x y, π x = π y → π x ≠ t' → x = y) {x y : V}
    (hx : π x ≠ t') (hy : π y ≠ t') (hxy : x ≠ y) : (img π G).Adj (π x) (π y) ↔ G.Adj x y := by
  rw [img_adj]
  constructor
  · rintro ⟨⟨a, b, hab, ha, hb⟩, -⟩
    rw [hinj x a ha.symm hx, hinj y b hb.symm hy]
    exact hab
  · intro h
    exact ⟨⟨x, y, h, rfl, rfl⟩, fun h' => hxy (hinj x y h' hx)⟩

/-- A walk of the image that avoids the point `t'` lifts. -/
theorem lift_walk {π : V → V'} {t' : V'} (hinj : ∀ x y, π x = π y → π x ≠ t' → x = y) :
    ∀ {a' b' : V'} (q : (img π G).Walk a' b'), t' ∉ q.support → ∀ a b, π a = a' → π b = b' →
      ∃ p : G.Walk a b, p.length = q.length ∧ ∀ e ∈ p.edges, Sym2.map π e ∈ q.edges := by
  intro a' b' q
  induction q with
  | nil =>
    intro ht a b ha hb
    have : a = b := hinj a b (ha.trans hb.symm) (by rw [ha]; intro h; exact ht (by simp [h]))
    subst this
    exact ⟨.nil, rfl, by simp⟩
  | @cons x' y' z' hxy q ih =>
    intro ht a b ha hb
    rw [Walk.support_cons, List.mem_cons, not_or] at ht
    obtain ⟨⟨x, y, hG, hx, hy⟩, hne⟩ := img_adj.1 hxy
    have hxa : x = a := hinj x a (hx.trans ha.symm) (by rw [hx]; exact fun h => ht.1 h.symm)
    subst hxa
    obtain ⟨p, hp, hpe⟩ := ih ht.2 y b hy hb
    refine ⟨.cons hG p, by simp [hp], fun e he => ?_⟩
    rw [Walk.edges_cons, List.mem_cons] at he ⊢
    rcases he with rfl | he
    · left; rw [Sym2.map_mk, hx, hy]
    · exact .inr (hpe e he)

/-- A shortest walk is a path. -/
theorem isPath_of_shortest {a b : V} (p : G.Walk a b) (h : (p.length : ℕ∞) = G.edist a b) : p.IsPath := by
  apply Walk.isPath_of_length_eq_dist
  have : ((p.length : ℕ) : ℕ∞) = (G.dist a b : ℕ∞) := by
    rw [h, Reachable.coe_dist_eq_edist p.reachable]
  exact_mod_cast this

/-- Lifting shortest paths through the contraction of a closed neighbourhood. -/
theorem lift_end {π : V → V'} {t : V} {t' : V'} (hW : ∀ v, π v = t' ↔ v = t ∨ G.Adj t v)
    (hinj : ∀ x y, π x = π y → π x ≠ t' → x = y) {b : V} (hb : π b ≠ t')
    (r : (img π G).Walk t' (π b)) (hr : (r.length : ℕ∞) = (img π G).edist t' (π b)) :
    ∃ p : G.Walk t b, p.length = r.length + 1 ∧ (p.length : ℕ∞) = G.edist t b ∧
      ∀ e ∈ p.edges, t ∈ e ∨ Sym2.map π e ∈ r.edges := by
  have hpath := isPath_of_shortest r hr
  have htt : π t = t' := (hW t).2 (.inl rfl)
  obtain ⟨p, hp, hpe⟩ : ∃ p : G.Walk t b, p.length = r.length + 1 ∧ ∀ e ∈ p.edges, t ∈ e ∨ Sym2.map π e ∈ r.edges := by
    generalize hb' : π b = b' at r hpath hb
    cases r with
    | nil => exact absurd rfl hb
    | @cons _ x1 _ h r' =>
      rw [Walk.cons_isPath_iff] at hpath
      obtain ⟨⟨v, x, hvx, hv, hx⟩, hne⟩ := img_adj.1 h
      have hxt : π x ≠ t' := by rw [hx]; exact fun h => hne h.symm
      have htv : G.Adj t v := by
        rcases (hW v).1 hv with rfl | h
        · exact absurd ((hW x).2 (.inr hvx)) hxt
        · exact h
      obtain ⟨p', hp', hpe'⟩ := lift_walk hinj r' hpath.2 x b hx hb'
      refine ⟨.cons htv (.cons hvx p'), by simp [hp'], fun e he => ?_⟩
      rw [Walk.edges_cons, Walk.edges_cons, List.mem_cons, List.mem_cons] at he
      rw [Walk.edges_cons, List.mem_cons]
      rcases he with rfl | rfl | he
      · exact .inl (Sym2.mem_mk_left _ _)
      · right; left; rw [Sym2.map_mk, hv, hx]
      · exact .inr (.inr (hpe' e he))
  refine ⟨p, hp, le_antisymm ?_ (edist_le _), hpe⟩
  have hne : G.edist t b ≠ ⊤ := fun h => by
    have := edist_le p; rw [h, top_le_iff] at this; exact ENat.natCast_ne_top _ this
  obtain ⟨R, hR⟩ := exists_walk_of_edist_ne_top hne
  rw [← hR, hp]
  norm_cast
  cases R with
  | nil => exact absurd htt hb
  | @cons _ r1 _ h R' =>
    obtain ⟨q, hq⟩ := project π R'
    have h1 : π r1 = t' := (hW r1).2 (.inr h)
    have h2 := edist_le (q.copy h1 rfl)
    rw [← hr, Walk.length_copy] at h2
    norm_cast at h2
    rw [Walk.length_cons]
    omega

/-- The edges of the image that come from edges of `F`. -/
def imgE (π : V → V') (F : Set (Sym2 V)) : Set (Sym2 V') := {e' | e' ∈ Sym2.map π '' F ∧ ¬ e'.IsDiag}

/-- A contraction does not increase the number of edges of a set. -/
theorem imgE_ncard [Finite V] (π : V → V') (F : Set (Sym2 V)) : (imgE π F).ncard ≤ F.ncard :=
  (Set.ncard_le_ncard (fun _ he => he.1) (Set.toFinite _)).trans (Set.ncard_image_le (Set.toFinite F))

/-- Contraction at a terminal that is not incident with `F`. -/
theorem Semi.contract {π : V → V'} {t : V} {t' : V'} (hW : ∀ v, π v = t' ↔ v = t ∨ G.Adj t v)
    (hinj : ∀ x y, π x = π y → π x ≠ t' → x = y) {T : Set V} {F : Set (Sym2 V)}
    (h : Semi G T F) (ht : t ∈ T) (htF : ∀ e ∈ F, t ∉ e) :
    (∀ u ∈ T, u ≠ t → π u ≠ t') ∧ Semi (img π G) (π '' T) (imgE π F) := by
  classical
  have htt : π t = t' := (hW t).2 (.inl rfl)
  have hT : ∀ u ∈ T, u ≠ t → π u ≠ t' := by
    intro u hu hut hc
    rcases (hW u).1 hc with rfl | hadj
    · exact hut rfl
    have h0 := h t ht u hu (Ne.symm hut)
    rw [lt_iff] at h0
    obtain ⟨e, he, heF⟩ := h0.2 (.cons hadj .nil) (by
      rw [edist_eq_one_iff_adj.2 hadj]; rfl)
    rw [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he
    exact htF e heF (he ▸ Sym2.mem_mk_left _ _)
  refine ⟨hT, ?_⟩
  -- a shortest walk of the image from `π a` to `π b` where the second end is not `t'`
  have key : ∀ a ∈ T, ∀ b ∈ T, π a ≠ π b → π b ≠ t' → ∀ q : (img π G).Walk (π a) (π b),
      (q.length : ℕ∞) = (img π G).edist (π a) (π b) → ∃ e ∈ q.edges, e ∈ imgE π F := by
    intro a ha b hb hab hbt q hq
    have hdiag : ∀ e ∈ q.edges, ¬ e.IsDiag := fun e he =>
      (img π G).not_isDiag_of_mem_edgeSet (q.edges_subset_edgeSet he)
    by_cases htq : t' ∈ q.support
    · -- the part from `t'` on
      have hr : ((q.dropUntil t' htq).length : ℕ∞) = (img π G).edist t' (π b) := by
        refine le_antisymm ?_ (edist_le _)
        by_contra hc
        rw [not_le] at hc
        obtain ⟨q2, hq2⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hc)
        have hle := edist_le ((q.takeUntil t' htq).append q2)
        have hsum : (q.takeUntil t' htq).length + (q.dropUntil t' htq).length = q.length := by
          conv_rhs => rw [← q.take_spec htq, Walk.length_append]
        rw [← hq, Walk.length_append] at hle
        rw [← hq2] at hc
        norm_cast at hc hle
        omega
      obtain ⟨p, -, hp, hpe⟩ := lift_end hW hinj hbt _ hr
      have htb : t ≠ b := fun h => hbt (h ▸ htt)
      have h0 := h t ht b hb htb
      rw [lt_iff] at h0
      obtain ⟨e, he, heF⟩ := h0.2 p hp
      have he' := (hpe e he).resolve_left (htF e heF)
      have he'' := q.edges_dropUntil_subset_edges htq he'
      exact ⟨_, he'', ⟨e, heF, rfl⟩, hdiag _ he''⟩
    · obtain ⟨p, hp, hpe⟩ := lift_walk hinj q htq a b rfl rfl
      have hps : (p.length : ℕ∞) = G.edist a b := by
        refine le_antisymm ?_ (edist_le _)
        by_contra hc
        rw [not_le] at hc
        obtain ⟨p2, hp2⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt hc)
        obtain ⟨q2, hq2⟩ := project π p2
        have hle := edist_le q2
        rw [← hq] at hle
        rw [← hp2] at hc
        norm_cast at hc hle
        omega
      have h0 := h a ha b hb (fun h => hab (h ▸ rfl))
      rw [lt_iff] at h0
      obtain ⟨e, he, heF⟩ := h0.2 p hps
      exact ⟨_, hpe e he, ⟨e, heF, rfl⟩, hdiag _ (hpe e he)⟩
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab
  rw [lt_iff]
  constructor
  · have h0 := h a ha b hb (fun h => hab (h ▸ rfl))
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt h0)
    obtain ⟨q, hq⟩ := project π p
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (edist_le q)
  · intro q hq
    by_cases hbt : π b = t'
    · have hat : π a ≠ t' := fun h => hab (h.trans hbt.symm)
      obtain ⟨e, he, heF⟩ := key b hb a ha (Ne.symm hab) hat q.reverse (by rw [Walk.length_reverse, hq, edist_comm])
      rw [Walk.edges_reverse, List.mem_reverse] at he
      exact ⟨e, he, heF⟩
    · exact key a ha b hb hab hbt q hq

/-- The lower bound. -/
theorem bound : ∀ (k n : ℕ) (V : Type) [Finite V] (G : SimpleGraph V) (T : Set V) (F : Set (Sym2 V)),
    T.ncard = k → Nat.card V = n → Semi G T F → k ≤ F.ncard + 1 := by
  classical
  intro k
  induction k using Nat.strong_induction_on with | _ k ihk => ?_
  intro n
  induction n using Nat.strong_induction_on with | _ n ihn => ?_
  intro V _ G T F hk hn h
  by_cases hk1 : k ≤ 1
  · omega
  by_cases hc : ∃ t ∈ T, ∃ e ∈ F, t ∈ e
  · obtain ⟨t, ht, e, he, hte⟩ := hc
    have h1 : (T \ {t}).ncard = k - 1 := by rw [Set.ncard_sdiff_singleton_of_mem ht, hk]
    have h2 : (F \ {e}).ncard = F.ncard - 1 := Set.ncard_sdiff_singleton_of_mem he
    have h3 := ihk (k - 1) (by omega) n V G _ _ h1 hn (h.delete ht hte)
    have h4 : 0 < F.ncard := (Set.ncard_pos (Set.toFinite F)).2 ⟨e, he⟩
    omega
  · push Not at hc
    obtain ⟨t, ht, u, hu, htu⟩ := (Set.one_lt_ncard (Set.toFinite T)).1 (by omega : 1 < T.ncard)
    -- `t` has a neighbour
    obtain ⟨v, hv⟩ : ∃ v, G.Adj t v := by
      obtain ⟨p, -⟩ := exists_walk_of_edist_ne_top (ne_top_of_lt (h t ht u hu htu))
      cases p with
      | nil => exact absurd rfl htu
      | cons h _ => exact ⟨_, h⟩
    let W : Set V := {v | v = t ∨ G.Adj t v}
    let π : V → Option {v : V // v ∉ W} := fun v => if h : v ∈ W then none else some ⟨v, h⟩
    have hW : ∀ v, π v = none ↔ v = t ∨ G.Adj t v := by
      intro v; by_cases h : v ∈ W
      · simp only [π, h, dite_true, true_iff]; exact h
      · simp only [π, h, dite_false, reduceCtorEq, false_iff]; exact h
    have hinj : ∀ x y, π x = π y → π x ≠ none → x = y := by
      intro x y hxy hx
      have hx' : x ∉ W := fun h' => hx ((hW x).2 h')
      have hy' : y ∉ W := fun h' => hx (hxy ▸ (hW y).2 h')
      simp only [π, hx', hy', dite_false, Option.some.injEq, Subtype.mk.injEq] at hxy
      exact hxy
    obtain ⟨hT, hS⟩ := h.contract hW hinj ht (fun e he => hc t ht e he)
    have hsurj : Function.Surjective π := by
      intro y; cases y with
      | none => exact ⟨t, (hW t).2 (.inl rfl)⟩
      | some y => exact ⟨y.1, by simp [π, y.2]⟩
    have hcard : Nat.card (Option {v : V // v ∉ W}) < n := by
      rw [← hn]
      refine lt_of_le_of_ne (Nat.card_le_card_of_surjective π hsurj) fun he => ?_
      have hb := (Nat.bijective_iff_surjective_and_card π).2 ⟨hsurj, he.symm⟩
      exact hv.ne (hb.1 (((hW t).2 (.inl rfl)).trans ((hW v).2 (.inr hv)).symm))
    have hTc : (π '' T).ncard = k := by
      rw [Set.InjOn.ncard_image, hk]
      intro x hx y hy hxy
      by_cases hxt : x = t
      · by_contra hne
        subst hxt
        exact hT y hy (Ne.symm hne) (hxy ▸ (hW x).2 (.inl rfl))
      · exact hinj x y hxy (hT x hx hxt)
    have h5 := ihn _ hcard _ (img π G) _ _ hTc rfl hS
    have h6 := imgE_ncard π F
    omega


/-! ## The words of the article -/

/-- A walk of the vocabulary in `G` from `u` to `w` is a walk of Mathlib. -/
theorem walk_mk {u w : V} {p : JCWalkOf V} (h : p.graph = G) (h1 : p.first = u) (h2 : p.last = w) :
    ∃ q : G.Walk u w, p = ⟨G, u, w, q⟩ := by
  obtain ⟨G', a, b, q⟩ := p
  subst h h1 h2
  exact ⟨q, rfl⟩

theorem subwalk_mk {u w x y : V} (p : G.Walk u w) (q : G.Walk x y) :
    JCWalkSubwalkOf ⟨G, u, w, p⟩ ⟨G, x, y, q⟩ ↔ q.IsSubwalk p := by
  have h : q.mapLe (le_refl G) = q := by
    induction q with
    | nil => rfl
    | cons h q ih => simpa [Walk.mapLe] using ih
  constructor
  · rintro ⟨_, hq⟩; rwa [h] at hq
  · intro hq; exact ⟨rfl, by rwa [h]⟩

/-- The edges `{π x, π y}` of the edges `{x, y}` of `F` with `π x ≠ π y`. -/
theorem imgE_eq (π : V → V') (F : Set (Sym2 V)) :
    {m : Sym2 V' | ∃ x : V, ∃ y : V, (s(x, y) ∈ F ∧ ¬ π x = π y) ∧ m = s(π x, π y)} = imgE π F := by
  ext m
  constructor
  · rintro ⟨x, y, ⟨h, hne⟩, rfl⟩
    exact ⟨⟨s(x, y), h, rfl⟩, by simpa using hne⟩
  · rintro ⟨⟨e, he, rfl⟩, hd⟩
    induction e with | _ x y => ?_
    exact ⟨x, y, ⟨he, by simpa using hd⟩, rfl⟩

/-- The contracted graph of the article. -/
theorem img_eq (π : V → V') {E : Set (Sym2 V)} (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) :
    fromEdgeSet {m : Sym2 V' | ∃ x : V, ∃ y : V, (s(x, y) ∈ E ∧ ¬ π x = π y) ∧ m = s(π x, π y)} = img π G := by
  obtain rfl : E = G.edgeSet := Set.ext hE
  rw [imgE_eq]
  ext a b
  rw [img, fromEdgeSet_adj, fromEdgeSet_adj]
  constructor
  · rintro ⟨h, hab⟩; exact ⟨h.1, hab⟩
  · rintro ⟨h, hab⟩; exact ⟨⟨h, by simpa using hab⟩, hab⟩

end SemiCutting.Graph

namespace SemiCutting.Proofs
open SemiCutting SemiCutting.Graph Leanify.Types SimpleGraph

variable {V α : Type} {G : SimpleGraph V} {E : Set (Sym2 V)}

/-! ## The definitions of the article in the terms of Mathlib -/

/-- A shortest path of the article is a shortest walk of Mathlib. -/
theorem shortest_iff [Finite V] {u w : V} (p : G.Walk u w) :
    shortest G u w ⟨G, u, w, p⟩ ↔ (p.length : ℕ∞) = G.edist u w := by
  have hf : ⌊((p.length : ℕ) : ℝ)⌋₊ = p.length := Nat.floor_natCast _
  constructor
  · rintro ⟨_, _, _, _, h⟩
    have h' : ((⌊((p.length : ℕ) : ℝ)⌋₊ : ℕ) : ℕ∞) = G.edist u w := h
    rwa [hf] at h'
  · intro h
    have hp := isPath_of_shortest p h
    refine ⟨inferInstance, G.edgeSet, fun _ => Iff.rfl, ⟨hp, ⟨rfl, hp⟩, rfl, rfl⟩, ?_⟩
    show ((⌊((p.length : ℕ) : ℝ)⌋₊ : ℕ) : ℕ∞) = G.edist u w
    rwa [hf]

/-- The facts about the contraction of a closed neighbourhood that the proofs use. -/
theorem contraction_facts (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet) {t : V} {t' : α} {π : V → α}
    (h : contraction π {v | N G E t v ∨ v = t} t') :
    (∀ v, π v = t' ↔ v = t ∨ G.Adj t v) ∧ ∀ x y, π x = π y → π x ≠ t' → x = y := by
  obtain ⟨_, _, _, _, hπ, hinj⟩ := h
  have hN : ∀ v, (N G E t v ∨ v = t) ↔ (v = t ∨ G.Adj t v) := fun v => by
    show (s(t, v) ∈ E ∨ v = t) ↔ _
    rw [hE, mem_edgeSet, or_comm]
  refine ⟨fun v => (hπ v).trans (hN v), fun x y hxy hx => hinj (fun h => hx ((hπ x).2 h)) (fun h => hx ?_) hxy⟩
  exact hxy.trans ((hπ y).2 h)

/-- Semi-cutting sets of the article. -/
theorem semi_iff [Finite V] {T : Set V} {F : Set (Sym2 V)} (hF : ∀ e ∈ F, e ∈ G.edgeSet) :
    semiCuttingSet F T G ↔ Semi G T F := by
  constructor
  · rintro ⟨_, _, h⟩ u hu w hw huw; exact h u hu w ⟨hw, huw⟩
  · intro h; exact ⟨inferInstance, hF, fun u hu w hw => h u hu w hw.1 hw.2⟩

/-! ## The claims -/

theorem defined0 : wellDefined0 := True.intro
theorem defined1 : wellDefined1 := True.intro
theorem defined2 : wellDefined2 := True.intro
theorem defined3 : wellDefined3 := True.intro
theorem defined4 : wellDefined4 := True.intro
theorem defined5 : wellDefined5 := True.intro
/-- The length of a path is a natural number. -/
theorem defined6 : wellDefined6 := fun _ _ _ _ t _ _ _ _ => ⟨t.walk.length, rfl⟩
theorem defined7 : wellDefined7 := True.intro
theorem defined8 : wellDefined8 := True.intro
theorem defined9 : wellDefined9 := True.intro
theorem defined10 : wellDefined10 := True.intro
theorem defined11 : wellDefined11 := True.intro
theorem defined12 : wellDefined12 := True.intro
theorem defined13 : wellDefined13 := True.intro
theorem defined14 : wellDefined14 := True.intro
theorem defined15 : wellDefined15 := True.intro

theorem proof0 : obligation0 := ⟨True.intro, fun V _ G E _ u w P ⟨h, h1, h2⟩ => by
  obtain ⟨p, rfl⟩ := walk_mk h h1 h2
  obtain ⟨q, hq, hqe, hql⟩ := walk_path p
  exact ⟨⟨G, u, w, q⟩, ⟨hq, ⟨rfl, hq⟩, rfl, rfl⟩, fun e he => hqe e he, Nat.cast_le.2 hql⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, fun V _ G E _ u w x y P hP Q hQ => by
  obtain ⟨-, ⟨h, -⟩, ⟨h1, h2⟩, hs⟩ := hP
  obtain ⟨p, rfl⟩ := walk_mk h h1 h2
  obtain ⟨⟨hG, hsub⟩, h3, h4⟩ := hQ
  obtain ⟨q, rfl⟩ := walk_mk hG h3 h4
  have hq := sub_shortest p ((shortest_iff p).1 hs) q ((subwalk_mk p q).1 ⟨hG, hsub⟩)
  have hq' := isPath_of_shortest q hq
  exact ⟨hq', ⟨rfl, hq'⟩, ⟨rfl, rfl⟩, (shortest_iff q).2 hq⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, fun V _ G E hE α _ π u w P ⟨h, h1, h2⟩ => by
  obtain ⟨p, rfl⟩ := walk_mk h h1 h2
  obtain ⟨q, hq⟩ := project π p
  exact ⟨⟨img π G, π u, π w, q⟩, ⟨(img_eq π hE).symm, rfl, rfl⟩, Nat.cast_le.2 hq⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, fun V _ G E hE X M hM => by
  rw [semi_iff fun e he => (hE e).1 (hM e he)]
  constructor
  · intro h k hk m ⟨hm, hkm⟩
    have h0 := (lt_iff M k m).1 (h k hk m hm hkm)
    refine ⟨h0.1, fun P hP => ?_⟩
    obtain ⟨-, ⟨h, -⟩, ⟨h1, h2⟩, hs⟩ := hP
    obtain ⟨p, rfl⟩ := walk_mk h h1 h2
    exact h0.2 p ((shortest_iff p).1 hs)
  · intro h k hk m hm hkm
    obtain ⟨h0, h1⟩ := h k hk m ⟨hm, hkm⟩
    refine (lt_iff M k m).2 ⟨h0, fun p hp => ?_⟩
    have hp' := isPath_of_shortest p hp
    exact h1 ⟨G, k, m, p⟩ ⟨hp', ⟨rfl, hp'⟩, ⟨rfl, rfl⟩, (shortest_iff p).2 hp⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, fun V _ G E _ α _ π F _ => by
  have h := imgE_ncard π F
  rw [← imgE_eq] at h
  exact Nat.cast_le.2 h⟩

theorem proof5 : obligation5 := ⟨by unfold meaningful5; definedness [], fun α _ V _ G E hE t t' π x hx y ⟨hy, hxy⟩ hc => by
  obtain ⟨hW, hinj⟩ := contraction_facts hE hc
  have hN : ∀ v, ¬(N G E t v ∨ v = t) → π v ≠ t' := fun v hv h => by
    refine hv ?_
    show s(t, v) ∈ E ∨ v = t
    rw [hE, mem_edgeSet, or_comm]; exact (hW v).1 h
  show s(π x, π y) ∈ (GDef G E π).edgeSet ↔ s(x, y) ∈ G.edgeSet
  rw [show GDef G E π = img π G from img_eq π hE, mem_edgeSet, mem_edgeSet]
  exact img_adj_outside hinj (hN x hx) (hN y hy) hxy⟩

theorem proof6 : obligation6 := ⟨by unfold meaningful6; definedness [], fun α _ V _ G E hE t t' π z hz hc P' hP => by
  obtain ⟨hW, hinj⟩ := contraction_facts hE hc
  have hz' : π z ≠ t' := fun h => by
    refine hz ?_
    show s(t, z) ∈ E ∨ z = t
    rw [hE, mem_edgeSet, or_comm]; exact (hW z).1 h
  rw [show G10 G E π = img π G from img_eq π hE] at hP
  obtain ⟨-, ⟨h, -⟩, ⟨h1, h2⟩, hs⟩ := hP
  obtain ⟨r, rfl⟩ := walk_mk h h1 h2
  obtain ⟨p, hp, hps, hpe⟩ := lift_end hW hinj hz' r ((shortest_iff r).1 hs)
  have hp' := isPath_of_shortest p hps
  refine ⟨⟨G, t, z, p⟩, ⟨hp', ⟨rfl, hp'⟩, ⟨rfl, rfl⟩, (shortest_iff p).2 hps⟩, ?_, fun e he hte => (hpe e he).resolve_left hte⟩
  show ((p.length : ℕ) : ℝ) = ((r.length : ℕ) : ℝ) + 1
  rw [hp, Nat.cast_add, Nat.cast_one]⟩

theorem proof7 : obligation7 := ⟨by unfold meaningful7; definedness [], fun α _ V _ G E hE T F hF t ht t' π hs hc => by
  obtain ⟨hW, hinj⟩ := contraction_facts hE hc
  have htt : π t = t' := (hW t).2 (.inl rfl)
  have hF' : (SemiCutting.F G E T F π : Set (Sym2 α)) = imgE π F := imgE_eq π F
  have hT' : (SemiCutting.T G E T F t t' π : Set α) = π '' T := by
    ext p
    constructor
    · rintro (⟨q, ⟨hq, -⟩, rfl⟩ | rfl)
      · exact ⟨q, hq, rfl⟩
      · exact ⟨t, ht.1, htt⟩
    · rintro ⟨q, hq, rfl⟩
      by_cases h : q = t
      · exact .inr (h ▸ htt)
      · exact .inl ⟨q, ⟨hq, h⟩, rfl⟩
  rw [show G11 G E π = img π G from img_eq π hE, hF', hT']
  have hF0 : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => (hE e).1 (hF e he)
  refine (semi_iff ?_).2 (((semi_iff hF0).1 hs).contract hW hinj ht.1 fun e he hte => ht.2 ⟨e, he, hte⟩).2
  rintro _ ⟨⟨e, he, rfl⟩, hd⟩
  show Sym2.map π e ∈ (fromEdgeSet (Sym2.map π '' G.edgeSet)).edgeSet
  rw [edgeSet_fromEdgeSet]
  exact ⟨⟨e, hF0 e he, rfl⟩, hd⟩⟩

theorem proof8 : obligation8 := ⟨by unfold meaningful8; definedness [], fun α _ V _ G E hE T F hF t ht t' π hs hc v hv => by
  obtain ⟨hW, hinj⟩ := contraction_facts hE hc
  have hF0 : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => (hE e).1 (hF e he)
  have h := (((semi_iff hF0).1 hs).contract hW hinj ht.1 fun e he hte => ht.2 ⟨e, he, hte⟩).1 v hv.1 hv.2
  intro h'
  refine h ((hW v).2 ?_)
  have h'' : s(t, v) ∈ E ∨ v = t := h'
  rwa [hE, mem_edgeSet, or_comm] at h''⟩

theorem proof9 : obligation9 := ⟨by unfold meaningful9; definedness [], fun V _ G E hE T F hF t ht e he hs => by
  have hF0 : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => (hE e).1 (hF e he)
  exact (semi_iff (F := FMinus G E T F t e) (T := TMinus G E T F t) fun f hf => hF0 f hf.1).2
    (((semi_iff hF0).1 hs).delete ht he.1)⟩

theorem proof10 : obligation10 := ⟨True.intro, fun V _ G E hE T F hF hs => by
  have hF0 : ∀ e ∈ F, e ∈ G.edgeSet := fun e he => (hE e).1 (hF e he)
  have h : T.ncard ≤ F.ncard + 1 := bound _ _ V G T F rfl rfl ((semi_iff hF0).1 hs)
  show ((T.ncard : ℕ) : ℝ) - 1 ≤ ((F.ncard : ℕ) : ℝ)
  rw [sub_le_iff_le_add]
  exact_mod_cast h⟩

/-! ## The hypotheses can hold together

The example is the path `0 – 1 – 2` with `T = {0, 2}` and `F = {12}`; the contraction of the neighbourhood `{0, 1}` of `0` sends `0` and `1` to
`false` and `2` to `true`. -/

/-- The path `0 – 1 – 2`. -/
def P3 : SimpleGraph (Fin 3) := fromEdgeSet {s(0, 1), s(1, 2)}

theorem edge01 : s(0, 1) ∈ P3.edgeSet := by simp [P3]
theorem edge12 : s(1, 2) ∈ P3.edgeSet := by simp [P3]

theorem edge_iff (x y : Fin 3) : s(x, y) ∈ P3.edgeSet ↔ (x = 0 ∧ y = 1 ∨ x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2 ∨ x = 2 ∧ y = 1) := by
  rw [P3, edgeSet_fromEdgeSet]
  fin_cases x <;> fin_cases y <;> simp

theorem near_iff (v : Fin 3) : (N P3 P3.edgeSet 0 v ∨ v = 0) ↔ v ≠ 2 := by
  show (s(0, v) ∈ P3.edgeSet ∨ v = 0) ↔ _
  rw [edge_iff]; fin_cases v <;> simp

theorem semi_example : semiCuttingSet {s(1, 2)} {0, 2} P3 := by
  have hfin : P3.edist 0 2 < ⊤ :=
    lt_top_iff_ne_top.2 (edist_ne_top_iff_reachable.2 ((Adj.reachable edge01).trans (Adj.reachable edge12)))
  have hcut : ¬ (P3.deleteEdges {s(1, 2)}).Reachable 2 0 := by
    rintro ⟨p⟩
    cases p with
    | @cons _ v _ h _ =>
      obtain ⟨h1, h2⟩ := (deleteEdges_adj ..).1 h
      rcases (edge_iff 2 v).1 h1 with (⟨h, -⟩ | ⟨h, -⟩) | ⟨h, -⟩ | ⟨-, rfl⟩
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact absurd h (by decide)
      · exact h2 Sym2.eq_swap
  have htop : (P3.deleteEdges {s(1, 2)}).edist 0 2 = ⊤ := by
    by_contra h
    exact hcut (edist_ne_top_iff_reachable.1 h).symm
  have h02 : P3.edist 0 2 < (P3.deleteEdges {s(1, 2)}).edist 0 2 := htop ▸ hfin
  refine ⟨inferInstance, by rintro _ rfl; exact edge12, ?_⟩
  rintro u (rfl | rfl) w ⟨rfl | rfl, huw⟩
  · exact absurd rfl huw
  · exact h02
  · show P3.edist 2 0 < (P3.deleteEdges {s(1, 2)}).edist 2 0
    rwa [edist_comm, edist_comm (G := P3.deleteEdges _)]
  · exact absurd rfl huw

theorem contraction_example : contraction (fun v : Fin 3 => decide (v = 2)) {v | N P3 P3.edgeSet 0 v ∨ v = 0} false := by
  refine ⟨inferInstance, inferInstance, ⟨0, .inr rfl⟩, ?_, fun v => ?_, ?_⟩
  · rintro (_ | _)
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
  · show decide (v = 2) = false ↔ (N P3 P3.edgeSet 0 v ∨ v = 0)
    rw [near_iff, decide_eq_false_iff_not]
  · intro x hx y hy _
    have h : ∀ v, v ∉ {v | N P3 P3.edgeSet 0 v ∨ v = 0} → v = 2 := fun v hv => by
      by_contra h; exact hv ((near_iff v).2 h)
    rw [h x hx, h y hy]

theorem incidence_example : (0 : Fin 3) ∈ ({0, 2} : Set (Fin 3)) ∧ ¬∃ e ∈ ({s(1, 2)} : Set (Sym2 (Fin 3))), 0 ∈ e := by
  refine ⟨.inl rfl, ?_⟩
  rintro ⟨_, rfl, h⟩
  rcases Sym2.mem_iff.1 h with h | h <;> exact absurd h (by decide)

theorem subset_example : ∀ e ∈ ({s(1, 2)} : Set (Sym2 (Fin 3))), e ∈ P3.edgeSet := by rintro _ rfl; exact edge12

theorem satisfied0 : satisfiable0 := ⟨Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, 0, 0, ⟨P3, 0, 0, .nil⟩, rfl, rfl, rfl⟩

theorem satisfied1 : satisfiable1 := by
  have h : ((Walk.nil : P3.Walk 0 0).length : ℕ∞) = P3.edist 0 0 := by simp
  have hp := isPath_of_shortest _ h
  exact ⟨Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, 0, 0, 0, 0, ⟨P3, 0, 0, .nil⟩, ⟨hp, ⟨rfl, hp⟩, ⟨rfl, rfl⟩, (shortest_iff _).2 h⟩,
    ⟨P3, 0, 0, .nil⟩, (subwalk_mk _ _).2 (Walk.isSubwalk_rfl _), rfl, rfl⟩

theorem satisfied2 : satisfiable2 :=
  ⟨Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, Bool, inferInstance, fun v => decide (v = 2), 0, 0, ⟨P3, 0, 0, .nil⟩, rfl, rfl, rfl⟩

theorem satisfied3 : satisfiable3 := ⟨Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, {0, 2}, {s(1, 2)}, subset_example⟩

theorem satisfied4 : satisfiable4 :=
  ⟨Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, Bool, inferInstance, fun v => decide (v = 2), {s(1, 2)}, subset_example⟩

/-- Two vertices outside the neighbourhood of the contracted one: three vertices without an edge. -/
theorem satisfied5 : satisfiable5 := by
  have hN : ∀ v : Fin 3, (N (⊥ : SimpleGraph (Fin 3)) (⊥ : SimpleGraph (Fin 3)).edgeSet 0 v ∨ v = 0) ↔ v = 0 := fun v => by
    show (s(0, v) ∈ (⊥ : SimpleGraph (Fin 3)).edgeSet ∨ v = 0) ↔ _
    simp
  refine ⟨Fin 3, inferInstance, Fin 3, inferInstance, ⊥, _, fun _ => Iff.rfl, 0, 0, id,
    1, fun h => absurd ((hN 1).1 h) (by decide), 2, ⟨fun h => absurd ((hN 2).1 h) (by decide), by decide⟩,
    ⟨inferInstance, inferInstance, ⟨0, .inr rfl⟩, Function.surjective_id, fun v => (hN v).symm, Function.injective_id.injOn⟩⟩

theorem satisfied6 : satisfiable6 := by
  have hadj : (G10 P3 P3.edgeSet fun v => decide (v = 2)).Adj false true :=
    (fromEdgeSet_adj _).2 ⟨⟨1, 2, ⟨edge12, by decide⟩, rfl⟩, by decide⟩
  obtain ⟨p, hp⟩ := (Adj.reachable hadj).exists_walk_length_eq_edist
  have hp' := isPath_of_shortest p hp
  exact ⟨Bool, inferInstance, Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, 0, false, fun v => decide (v = 2),
    2, fun h => (near_iff 2).1 h rfl, contraction_example, ⟨_, false, true, p⟩, hp', ⟨rfl, hp'⟩, ⟨rfl, rfl⟩, (shortest_iff p).2 hp⟩

theorem satisfied7 : satisfiable7 :=
  ⟨Bool, inferInstance, Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, {0, 2}, {s(1, 2)}, subset_example, 0, incidence_example, false,
    fun v => decide (v = 2), semi_example, contraction_example⟩

theorem satisfied8 : satisfiable8 :=
  ⟨Bool, inferInstance, Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, {0, 2}, {s(1, 2)}, subset_example, 0, incidence_example, false,
    fun v => decide (v = 2), semi_example, contraction_example, 2, .inr rfl, by decide⟩

theorem satisfied9 : satisfiable9 :=
  ⟨Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, {0, 2}, {s(1, 2)}, subset_example, 2, .inr rfl, s(1, 2), ⟨Sym2.mem_mk_right 1 2, rfl⟩, semi_example⟩

theorem satisfied10 : satisfiable10 := ⟨Fin 3, inferInstance, P3, _, fun _ => Iff.rfl, {0, 2}, {s(1, 2)}, subset_example, semi_example⟩

end SemiCutting.Proofs
