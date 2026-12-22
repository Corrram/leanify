import GapWalkJC2.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapWalkJC2.Proofs
open GapWalkJC2 Leanify.Types

-- w5appendlen
theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ ⟨_, c, d, q⟩ ⟨h1, h2, rfl⟩ _ _ _ _; exact ⟨h1.symm, h2.symm⟩, by
  unfold claim0; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ ⟨_, c, d, q⟩ ⟨h1, h2, rfl⟩ _ rfl _ rfl; have e : ∀ {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : G ≤ G), SimpleGraph.Walk.mapLe h p = p := fun p h => p.map_id
  dsimp only at h1 h2; subst h1 h2; rw [dite_eq_left ⟨rfl, rfl⟩]; simp [e]⟩

-- w5concat
theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ q hq h; refine ⟨h, ?_⟩; rintro rfl; rw [dite_eq_left h]; exact ⟨h, rfl, rfl⟩, by
  unfold claim1; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ q hq h hh; have e : ∀ {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : G ≤ G), SimpleGraph.Walk.mapLe h p = p := fun p h => p.map_id
  dsimp only at h; rw [dite_eq_left h] at hh; subst hh; rw [dite_eq_left h, dite_eq_left ⟨rfl, rfl⟩]; simp [e, SimpleGraph.Walk.concat_eq_append]⟩

-- w5take
theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ q hq r hr n hn; refine ⟨⟨hn, fun _ => hn⟩, ?_⟩; rintro ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩, by
  unfold claim2; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ q hq r hr n hn ⟨rfl, rfl⟩; have e : ∀ {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : G ≤ G), SimpleGraph.Walk.mapLe h p = p := fun p h => p.map_id
  clear hq hr; rw [dite_eq_left ⟨rfl, rfl⟩]; simp [e]⟩

-- w5tail
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ _ rfl; exact ⟨rfl, rfl, rfl⟩⟩

-- w5droplast
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ _ rfl; exact ⟨rfl, rfl, rfl⟩⟩

-- w5until
theorem proof5 : obligation5 := ⟨by
  unfold meaningful5; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ q hq r hr h; have h : z ∈ p.support := h; refine ⟨⟨h, fun _ => h⟩, ?_⟩; rintro ⟨rfl, rfl⟩; rw [dite_eq_left h, dite_eq_left h]; exact ⟨rfl, rfl⟩, by
  unfold claim5; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ q hq r hr h ⟨k, l⟩; have e : ∀ {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : G ≤ G), SimpleGraph.Walk.mapLe h p = p := fun p h => p.map_id
  have h : z ∈ p.support := h; clear hq hr; rw [dite_eq_left h] at k l; subst k l; rw [dite_eq_left ⟨rfl, rfl⟩]; simp [e]⟩

-- w5rotate
theorem proof6 : obligation6 := ⟨by
  unfold meaningful6; rintro V G x p ⟨h, -, -⟩ k; exact ⟨h, k⟩, by
  unfold claim6; rintro V G x ⟨_, a, b, p⟩ ⟨h, rfl, -⟩ k; have k : x ∈ p.support := k; dsimp only at h; subst h; rw [dite_eq_left ⟨rfl, k⟩]; exact ⟨rfl, rfl, rfl⟩⟩

-- w5rotate
theorem proof7 : obligation7 := ⟨by
  unfold meaningful7; rintro V G x p ⟨h, -, -⟩ k; exact ⟨h, k⟩, by
  unfold claim7; rintro V G x ⟨_, a, b, p⟩ ⟨h, rfl, -⟩ k; have k : x ∈ p.support := k; dsimp only at h; subst h; rw [dite_eq_left ⟨rfl, k⟩]; simp⟩

-- w5bypass
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩; classical exact ⟨p.bypass_isPath, ⟨rfl, p.bypass_isPath⟩, rfl, rfl⟩⟩

-- w5bypass
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩; classical exact_mod_cast p.length_bypass_le_length⟩

-- w5map
theorem proof10 : obligation10 := ⟨by
  unfold meaningful10; rintro V W _ H f ⟨_, a, b, p⟩ rfl h x y hxy; dsimp only at h hxy; subst h; exact hxy, by
  unfold claim10; rintro V W _ H f ⟨_, a, b, p⟩ rfl h; dsimp only at h; subst h; have k : ∀ x y, (SimpleGraph.comap f H).Adj x y → H.Adj (f x) (f y) := fun _ _ h => h; rw [dite_eq_left k]⟩

-- w5map
theorem proof11 : obligation11 := ⟨by
  unfold meaningful11; rintro V W _ H f ⟨_, a, b, p⟩ rfl h x y hxy; dsimp only at h hxy; subst h; exact hxy, by
  unfold claim11; rintro V W _ H f ⟨_, a, b, p⟩ rfl h; dsimp only at h; subst h; have k : ∀ x y, (SimpleGraph.comap f H).Adj x y → H.Adj (f x) (f y) := fun _ _ h => h; rw [dite_eq_left k]; simp⟩

-- w5transfer
theorem proof12 : obligation12 := ⟨by
  unfold meaningful12; rintro V G H A hA B hB ⟨_, a, b, p⟩ ⟨hp, rfl, -⟩ h; have k : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => (hB e).1 (h e ((hA e).2 (p.edges_subset_edgeSet he))); exact k, by
  unfold claim12; rintro V G H A hA B hB ⟨_, a, b, p⟩ ⟨hp, rfl, -⟩ h; have k : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => (hB e).1 (h e ((hA e).2 (p.edges_subset_edgeSet he))); rw [dite_eq_left k]; exact ⟨hp.transfer k, rfl, hp.transfer k⟩⟩

-- w5transfer
theorem proof13 : obligation13 := ⟨by
  unfold meaningful13; rintro V G H A hA B hB ⟨_, a, b, p⟩ ⟨hp, rfl, -⟩ h; have k : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => (hB e).1 (h e ((hA e).2 (p.edges_subset_edgeSet he))); exact k, by
  unfold claim13; rintro V G H A hA B hB ⟨_, a, b, p⟩ ⟨hp, rfl, -⟩ h; have k : ∀ e ∈ p.edges, e ∈ H.edgeSet := fun e he => (hB e).1 (h e ((hA e).2 (p.edges_subset_edgeSet he))); rw [dite_eq_left k]; ext e; simp⟩

-- w5subgraph
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro V G ⟨_, a, b, p⟩ rfl; ext x; simp⟩

-- w5subgraph
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; rintro V G ⟨_, a, b, p⟩ rfl; ext x; simp⟩

-- w5comp
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; rintro V G x y C hC h; obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.exact ((hC y).1 h); exact ⟨⟨G, x, y, p.reverse⟩, rfl, rfl, rfl⟩⟩

-- w5compwalk
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩; exact congrArg _ (SimpleGraph.ConnectedComponent.sound ⟨p⟩)⟩

-- w5compis
theorem proof18 : obligation18 := ⟨True.intro, by
  unfold claim18; intro V G x C hC; exact ⟨G.connectedComponentMk x, by ext y; exact (hC y).symm⟩⟩

-- w5compis
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; intro V G x C hC; exact (hC x).2 rfl⟩

-- w5compdis
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; rintro V G _ ⟨c, rfl⟩ _ ⟨d, rfl⟩ h; ext x; refine ⟨fun k => (h ?_).elim, fun k => absurd trivial k⟩; obtain ⟨rfl, rfl⟩ := k; rfl⟩

-- w5rep
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; rintro V G 𝒞 A C hC ⟨h1, h2⟩; obtain ⟨c, rfl⟩ := h1 C hC; obtain ⟨x, hx, -⟩ := h2.existsUnique_rep (c := c) hC; exact ⟨x, hx.1, hx.2⟩⟩

-- w5odd
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; rintro V G C ⟨c, -, rfl⟩; exact ⟨c, rfl⟩⟩

end GapWalkJC2.Proofs
