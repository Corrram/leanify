import GapWalkJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapWalkJC1.Proofs
open GapWalkJC1 Leanify.Types

-- w5trail
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro V G ⟨_, a, b, p⟩ ⟨h, rfl, -⟩; exact ⟨h.isTrail, rfl, h.isTrail⟩⟩

-- w5cycle
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro V G ⟨_, a, b, p⟩ ⟨⟨h, hc⟩, rfl, -⟩; exact ⟨⟨h, hc.isCircuit⟩, rfl, ⟨h, hc.isCircuit⟩⟩⟩

-- w5cycle
theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro V G ⟨_, a, b, p⟩ ⟨⟨h, hc⟩, rfl, -⟩; have := hc.three_le_length; simp only [SimpleGraph.Walk.length_copy] at this; exact_mod_cast this⟩

-- w5closed
theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro V G ⟨_, a, b, p⟩ ⟨⟨h, hc⟩, rfl, -⟩; exact ⟨h, rfl, h⟩⟩

-- w5closed
theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro V G ⟨_, a, b, p⟩ ⟨⟨h, hc⟩, rfl, -⟩; cases h; exact ⟨hc.isTrail, rfl, hc.isTrail⟩⟩

-- w5hampath
theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro V G ⟨_, a, b, p⟩ ⟨h, rfl, -⟩; classical
  ext x; simpa using h.mem_support x⟩

-- w5hampath
theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; rintro V G ⟨_, a, b, p⟩ ⟨h, rfl, -⟩; classical exact ⟨h.isPath, rfl, h.isPath⟩⟩

-- w5hamcycle
theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; rintro V G ⟨_, a, b, p⟩ ⟨⟨h, hc⟩, rfl, -⟩; classical
  cases h; ext x; simpa using hc.mem_support x⟩

-- w5hamcycle
theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; rintro V G ⟨_, a, b, p⟩ ⟨⟨h, hc⟩, rfl, -⟩; classical exact ⟨⟨h, hc.isCycle⟩, rfl, ⟨h, hc.isCycle⟩⟩⟩

-- w5trivial
theorem proof9 : obligation9 := ⟨True.intro, by
  unfold claim9; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ h; exact h.eq⟩

-- w5triviallen
theorem proof10 : obligation10 := ⟨True.intro, by
  unfold claim10; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩; simp⟩

-- w5chordless
theorem proof11 : obligation11 := ⟨True.intro, by
  unfold claim11; intro V G x; exact SimpleGraph.Walk.isChordless_iff_forall_mem_edges.2 fun u v hu hv h => by simp at hu hv; subst hu hv; exact absurd h (G.irrefl)⟩

-- w5chordless
theorem proof12 : obligation12 := ⟨True.intro, by
  unfold claim12; intro V G x; simp⟩

-- w5subwalk
theorem proof13 : obligation13 := ⟨True.intro, by
  unfold claim13; rintro V G ⟨_, a, b, p⟩ ⟨h, rfl, -⟩ ⟨_, c, d, q⟩ ⟨k, hq⟩; have e : ∀ {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : G ≤ G), SimpleGraph.Walk.mapLe h p = p := fun p h => p.map_id
  dsimp only at k; subst k; dsimp only at hq; rw [e] at hq; have hp : q.IsPath := SimpleGraph.Walk.isPath_of_isSubwalk hq h; exact ⟨hp, rfl, hp⟩⟩

-- w5sublen
theorem proof14 : obligation14 := ⟨True.intro, by
  unfold claim14; rintro V G ⟨_, a, b, p⟩ rfl ⟨_, c, d, q⟩ ⟨k, hq⟩; have e : ∀ {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (h : G ≤ G), SimpleGraph.Walk.mapLe h p = p := fun p h => p.map_id
  dsimp only at k; subst k; dsimp only at hq; rw [e] at hq; exact_mod_cast SimpleGraph.Walk.length_le_of_isSubwalk hq⟩

-- w5support
theorem proof15 : obligation15 := ⟨True.intro, by
  unfold claim15; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ _ rfl; simp⟩

-- w5edges
theorem proof16 : obligation16 := ⟨True.intro, by
  unfold claim16; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩; simp⟩

-- w5edgeset
theorem proof17 : obligation17 := ⟨True.intro, by
  unfold claim17; rintro V G ⟨_, a, b, p⟩ rfl A hA B hB e he; exact (hB e).2 (p.edges_subset_edgeSet ((hA e).1 he))⟩

-- w5start
theorem proof18 : obligation18 := ⟨by
  unfold meaningful18; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ _ rfl; exact fun _ => ⟨_, rfl⟩, by
  unfold claim18; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ _ rfl _ rfl; simp⟩

-- w5second
theorem proof19 : obligation19 := ⟨True.intro, by
  unfold claim19; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ _ rfl h; exact p.adj_snd h⟩

-- w5penult
theorem proof20 : obligation20 := ⟨True.intro, by
  unfold claim20; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ _ rfl h; exact p.adj_penultimate h⟩

-- w5reverse
theorem proof21 : obligation21 := ⟨True.intro, by
  unfold claim21; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩; exact ⟨rfl, rfl, rfl⟩⟩

-- w5reverse
theorem proof22 : obligation22 := ⟨True.intro, by
  unfold claim22; rintro V G x y ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩; simp⟩

-- w5append
theorem proof23 : obligation23 := ⟨by
  unfold meaningful23; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ ⟨_, c, d, q⟩ ⟨h1, h2, rfl⟩; exact ⟨h1.symm, h2.symm⟩, by
  unfold claim23; rintro V G x y z ⟨_, a, b, p⟩ ⟨rfl, rfl, rfl⟩ ⟨_, c, d, q⟩ ⟨h1, h2, rfl⟩; dsimp only at h1 h2; subst h1 h2; simp⟩

end GapWalkJC1.Proofs
