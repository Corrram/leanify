import GapSortQC12.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapSortQC12.Proofs
open GapSortQC12 Leanify.Types

theorem proof0 : obligation0 := ⟨by
  unfold meaningful0; intro V G v w h; exact h, by
  unfold claim0; intro V G v w h; rw [dite_eq_left h]; exact SimpleGraph.Subgraph.subgraphOfAdj_connected h⟩

theorem proof1 : obligation1 := ⟨by
  unfold meaningful1; intros; exact Set.toFinite _, by
  unfold claim1; intro V _ G M h v; obtain ⟨w, hw, hu⟩ := SimpleGraph.Subgraph.isPerfectMatching_iff.1 h.2 v; have : M.snd.neighborSet v = {w} := Set.ext fun u => ⟨hu u, fun e => by rw [e]; exact hw⟩
  rw [this, Set.ncard_singleton, Nat.cast_one]⟩

theorem proof2 : obligation2 := ⟨by
  unfold meaningful2; intro V G; exact le_refl G, by
  unfold claim2; intro V G; rw [dite_eq_left (le_refl G)]; exact SimpleGraph.toSubgraph.isSpanning G _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro V G v hv w hw h; simp_all [SimpleGraph.deleteUniversalVerts]⟩

theorem proof4 : obligation4 := ⟨by
  unfold meaningful4; intro V W G K H e A f h _; subst e; exact h, by
  unfold claim4; intro V W G K H e A f h k; subst e; subst k; rw [dite_eq_left h]; exact congrArg (· '' H.snd.verts) (Classical.choose_spec h)⟩

end GapSortQC12.Proofs
