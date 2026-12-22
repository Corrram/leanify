import GapUnblockJB452.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB452.Proofs
open GapUnblockJB452 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  exact p.1.norm_changeOriginSeriesTerm p.2.1 p.2.2.1 p.2.2.2.val p.2.2.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact FormalMultilinearSeries.changeOriginIndexEquiv.symm_apply_apply p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact FormalMultilinearSeries.changeOriginIndexEquiv.apply_symm_apply p⟩

end GapUnblockJB452.Proofs
