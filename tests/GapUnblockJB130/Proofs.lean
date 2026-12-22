import GapUnblockJB130.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB130.Proofs
open GapUnblockJB130 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact ⟨f.open_source, f.open_target⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact (show ContMDiffMap _ _ _ _ _ from f.2).contMDiff.continuous⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro x
  exact x.2.property⟩

end GapUnblockJB130.Proofs
