import GapUnblockJB123.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB123.Proofs
open GapUnblockJB123 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro D
  exact D.ι_isOpenEmbedding⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro D
  exact D.toTopGlueData.ι_isOpenEmbedding⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro D
  exact D.toPresheafedSpaceGlueData.toTopGlueData.ι_isOpenEmbedding⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intros
  rfl⟩

end GapUnblockJB123.Proofs
