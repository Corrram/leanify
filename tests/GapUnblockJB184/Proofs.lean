import GapUnblockJB184.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB184.Proofs
open GapUnblockJB184 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ B
  exact B.definite⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ B
  exact B.re_inner_nonneg⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro H
  let := H.norm
  let := H.inner
  exact H.representation.coeCLM_injective⟩

end GapUnblockJB184.Proofs
