import GapUnblockJB252.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB252.Proofs
open GapUnblockJB252 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro P h
  cases h
  exact isReduced_localizationPreserves⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro P h
  cases h
  exact isReduced_ofLocalizationMaximal⟩

end GapUnblockJB252.Proofs
