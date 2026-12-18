import GapUnblockJB264.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB264.Proofs
open GapUnblockJB264 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ f
  exact f.spectral'.continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ Y _ _ f
  exact f.toContinuousOrderHom.continuous_toFun⟩

end GapUnblockJB264.Proofs
