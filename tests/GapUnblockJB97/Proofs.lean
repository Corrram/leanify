import GapUnblockJB97.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB97.Proofs
open GapUnblockJB97 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X A _ s _
  exact s.2.nonDegenerate⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X A _ C _ h
  exact C.2.isProper_pairing_iff.mpr h⟩

end GapUnblockJB97.Proofs
