import GapUnblockJB47.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB47.Proofs
open GapUnblockJB47 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro P X h
  subst h
  exact X.2.prop⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro P X _
  exact ⟨X.2.is_compact, X.2.is_hausdorff⟩⟩

end GapUnblockJB47.Proofs
