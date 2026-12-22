import GapUnblockJB56.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB56.Proofs
open GapUnblockJB56 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ X E hx
  exact hx⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ X U _
  exact ⟨rfl, rfl⟩⟩

end GapUnblockJB56.Proofs
