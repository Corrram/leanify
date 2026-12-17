import GapUnblockJB82.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB82.Proofs
open GapUnblockJB82 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ P
  let i : Fin P.1.val := ⟨0, lt_of_lt_of_le (by decide : 0 < 3) P.1.property⟩
  exact ⟨P.2.vertices i, i, rfl⟩⟩

end GapUnblockJB82.Proofs
