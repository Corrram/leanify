import GapUnblockJB100.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB100.Proofs
open GapUnblockJB100 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X e rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X T rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X p rfl
  rfl⟩

end GapUnblockJB100.Proofs
