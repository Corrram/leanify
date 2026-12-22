import GapUnblockJB104.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB104.Proofs
open GapUnblockJB104 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X s rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X w rfl
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; rintro X w rfl
  rfl⟩

end GapUnblockJB104.Proofs
