import GapUnblockJB72.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB72.Proofs
open GapUnblockJB72 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X _ a x rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X _ x ⟨y, g⟩ _
  simp⟩

end GapUnblockJB72.Proofs
