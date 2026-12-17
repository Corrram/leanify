import GapUnblockJB55.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB55.Proofs
open GapUnblockJB55 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro C _ X J S ⟨_, rfl⟩
  exact S.2.2.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro C _ X J S ⟨hx, _⟩ a rfl
  exact hx⟩

end GapUnblockJB55.Proofs
