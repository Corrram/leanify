import GapUnblockJB93.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB93.Proofs
open GapUnblockJB93 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro V G p rfl
  exact ⟨p.2.2.2.property.isTrail, rfl, p.2.2.2.property.isTrail⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro V X _ G f ⟨h, rfl⟩
  exact h.p.injective⟩

end GapUnblockJB93.Proofs
