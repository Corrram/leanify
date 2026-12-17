import GapUnblockJB109.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB109.Proofs
open GapUnblockJB109 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X M _ P rfl
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X M _ G h
  exact h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X M _ s h
  exact h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X M _ Q rfl
  exact Q.2.isQuasicoherent⟩

end GapUnblockJB109.Proofs
