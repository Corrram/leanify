import GapCoverByImageMembership.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoverByImageMembership.Proofs
open GapCoverByImageMembership Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  exact ⟨⟨S.Z, S.f, S.g, rfl⟩⟩⟩

end GapCoverByImageMembership.Proofs
