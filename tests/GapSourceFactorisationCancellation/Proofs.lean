import GapSourceFactorisationCancellation.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSourceFactorisationCancellation.Proofs
open GapSourceFactorisationCancellation Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  change inv S.e.hom ≫ S.e.hom ≫ S.A.e = S.A.e
  simp⟩

end GapSourceFactorisationCancellation.Proofs
