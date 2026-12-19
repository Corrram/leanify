import GapCovariantRepresentableColimits.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCovariantRepresentableColimits.Proofs
open GapCovariantRepresentableColimits Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S h
  change S.2 = CategoryTheory.Coyoneda.colimitCocone S.1 at h
  rw [h]
  exact ⟨CategoryTheory.Coyoneda.colimitCoconeIsColimit _⟩⟩

end GapCovariantRepresentableColimits.Proofs
