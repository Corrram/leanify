import GapYonedaExtensionInverses.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapYonedaExtensionInverses.Proofs
open GapYonedaExtensionInverses Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  exact (Yoneda.ext S.X S.Y S.p S.q S.a S.b S.h).hom_inv_id⟩

end GapYonedaExtensionInverses.Proofs
