import GapTrifunctorLocalizationLiftIso.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapTrifunctorLocalizationLiftIso.Proofs
open GapTrifunctorLocalizationLiftIso Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.a₁
  let := S.b₁
  let := S.a₂
  let := S.b₂
  let := S.a₃
  let := S.b₃
  exact S.t.iso.hom_inv_id⟩

end GapTrifunctorLocalizationLiftIso.Proofs
