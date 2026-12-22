import GapSheafificationComparisonComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSheafificationComparisonComponents.Proofs
open GapSheafificationComparisonComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.a
  let _ := S.b
  let _ := S.d
  let _ := S.e
  exact CategoryTheory.congr_app (CategoryTheory.sheafComposeIso_hom_fac S.J S.F S.P) (Opposite.op S.X)⟩

end GapSheafificationComparisonComponents.Proofs
