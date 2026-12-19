import GapCoconstantSectionValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoconstantSectionValues.Proofs
open GapCoconstantSectionValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.a
  let := S.b
  let := S.d
  let := S.s
  exact ⟨(CategoryTheory.GrothendieckTopology.IsLocalSite.coconstantSheafΓNatIsoId.{0} S.J S.A).app S.X⟩⟩

end GapCoconstantSectionValues.Proofs
