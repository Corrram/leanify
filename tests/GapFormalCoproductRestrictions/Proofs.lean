import GapFormalCoproductRestrictions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFormalCoproductRestrictions.Proofs
open GapFormalCoproductRestrictions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.h
  exact (inferInstance : CategoryTheory.IsIso (((CategoryTheory.Limits.FormalCoproduct.evalOpCompInlIsoId.{0} S.D C).hom.app S.F).app S.X))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.h
  exact (inferInstance : CategoryTheory.IsIso (((CategoryTheory.Limits.FormalCoproduct.evalCompInclIsoId.{0} S.D C).hom.app S.F).app S.X))⟩

end GapFormalCoproductRestrictions.Proofs
