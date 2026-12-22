import GapAbelianDerivedValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAbelianDerivedValues.Proofs
open GapAbelianDerivedValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c h S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c h S
  let _ := S.ab
  let _ := S.res
  let _ := S.add
  exact (S.P.isoLeftDerivedObj S.F S.n).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c h S
  let _ := S.ab
  let _ := S.res
  let _ := S.add
  have u := congr_app (NatTrans.leftDerived_id S.F S.n) S.X
  exact u.symm ▸ (inferInstance : IsIso ((𝟙 (S.F.leftDerived S.n) : S.F.leftDerived S.n ⟶ _).app S.X))⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c h S
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c h S
  let _ := S.ab
  let _ := S.res
  let _ := S.add
  exact (S.P.isoRightDerivedObj S.F S.n).isIso_hom⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c h S
  let _ := S.ab
  let _ := S.res
  let _ := S.add
  have u := congr_app (NatTrans.rightDerived_id S.F S.n) S.X
  exact u.symm ▸ (inferInstance : IsIso ((𝟙 (S.F.rightDerived S.n) : S.F.rightDerived S.n ⟶ _).app S.X))⟩

end GapAbelianDerivedValues.Proofs
