import GapLocalizedFunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalizedFunctors.Proofs
open GapLocalizedFunctors Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.2.2.2.1.2
  exact ((Localization.fac S.2.2.2.2.1.1 S.2.2.2.2.1.2 S.2.2.2.1.1).app S.2.2.2.2.2).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let _ := S.2.2.2.2.2.2.1
  exact ((Localization.Lifting.iso S.2.2.2.1.1 S.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2.1).app S.2.2.2.2.2.2.2).isIso_hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  let _ := S.hL
  let _ := S.hF
  let _ := S.hG
  exact Localization.liftNatTrans_app S.L S.W S.F S.G S.H S.K S.m S.X⟩

end GapLocalizedFunctors.Proofs
