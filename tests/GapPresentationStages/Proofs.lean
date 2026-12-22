import GapPresentationStages.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapPresentationStages.Proofs
open GapPresentationStages Leanify.Types CategoryTheory

theorem stageCommutes {C : Type} [Leanify.Types.SmallCategory C] (P : JFSVtStageOf C) :
    JFSVtStageCommOf P := P.2.2.2.2.2.2.hom.1.w
theorem compatibleImage {C : Type} [Leanify.Types.SmallCategory C] (P : JFSVtImageOf C) :
    JFSVtFactorOf P := by
  let := P.hf
  let := P.hg
  exact CategoryTheory.Limits.ImageMap.factor_map P.sq P.m
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply stageCommutes⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply compatibleImage⟩

end GapPresentationStages.Proofs
