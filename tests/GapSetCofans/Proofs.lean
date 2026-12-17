import GapSetCofans.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSetCofans.Proofs
open GapSetCofans Leanify.Types CategoryTheory

theorem classRep {C : Type} [Leanify.Types.SmallCategory C] (x : JFSVtQuotOf C) :
    JFSVtHasRepOf x := (JDSetFun x.1).ιColimitType_jointly_surjective x.2
theorem cofanInj {C : Type} (P : JFSVtCofanOf C) (h : JFSVtColimitOf P) :
    JFSVtInjectiveOf P := CategoryTheory.Limits.CofanTypes.inj_injective_of_isColimit h
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply classRep⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i P h i
  exact cofanInj P h i⟩

end GapSetCofans.Proofs
