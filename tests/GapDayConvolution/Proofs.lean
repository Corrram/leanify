import GapDayConvolution.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDayConvolution.Proofs
open GapDayConvolution Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  assumption⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i P h
  let _ := P.2.2
  exact MonoidalCategory.DayConvolution.leftKanExtension P.1 P.2.1⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  rename_i P h c
  exact ⟨P.2.2.2.isLimitWedge c⟩⟩

end GapDayConvolution.Proofs
