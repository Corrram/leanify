import GapShiftCompatibility.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapShiftCompatibility.Proofs
open GapShiftCompatibility Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.2.2.1
  let _ := S.2.2.2.1
  let _ := S.2.2.2.2.2.1
  exact ((Functor.CommShift.commShiftIso S.2.2.2.2.1 S.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c T h
  let _ := T.2.2.1
  let _ := T.2.2.2.1
  let _ := T.2.2.2.2.2.2.1
  let _ := T.2.2.2.2.2.2.2.1
  exact NatTrans.CommShift.of_core h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c T h
  let _ := T.2.2.1
  let _ := T.2.2.2.1
  let _ := T.2.2.2.2.2.2.1
  let _ := T.2.2.2.2.2.2.2.1
  intro a
  exact ⟨h.shift_comm a⟩⟩

end GapShiftCompatibility.Proofs
