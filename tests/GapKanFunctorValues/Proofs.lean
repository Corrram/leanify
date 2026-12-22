import GapKanFunctorValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapKanFunctorValues.Proofs
open GapKanFunctorValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  let _ := S.2.2.1.2
  exact congr_app (congr_app (Functor.lanAdjunction_unit S.2.2.1.1 C) S.2.2.2.1) S.2.2.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c S
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C c S
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro C c S
  let _ := S.2.2.1.2
  exact congr_app (congr_app (Functor.ranAdjunction_counit S.2.2.1.1 C) S.2.2.2.1) S.2.2.2.2⟩

end GapKanFunctorValues.Proofs
