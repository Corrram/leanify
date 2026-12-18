import GapSlicePullbacks.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSlicePullbacks.Proofs
open GapSlicePullbacks Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let _ := S.2.2.2.2.2
  exact ((Over.forget _).mapIso ((ChosenPullbacksAlong.pullbackIsoOverPullback S.2.2.2.2.1).app (Over.mk S.2.2.2.1))).isIso_hom⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c S
  rfl⟩

end GapSlicePullbacks.Proofs
