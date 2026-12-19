import GapChosenPullbackLiftComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapChosenPullbackLiftComponents.Proofs
open GapChosenPullbackLiftComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.ch
  exact CategoryTheory.ChosenPullbacksAlong.lift_fst S.a S.b S.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.ch
  exact CategoryTheory.ChosenPullbacksAlong.lift_snd S.a S.b S.h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC S
  let := S.2
  intro Y
  infer_instance⟩

end GapChosenPullbackLiftComponents.Proofs
