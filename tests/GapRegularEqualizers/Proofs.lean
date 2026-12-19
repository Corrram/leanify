import GapRegularEqualizers.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRegularEqualizers.Proofs
open GapRegularEqualizers Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c F h X B f e t ht
  exact CategoryTheory.regularTopology.EqualizerCondition.bijective_mapToEqualizer_pullback' h t ht⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c F h
  exact CategoryTheory.regularTopology.EqualizerCondition.mk' F h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A
  exact CategoryTheory.regularTopology.equalizerCondition_of_natIso A.2.2.2⟩

end GapRegularEqualizers.Proofs
