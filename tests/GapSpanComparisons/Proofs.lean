import GapSpanComparisons.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSpanComparisons.Proofs
open GapSpanComparisons Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC A
  exact A.2.2.2.2.2.2.hom_l⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C hC A
  exact A.2.2.2.2.2.2.hom_r⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC A X Y Z f g
  let _ : ChosenPullbacksAlong g := A g
  exact ChosenPullbacksAlong.condition⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC A
  exact A.2.2.iso_hom_fst⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro J i hi K j hj h
  change i.1 = J at hi
  change j.1 = K at hj
  subst J K
  rw [h]⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro J i hi K j hj h
  change i.1 = J at hi
  change j.1 = K at hj
  subst J K
  rw [h]⟩

end GapSpanComparisons.Proofs
