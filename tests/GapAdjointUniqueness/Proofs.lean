import GapAdjointUniqueness.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjointUniqueness.Proofs
open GapAdjointUniqueness Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact CategoryTheory.Adjunction.unit_leftAdjointUniq_hom A.2.2.2.2.1 A.2.2.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  exact CategoryTheory.Adjunction.leftAdjointUniq_hom_counit A.2.2.2.2.1 A.2.2.2.2.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c A
  exact CategoryTheory.Adjunction.unit_rightAdjointUniq_hom A.2.2.2.2.1 A.2.2.2.2.2⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c A
  exact CategoryTheory.Adjunction.rightAdjointUniq_hom_counit A.2.2.2.2.1 A.2.2.2.2.2⟩

end GapAdjointUniqueness.Proofs
