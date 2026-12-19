import GapAdjunctionComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdjunctionComponents.Proofs
open GapAdjunctionComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact conjugateEquiv_counit S.a S.b S.t S.X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  exact mateEquiv_counit S.a S.b S.t S.X⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C c S
  exact Adjunction.comp_counit_app S.a S.b S.X⟩

end GapAdjunctionComponents.Proofs
