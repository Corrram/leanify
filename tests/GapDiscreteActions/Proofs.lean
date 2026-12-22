import GapDiscreteActions.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDiscreteActions.Proofs
open GapDiscreteActions Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G t m c A U
  let _ : DiscreteTopology (JFDAzSpaceOf A) := A.A.property
  exact isOpen_discrete U⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  exact map_zero A.2.2⟩

end GapDiscreteActions.Proofs
