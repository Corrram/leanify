import GapUnderlyingArrows.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnderlyingArrows.Proofs
open GapUnderlyingArrows Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  exact Kleisli.hom_ext h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h
  exact Cokleisli.hom_ext _ h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C hC h A
  exact A.2.2.2.2.comm⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C hC h A
  exact A.2.2.2.2.comm⟩

end GapUnderlyingArrows.Proofs
