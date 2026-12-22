import GapBicategoryFunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBicategoryFunctors.Proofs
open GapBicategoryFunctors Leanify.Types CategoryTheory

theorem strongLax {B C : Type} [Leanify.Types.SmallBicategory B] [Leanify.Types.SmallBicategory C]
    (F : JFBiPseudofunctorOf B C) : JFBiLaxFunctorStrongOf (JFBiToLaxFunctorOf F) := by
  constructor
  · intro X
    change IsIso (F.mapId X).inv
    infer_instance
  · intro X Y Z f g
    change IsIso (F.mapComp f g).inv
    infer_instance

theorem strongOplax {B C : Type} [Leanify.Types.SmallBicategory B] [Leanify.Types.SmallBicategory C]
    (F : JFBiPseudofunctorOf B C) : JFBiOplaxFunctorStrongOf (JFBiToOplaxFunctorOf F) := by
  constructor
  · intro X
    change IsIso (F.mapId X).hom
    infer_instance
  · intro X Y Z f g
    change IsIso (F.mapComp f g).hom
    infer_instance


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  subst_vars
  apply strongLax⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  subst_vars
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  subst_vars
  apply strongOplax⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intros
  subst_vars
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intros
  subst_vars
  rfl⟩

end GapBicategoryFunctors.Proofs
