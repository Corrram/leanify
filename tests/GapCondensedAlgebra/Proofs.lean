import GapCondensedAlgebra.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCondensedAlgebra.Proofs
open GapCondensedAlgebra Leanify.Types CategoryTheory

theorem discreteModule {R : Type} [Ring R] (M : JFCondensedModOf R) :
    JFCondensedModDiscreteOf M ↔ JFCondensedSetDiscreteOf (JFCondensedModSetOf M) :=
  CondensedMod.isDiscrete_iff_isDiscrete_forget _ M

theorem discreteGroup (M : JFCondensedAbOf) :
    JFCondensedAbDiscreteOf M ↔ JFCondensedSetDiscreteOf (JFCondensedAbSetOf M) :=
  CondensedMod.isDiscrete_iff_isDiscrete_forget _ M

theorem freeIso {X Y : JFCondensedSetOf} (h : JFCondensedSetIsoOf Y X) :
    JFCondensedAbIsoOf (JFCondensedFreeAbOf Y) (JFCondensedFreeAbOf X) :=
  ⟨Condensed.freeAb.mapIso h.some⟩


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply discreteModule⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  apply discreteGroup⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intros
  subst_vars
  apply freeIso
  assumption⟩

end GapCondensedAlgebra.Proofs
