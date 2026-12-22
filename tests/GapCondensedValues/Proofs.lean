import GapCondensedValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCondensedValues.Proofs
open GapCondensedValues Leanify.Types CategoryTheory

theorem valueIso {C : Type} [Leanify.Types.SmallCategory C]
    {F G : JFCondensedObjOf C} (S : JBCompHausOf) (h : JFCondensedObjectIsoOf G F) :
    Nonempty (JFCondensedValueOf F S ≅ JFCondensedValueOf G S) := by
  exact ⟨((CategoryTheory.sheafToPresheaf _ _).mapIso h.some).app (Opposite.op S)⟩
theorem lightValueIso {C : Type} [Leanify.Types.SmallCategory C]
    {F G : JFLightCondensedObjOf C} (S : JBLightProfiniteOf) (h : JFLightCondensedObjectIsoOf G F) :
    Nonempty (JFLightCondensedValueOf F S ≅ JFLightCondensedValueOf G S) := by
  exact ⟨((CategoryTheory.sheafToPresheaf _ _).mapIso h.some).app (Opposite.op S)⟩


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  subst_vars
  apply valueIso
  assumption⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  subst_vars
  apply lightValueIso
  assumption⟩

end GapCondensedValues.Proofs
