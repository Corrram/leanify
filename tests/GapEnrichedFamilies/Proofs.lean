import GapEnrichedFamilies.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEnrichedFamilies.Proofs
open GapEnrichedFamilies Leanify.Types CategoryTheory

theorem underlyingNonempty {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C]
    {A B : JFEnCatOf C} (F : JFEnFunctorOf C) (h : JFEnFunctorFromOf A F)
    (k : JFEnFunctorToOf B F) (X : JFEnObjectOf C) (u : JFEnObjectInOf A X) :
    JFCatHasObjOf (JFEnForgetOf B) := by
  change F.1 = A at h
  change F.2.1 = B at k
  change X.1 = A at u
  subst A B
  exact ⟨F.2.2.forget.obj (Eq.mp (congrArg (fun A : JFEnCatOf C => ForgetEnrichment C A) u) X.2)⟩

theorem componentIso {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C]
    (H : JFEnTransOf C) (h : JFEnIsoOf H) : JFEnComponentIsoOf H := by
  let _ : IsIso H.2.2.2.2.out := h
  intro X
  infer_instance

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h X u
  exact underlyingNonempty _ h.1 h.2 X u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h X
  exact componentIso _ h X⟩

end GapEnrichedFamilies.Proofs
