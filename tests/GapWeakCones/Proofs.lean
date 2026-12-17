import GapWeakCones.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapWeakCones.Proofs
open GapWeakCones Leanify.Types CategoryTheory

section
variable {C : Type} [Leanify.Types.SmallCategory C]

theorem weakRetract {J : Type} [Leanify.Types.SmallCategory J] [Limits.HasLimits C]
    (F : UFunctorOf J C) (W : JFWeakConeOf J C) (hw : JFWeakConeOnOf F W) :
    JDRetractObjOf (JFWeakConeVertexOf W) (ULimitOf F) := by
  obtain ⟨G, W⟩ := W
  change G = F at hw
  subst G
  exact ⟨Limits.IsWeakLimit.retractOfIsLimit (Limits.limit.isLimit F) W.isWeakLimit⟩
end


theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro J _ C _ _ F W hw X h
  subst X
  exact weakRetract F W hw⟩

end GapWeakCones.Proofs
