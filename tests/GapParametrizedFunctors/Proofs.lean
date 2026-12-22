import GapParametrizedFunctors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapParametrizedFunctors.Proofs
open GapParametrizedFunctors Leanify.Types CategoryTheory

theorem preserves {C : Type} [Leanify.Types.SmallCategory C] (A : JFEnAdjOf C) :
    JFEnAdjColimOf A := fun X => (A.2.2.2.2.adj X).leftAdjoint_preservesColimits

theorem parameterMono {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (H : JFEnParamOf C D) (h : JFEnParamIsIsoOf H) : JFEnParamMonoOf H := by
  intro X a
  let _ := h X a
  infer_instance
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i X
  exact preserves _ X⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  rename_i h X a
  exact parameterMono _ h X a⟩

end GapParametrizedFunctors.Proofs
