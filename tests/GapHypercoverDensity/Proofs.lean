import GapHypercoverDensity.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapHypercoverDensity.Proofs
open GapHypercoverDensity Leanify.Types CategoryTheory

theorem densityCover {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (H : JFHyperDenseOf C D) : JFCoveringSieveOf (JFHyperTargetOf H) (JFHyperSieveOf (JFHyperForgetOf H)) :=
  H.2.2.2.2.mem₀
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  rw [h.1,h.2]
  apply densityCover⟩

end GapHypercoverDensity.Proofs
