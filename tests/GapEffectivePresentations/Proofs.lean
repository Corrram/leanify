import GapEffectivePresentations.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapEffectivePresentations.Proofs
open GapEffectivePresentations Leanify.Types CategoryTheory

theorem effectiveEpi {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D]
    (P : JFPDnEffectiveOf C D) : EffectiveEpi (JFPDnEffectiveArrowOf P) := P.2.2.effectiveEpi
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply effectiveEpi⟩

end GapEffectivePresentations.Proofs
