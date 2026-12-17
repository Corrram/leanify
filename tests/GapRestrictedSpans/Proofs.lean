import GapRestrictedSpans.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapRestrictedSpans.Proofs
open GapRestrictedSpans Leanify.Types CategoryTheory

theorem spanLeg {C : Type} [Leanify.Types.SmallCategory C] (S : JFHDSpanOf C) :
    JFHDLeftLegOf S ∈ JFHDLeftClassOf (JFHDSpanFromOf S) :=
  S.2.2.2.2.wl
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  rename_i h
  rw [h]
  apply spanLeg⟩

end GapRestrictedSpans.Proofs
