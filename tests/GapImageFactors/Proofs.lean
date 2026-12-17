import GapImageFactors.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapImageFactors.Proofs
open GapImageFactors Leanify.Types CategoryTheory

theorem imageUniversal {C : Type} [Leanify.Types.SmallCategory C] (A : JFDDImageOf C) :
    JFDDIsImageOf (JFDDImageMonoOf A) := ⟨A.2.2.2.isImage⟩

theorem strongUniversal {C : Type} [Leanify.Types.SmallCategory C] (A : JFDDStrongEpiMonoOf C) :
    JFDDIsImageOf (JFDDStrongEpiMonoMonoOf A) := ⟨A.2.2.2.toMonoIsImage⟩

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  subst_vars
  apply imageUniversal⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intros
  subst_vars
  apply strongUniversal⟩

end GapImageFactors.Proofs
