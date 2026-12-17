import GapFunctorialResolution.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFunctorialResolution.Proofs
open GapFunctorialResolution Leanify.Types CategoryTheory

theorem augEpi {C A : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory A]
    (R : JFFuncLResOf C A) (X : A) : Epi (JFFuncLResMapOf R X) :=
  R.2.epi_π_app X



theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intros
  apply augEpi⟩

end GapFunctorialResolution.Proofs
