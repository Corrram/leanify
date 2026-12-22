import GapAdmissibleSubcategoryKernels.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAdmissibleSubcategoryKernels.Proofs
open GapAdmissibleSubcategoryKernels Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.p
  let := S.z
  let := S.h
  let := S.a
  let := S.t
  let := S.d
  let := S.q
  let := S.u
  let := S.v
  exact Triangulated.AbelianSubcategory.hasKernel_of_admissibleMorphism S.w S.f⟩

end GapAdmissibleSubcategoryKernels.Proofs
