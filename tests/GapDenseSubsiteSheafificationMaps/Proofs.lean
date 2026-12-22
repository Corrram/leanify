import GapDenseSubsiteSheafificationMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapDenseSubsiteSheafificationMaps.Proofs
open GapDenseSubsiteSheafificationMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.a
  let := S.c
  let := S.e
  let := S.w
  exact Functor.IsDenseSubsite.sheafifyHomEquivOfIsEquivalence_naturality_right S.J S.K S.G S.f S.g⟩

end GapDenseSubsiteSheafificationMaps.Proofs
