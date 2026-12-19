import GapIteratedColimitComponents.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapIteratedColimitComponents.Proofs
open GapIteratedColimitComponents Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  let := S.a
  let := S.b
  exact CategoryTheory.Limits.colimitFlipCompColimIsoColimitCompColim_ι_ι_hom S.F S.i S.j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  let := S.a
  let := S.b
  exact CategoryTheory.Limits.colimitUncurryIsoColimitCompColim_ι_hom S.F (j := S.i) (k := S.j)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  let := S.a
  let := S.b
  exact CategoryTheory.Limits.colimitIsoColimitCurryCompColim_ι_hom S.F (j := S.i) (k := S.j)⟩

end GapIteratedColimitComponents.Proofs
