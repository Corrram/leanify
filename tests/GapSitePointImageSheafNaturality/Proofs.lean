import GapSitePointImageSheafNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSitePointImageSheafNaturality.Proofs
open GapSitePointImageSheafNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.e
  let := S.h
  let := S.l
  let := S.a
  exact (S.t.sheafFiberMapIso S.F S.K S.E).hom.naturality S.f⟩

end GapSitePointImageSheafNaturality.Proofs
