import GapLocalSitePointFiberNaturality.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapLocalSitePointFiberNaturality.Proofs
open GapLocalSitePointFiberNaturality Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  let := S.h
  let := S.l
  let := S.s
  exact (GrothendieckTopology.IsLocalSite.pointSheafFiberIso.{0} S.J S.D).hom.naturality S.f⟩

end GapLocalSitePointFiberNaturality.Proofs
