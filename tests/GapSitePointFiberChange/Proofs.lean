import GapSitePointFiberChange.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSitePointFiberChange.Proofs
open GapSitePointFiberChange Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.h
  let := S.l
  let := S.b
  let := S.d
  let := S.f
  exact S.p.toPresheafFiber_presheafFiberCompIso_hom_app S.F S.X S.x S.P⟩

end GapSitePointFiberChange.Proofs
