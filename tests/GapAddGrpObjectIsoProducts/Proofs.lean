import GapAddGrpObjectIsoProducts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapAddGrpObjectIsoProducts.Proofs
open GapAddGrpObjectIsoProducts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.c
  let := S.u
  let := S.v
  let := S.h
  exact (AddGrp.mkIso' S.e).hom_inv_id⟩

end GapAddGrpObjectIsoProducts.Proofs
