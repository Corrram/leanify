import GapCommMonObjectIsoProducts.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCommMonObjectIsoProducts.Proofs
open GapCommMonObjectIsoProducts Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.c
  let := S.b
  let := S.u
  let := S.v
  let := S.i
  let := S.j
  let := S.h
  exact (CommMon.mkIso' S.e).hom_inv_id⟩

end GapCommMonObjectIsoProducts.Proofs
