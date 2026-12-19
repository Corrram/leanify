import GapGaloisFiberTransports.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapGaloisFiberTransports.Proofs
open GapGaloisFiberTransports Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.g
  let := S.i
  let := S.a
  exact PreGaloisCategory.evaluationEquivOfIsGalois_symm_fiber S.F S.A S.x S.y⟩

end GapGaloisFiberTransports.Proofs
