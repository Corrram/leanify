import GapStrongPseudofunctorAssociatorValues.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapStrongPseudofunctorAssociatorValues.Proofs
open GapStrongPseudofunctorAssociatorValues Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C hC S
  let := S.d
  open CategoryTheory.Pseudofunctor.StrongTrans in
    exact (Pseudofunctor.StrongTrans.associator S.η S.θ S.ι).hom_inv_id⟩

end GapStrongPseudofunctorAssociatorValues.Proofs
