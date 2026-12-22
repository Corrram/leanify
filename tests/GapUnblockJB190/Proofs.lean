import GapUnblockJB190.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB190.Proofs
open GapUnblockJB190 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X p
  let := p
  exact fun _ h => cauchySeq_tendsto_of_complete h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X p
  let := p
  exact fun _ h => cauchySeq_tendsto_of_complete h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ d
  exact fun _ _ h => d.eq_of_edist_eq_zero h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ d
  exact d.edist_comm⟩

end GapUnblockJB190.Proofs
