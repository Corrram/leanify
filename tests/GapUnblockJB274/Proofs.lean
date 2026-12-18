import GapUnblockJB274.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB274.Proofs
open GapUnblockJB274 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro @⟨K,H,k,h,i,c,space,u⟩ hu
  exact cauchySeq_tendsto_of_complete hu⟩

end GapUnblockJB274.Proofs
