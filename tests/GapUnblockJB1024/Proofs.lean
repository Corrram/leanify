import GapUnblockJB1024.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1024.Proofs
open GapUnblockJB1024 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact ofDigits_cantorToTernary z.x.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact cantorSequence_mem_cantorSet z.x.property z.n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact cantorToTernary_ne_one⟩

end GapUnblockJB1024.Proofs
