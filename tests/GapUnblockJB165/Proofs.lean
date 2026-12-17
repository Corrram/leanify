import GapUnblockJB165.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB165.Proofs
open GapUnblockJB165 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V p
  exact p.1.ne_of_adj p.2.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V c
  exact c.2.get_comm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro V f
  exact fun _ _ h => f.2.2.2.2.map_rel' h⟩

end GapUnblockJB165.Proofs
