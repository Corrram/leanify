import GapUnblockJB146.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB146.Proofs
open GapUnblockJB146 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X
  exact ⟨X.2.2.hom⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro M
  exact fun _ _ i => map_zero (M.2.map i).hom⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ x
  exact neg_neg _⟩

end GapUnblockJB146.Proofs
