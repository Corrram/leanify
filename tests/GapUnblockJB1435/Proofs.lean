import GapUnblockJB1435.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1435.Proofs
open GapUnblockJB1435 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact z.g.id_comp⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact z.f.copy_eq z.u z.h⟩

end GapUnblockJB1435.Proofs
