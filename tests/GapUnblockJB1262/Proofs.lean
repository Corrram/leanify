import GapUnblockJB1262.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1262.Proofs
open GapUnblockJB1262 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.Z.coordChange_self _ _ (z.Z.mem_baseSet_at z.x) z.v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact z.r.contMDiffOn_coordChange z.i z.j⟩

end GapUnblockJB1262.Proofs
