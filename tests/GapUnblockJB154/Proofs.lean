import GapUnblockJB154.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB154.Proofs
open GapUnblockJB154 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro s
  let : Fact s.1.val.Prime := ⟨s.1.property⟩
  exact Rat.cast_nonneg.mpr (PadicSeq.norm_nonneg s.2)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let : Fact z.1.val.Prime := ⟨z.1.property⟩
  exact norm_nonneg z.2⟩

end GapUnblockJB154.Proofs
