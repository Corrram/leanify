import GapUnblockJB1145.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1145.Proofs
open GapUnblockJB1145 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ _ z
  exact (z.U.map z.f z.f.continuous z.op).isCompact⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ _ z
  exact (z.U.map z.f z.f.continuous z.op).isCompact.isClosed⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ _ z
  rfl⟩

end GapUnblockJB1145.Proofs
