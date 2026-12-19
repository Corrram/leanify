import GapUnblockJB1082.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1082.Proofs
open GapUnblockJB1082 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact ⟨z.s, fun _ => rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (z.F.toSheafify.app (Opposite.op z.U) z.s).property⟩

end GapUnblockJB1082.Proofs
