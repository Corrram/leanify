import GapUnblockJB1137.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1137.Proofs
open GapUnblockJB1137 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A _ _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A _ _ _ z
  exact map_mul (ContinuousMonoidHom.compLeft (Multiplicative A) z.u) z.u z.v⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro A _ _ _ z
  exact map_mul (ContinuousMonoidHom.compRight (Multiplicative A) z.v) z.u z.v⟩

end GapUnblockJB1137.Proofs
