import GapUnblockJB1136.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1136.Proofs
open GapUnblockJB1136 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A _ _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A _ _ _ z
  exact map_add (ContinuousAddMonoidHom.compLeft A z.f) z.f z.g⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro A _ _ _ z
  exact map_add (ContinuousAddMonoidHom.compRight A z.g) z.f z.g⟩

end GapUnblockJB1136.Proofs
