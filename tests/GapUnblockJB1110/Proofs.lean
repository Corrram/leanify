import GapUnblockJB1110.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1110.Proofs
open GapUnblockJB1110 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro A _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro A _ z
  exact z.p.central _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro A _ z
  exact map_mul (DoubleCentralizer.coeHom (𝕜 := ℂ)) _ _⟩

end GapUnblockJB1110.Proofs
