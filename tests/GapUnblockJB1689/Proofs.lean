import GapUnblockJB1689.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1689.Proofs
open GapUnblockJB1689 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact AugmentedSimplexCategory.tensorHom_comp_tensorHom (x₁ := .of z.X) (y₁ := .of z.X) (z₁ := .of z.X) (x₂ := .of z.Y) (y₂ := .of z.Y) (z₂ := .of z.Y) z.f z.g z.f z.g⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  rfl⟩

end GapUnblockJB1689.Proofs
