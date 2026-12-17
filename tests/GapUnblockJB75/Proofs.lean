import GapUnblockJB75.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB75.Proofs
open GapUnblockJB75 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; rintro X C ⟨F,u⟩ hf ⟨G,v⟩ hg h
  change F = C at hf
  change G = C at hg
  subst F
  subst G
  exact congrArg (Sigma.mk C) ((UniformOnFun.toFun C).injective h)⟩

end GapUnblockJB75.Proofs
