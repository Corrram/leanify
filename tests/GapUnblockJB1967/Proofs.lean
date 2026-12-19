import GapUnblockJB1967.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1967.Proofs
open GapUnblockJB1967 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact z.b.cont.comp (continuous_pi fun _ => z.f.continuous)⟩

end GapUnblockJB1967.Proofs
