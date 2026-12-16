import GapQuiverJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapQuiverJC1.Proofs
open GapQuiverJC1 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro V _ W _ _ F hF; constructor; intro a b; constructor; intro f g; exact Prefunctor.IsCovering.map_injective _ hF ((ThinQuiver.out _ _).elim _ _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro V _ _ W _ _ _ F; constructor; intro a b f; exact (ThinQuiver.out _ _).elim _ _⟩

end GapQuiverJC1.Proofs
