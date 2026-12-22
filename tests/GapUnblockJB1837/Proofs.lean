import GapUnblockJB1837.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1837.Proofs
open GapUnblockJB1837 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  classical
  exact Pi.single_eq_same (M := fun _ => E) z.i z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  classical
  intro x
  exact Pi.single_eq_same (M := fun _ => E) z.i x⟩

end GapUnblockJB1837.Proofs
