import GapUnblockJB392.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB392.Proofs
open GapUnblockJB392 Leanify.Types

open scoped Pointwise
attribute [local instance] JBQExtensionOf.ring JBQExtensionOf.alg

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ p
  exact (JBQDoubleOf p).2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ p
  exact (JBQLeftOf p).2.2.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro R _ p
  exact (JBQRightOf p).2.2.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro R _ p
  rfl⟩

end GapUnblockJB392.Proofs
