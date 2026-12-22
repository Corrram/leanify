import GapUnblockJB364.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB364.Proofs
open GapUnblockJB364 Leanify.Types

attribute [local instance] JBInnerFactorOf.normed JBInnerFactorOf.inner

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact (JBInnerCommOf p).2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact (JBInnerAssocOf p).2.2.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact (JBInnerLidOf p).2.2.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  exact (JBInnerRidOf p).2.2.bijective⟩

end GapUnblockJB364.Proofs
