import GapUnblockJB365.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB365.Proofs
open GapUnblockJB365 Leanify.Types

attribute [local instance] JBInnerFactorOf.normed JBInnerFactorOf.inner

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro p
  exact (JBInnerCongrOf p).2.2.bijective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro p
  exact (JBInnerLeftEquivOf p).2.2.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro p
  exact (JBInnerRightEquivOf p).2.2.bijective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro p
  exact (JBInnerMapOf p).2.2.injective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro p
  exact (JBInnerLeftEmbeddingOf p).2.2.injective⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro p
  exact (JBInnerRightEmbeddingOf p).2.2.injective⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro p
  exact (JBInnerInclusionOf p).2.2.injective⟩

end GapUnblockJB365.Proofs
