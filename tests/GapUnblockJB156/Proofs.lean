import GapUnblockJB156.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB156.Proofs
open GapUnblockJB156 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ _ _ f
  exact f.continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ _ _ H
  exact H.isClosed'⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ _ _ H
  exact H.isClosed'⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro f
  exact f.2.2.hom'.continuous⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro f
  exact f.2.2.hom'.continuous⟩

end GapUnblockJB156.Proofs
