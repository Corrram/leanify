import GapUnblockJB330.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB330.Proofs
open GapUnblockJB330 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro G _ p
  exact FreeGroup.lift_apply_of (f := p.gen) (x := p.i)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro G _ p i j h
  apply FreeGroup.of_injective
  rw [← p.law FreeGroup.of i, ← p.law FreeGroup.of j, h]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro G _ p
  exact FreeAddGroup.lift_apply_of (f := p.gen) (x := p.i)⟩

end GapUnblockJB330.Proofs
