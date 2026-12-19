import GapUnblockJB900.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB900.Proofs
open GapUnblockJB900 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg z.w (z.c.type₁_pairing z.s)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.c.injective_type₁⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact z.c.injective_type₂⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact z.c.type₁_ne_type₂ z.s z.t⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z x
  obtain ⟨i, hi | hi⟩ := z.c.surjective x
  · exact Or.inl ⟨i, hi.symm⟩
  · exact Or.inr ⟨i, hi.symm⟩⟩

end GapUnblockJB900.Proofs
