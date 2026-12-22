import GapUnblockJB228.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB228.Proofs
open GapUnblockJB228 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ x
  exact Nat.cast_pos.mpr x.1.prime.out.pos⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ x
  exact Nat.cast_pos.mpr x.prime.out.pos⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro K _ x
  exact fun y => mul_comm x y⟩

end GapUnblockJB228.Proofs
