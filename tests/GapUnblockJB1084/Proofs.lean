import GapUnblockJB1084.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1084.Proofs
open GapUnblockJB1084 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.compat z.i z.j⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact TopCat.Presheaf.IsSheaf.isSheafUniqueGluing_types (F := z.F.obj) (U := z.U) z.F.property z.s z.compat⟩

end GapUnblockJB1084.Proofs
