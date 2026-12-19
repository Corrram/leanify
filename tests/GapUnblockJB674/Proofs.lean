import GapUnblockJB674.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB674.Proofs
open GapUnblockJB674 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ z
  exact (congrFun z.f.self_eq_nnrealPart_sub_nnrealPart_neg z.x).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ z
  exact (congrFun z.f.abs_self_eq_nnrealPart_add_nnrealPart_neg z.x).symm⟩

end GapUnblockJB674.Proofs
