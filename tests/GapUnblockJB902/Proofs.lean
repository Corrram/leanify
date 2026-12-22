import GapUnblockJB902.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB902.Proofs
open GapUnblockJB902 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact congrArg (fun i ↦ z.w i.val) z.s.isIndex.min_δ⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.s.isIndex.min_eq⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact z.s.isType₂_δ⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro z
  exact z.s.isType₂_δ.type₁_eq_of_δ_eq z.s rfl rfl⟩

end GapUnblockJB902.Proofs
