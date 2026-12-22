import GapUnblockJB884.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB884.Proofs
open GapUnblockJB884 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro C _ z
  exact SSet.Truncated.HomotopyCategory.descOfTruncation_map_homMk z.p z.e⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro C _ z
  exact SSet.Truncated.HomotopyCategory.homToNerveMk_app_edge z.F z.e⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro C _ z
  rfl⟩

end GapUnblockJB884.Proofs
