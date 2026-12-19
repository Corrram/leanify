import GapUnblockJB926.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB926.Proofs
open GapUnblockJB926 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.h.isStrictSegal⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact fun _ ↦ rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z
  exact fun _ ↦ rfl⟩

end GapUnblockJB926.Proofs
