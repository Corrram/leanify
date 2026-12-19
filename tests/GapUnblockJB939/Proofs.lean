import GapUnblockJB939.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB939.Proofs
open GapUnblockJB939 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X z t _
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X z
  exact ⟨_,z.hV,rfl⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro X z
  rfl⟩

end GapUnblockJB939.Proofs
