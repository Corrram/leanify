import GapUnblockJB1083.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1083.Proofs
open GapUnblockJB1083 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact z.F.stalkToFiber_injective _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact z.F.stalkToFiber_surjective _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro z _ _
  rfl⟩

end GapUnblockJB1083.Proofs
