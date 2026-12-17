import GapUnblockJB192.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB192.Proofs
open GapUnblockJB192 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ p
  exact p.enorm_add_le⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ p
  exact p.enorm_mul_le⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X _ p
  exact p.enorm_add_le⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro X _ p
  exact p.enorm_mul_le⟩

end GapUnblockJB192.Proofs
