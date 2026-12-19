import GapUnblockJB757.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB757.Proofs
open GapUnblockJB757 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.c
  exact StarAlgebra.elemental.self_mem ℂ z.a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.c
  let _ := z.n
  exact congrArg Subtype.val (continuousFunctionalCalculus_map_id z.a)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.c
  let _ := z.o
  let _ := z.r
  exact CStarAlgebra.increasingApproximateUnit z.A⟩

end GapUnblockJB757.Proofs
