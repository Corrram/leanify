import GapUnblockJB1269.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1269.Proofs
open GapUnblockJB1269 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.t
  let _ := z.c
  exact z.h.section_spec z.M E (Opposite.op z.U) z.f z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.t
  let _ := z.c
  exact continuous_iff_continuousAt.mpr fun x => (continuousWithinAt_univ _ _).mp (z.h.section_spec z.M E (Opposite.op z.U) z.f x).1⟩

end GapUnblockJB1269.Proofs
