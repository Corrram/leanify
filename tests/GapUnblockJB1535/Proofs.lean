import GapUnblockJB1535.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1535.Proofs
open GapUnblockJB1535 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  exact z.h.2.choose_spec.1⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  exact z.h.toTrivialization'.coe_fst' z.h.2.choose_spec.1⟩

end GapUnblockJB1535.Proofs
