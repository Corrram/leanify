import GapUnblockJB1534.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1534.Proofs
open GapUnblockJB1534 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  exact congrArg Subtype.val z.h.toTrivialization_apply⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  exact z.h.mem_toTrivialization_baseSet⟩

end GapUnblockJB1534.Proofs
