import GapUnblockJB1562.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1562.Proofs
open GapUnblockJB1562 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.qs
  let _ := z.t0
  let _ := specializationOrder E
  exact (irreducibleSetEquivPoints (α := E)).apply_symm_apply _⟩

end GapUnblockJB1562.Proofs
