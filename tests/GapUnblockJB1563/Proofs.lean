import GapUnblockJB1563.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1563.Proofs
open GapUnblockJB1563 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.qs
  let _ := z.t0
  let _ := specializationOrder E
  exact (irreducibleSetEquivPoints (α := E)).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.qs
  let _ := z.t0
  let _ := specializationOrder E
  exact congrArg (fun U : TopologicalSpace.IrreducibleCloseds E => (↑U : Set E)) ((irreducibleSetEquivPoints (α := E)).symm_apply_apply z.U)⟩

end GapUnblockJB1563.Proofs
