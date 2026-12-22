import GapUnblockJB1003.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1003.Proofs
open GapUnblockJB1003 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact exteriorPower.presentation.relationsSolutionEquiv.apply_symm_apply _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (exteriorPower.presentation.isPresentationCore z.R z.n z.V).postcomp_desc _⟩

end GapUnblockJB1003.Proofs
