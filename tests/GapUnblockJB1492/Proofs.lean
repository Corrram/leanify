import GapUnblockJB1492.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1492.Proofs
open GapUnblockJB1492 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.gm
  exact congrArg (fun F : Filter E => {y : E | ∀ U ∈ F, y ∈ U}) (z.B.nhds_eq (x₀ := z.x)).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.gm
  exact z.B.N_one⟩

end GapUnblockJB1492.Proofs
