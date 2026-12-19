import GapUnblockJB1339.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1339.Proofs
open GapUnblockJB1339 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact (LinearEquiv.piOptionEquivProd ℝ (ι := Module.Free.ChooseBasisIndex ℝ E) (M := fun _ => E)).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact (Module.Free.constr ℝ E E (S := ℝ)).symm_apply_apply _⟩

end GapUnblockJB1339.Proofs
