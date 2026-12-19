import GapUnblockJB412.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB412.Proofs
open GapUnblockJB412 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ p
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ p
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ p
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE (𝕜 := ℝ) (ι := Fin 0) (E := E) (F := E)).apply_symm_apply p⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ p
  exact ⟨fun h => ContinuousAlternatingMap.ext h, fun h v => by rw [h]; rfl⟩⟩

end GapUnblockJB412.Proofs
