import GapUnblockJB923.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB923.Proofs
open GapUnblockJB923 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact (homotopyGroupEquivFundamentalGroup (x := z.x) (0 : Fin 1)).symm_apply_apply _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ z
  exact map_mul _ _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ z
  exact (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) z.x).symm_apply_apply _⟩

end GapUnblockJB923.Proofs
