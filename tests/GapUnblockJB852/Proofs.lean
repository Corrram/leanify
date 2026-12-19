import GapUnblockJB852.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB852.Proofs
open GapUnblockJB852 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact DFunLike.congr_fun (PiTensorProduct.tprodL_coe (𝕜 := ℝ) (E := (fun _ : Fin z.n => E))) z.x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact PiTensorProduct.projectiveSeminorm_tprod_le (𝕜 := ℝ) z.x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  simp [PiTensorProduct.projectiveSeminormAux]⟩

end GapUnblockJB852.Proofs
