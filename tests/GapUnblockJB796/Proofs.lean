import GapUnblockJB796.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB796.Proofs
open GapUnblockJB796 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ _ z
  exact PiTensorProduct.lift.tprod _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ _ z
  exact PiTensorProduct.tprodCoeff_eq_smul_tprod _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ _ z
  exact PiTensorProduct.nonempty_lifts _⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ _ z
  exact PiTensorProduct.liftAux_tprodCoeff _ _ _⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; intro E _ _ z
  exact PiTensorProduct.reindex_tprod _ _⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; intro E _ _ z
  exact PiTensorProduct.congr_tprod _ _⟩

end GapUnblockJB796.Proofs
