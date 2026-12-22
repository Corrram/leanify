import GapUnblockJB1311.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1311.Proofs
open GapUnblockJB1311 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.di
  let _ := z.fi
  exact PiTensorProduct.equivPiTensorComplSingletonTensor_tprod K z.M z.i z.x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  let _ := z.ag
  let _ := z.mo
  let _ := z.di
  let _ := z.fi
  exact (PiTensorProduct.equivPiTensorComplSingletonTensor K z.M z.i).symm_apply_apply _⟩

end GapUnblockJB1311.Proofs
