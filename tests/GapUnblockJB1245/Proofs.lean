import GapUnblockJB1245.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1245.Proofs
open GapUnblockJB1245 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  let _ := z.fj
  exact PiTensorProduct.dualDistrib_dualDistribInvOfBasis_left_inverse z.b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  let _ := z.fj
  exact PiTensorProduct.dualDistrib_dualDistribInvOfBasis_right_inverse z.b⟩

end GapUnblockJB1245.Proofs
