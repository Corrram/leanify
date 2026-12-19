import GapUnblockJB1309.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1309.Proofs
open GapUnblockJB1309 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  exact PiTensorProduct.ofDFinsuppEquiv_tprod_apply (M := fun _ _ => K) z.g z.p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  exact PiTensorProduct.ofDirectSumEquiv_tprod_apply (M := fun _ _ => K) z.g z.p⟩

end GapUnblockJB1309.Proofs
