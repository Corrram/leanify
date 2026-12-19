import GapUnblockJB1308.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1308.Proofs
open GapUnblockJB1308 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  exact PiTensorProduct.ofFinsuppEquiv'_apply_apply z.f z.p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  exact PiTensorProduct.ofFinsuppEquiv_apply z.f z.p⟩

end GapUnblockJB1308.Proofs
