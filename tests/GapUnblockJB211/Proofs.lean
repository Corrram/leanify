import GapUnblockJB211.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB211.Proofs
open GapUnblockJB211 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X f
  let := f.pos
  exact RKHS.OfKernel.kernel_ofKernel (K := f.K)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X f
  let := f.pos
  exact RKHS.OfKernel.kernel_ofKernel (K := f.K)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X f
  let := f.kp
  let := f.lp
  exact RKHS.Add'.exists_eq_add_and_norm_sq_eq_add _ _ f.f⟩

end GapUnblockJB211.Proofs
