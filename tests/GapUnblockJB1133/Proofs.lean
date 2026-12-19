import GapUnblockJB1133.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1133.Proofs
open GapUnblockJB1133 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro K _ z
  exact RCLike.re_add_im (z.f z.n)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro K _ z
  exact RCLike.abs_re_le_norm (z.f z.n)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro K _ z
  exact RCLike.abs_im_le_norm (z.f z.n)⟩

end GapUnblockJB1133.Proofs
