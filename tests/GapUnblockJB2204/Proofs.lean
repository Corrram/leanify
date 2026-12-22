import GapUnblockJB2204.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2204.Proofs
open GapUnblockJB2204 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.q; let _ := z.d; exact Quiver.HasInvolutiveReverse.inv' z.f⟩

end GapUnblockJB2204.Proofs
