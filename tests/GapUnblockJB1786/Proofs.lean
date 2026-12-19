import GapUnblockJB1786.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1786.Proofs
open GapUnblockJB1786 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  exact congrArg z.w ((NumberField.RingOfIntegers.withValEquiv z.v (NumberField.RingOfIntegers z.K)).symm_apply_apply _)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.k
  let _ := z.nf
  let _ := z.g
  exact map_one _⟩

end GapUnblockJB1786.Proofs
