import GapBinaryChineseRemainderIsomorphisms.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapBinaryChineseRemainderIsomorphisms.Proofs
open GapBinaryChineseRemainderIsomorphisms Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact fun x => ⟨Ideal.quotientInfEquivQuotientProd_fst S.I S.J S.h x, Ideal.quotientInfEquivQuotientProd_snd S.I S.J S.h x⟩⟩

end GapBinaryChineseRemainderIsomorphisms.Proofs
