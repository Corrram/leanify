import GapUnblockJB1321.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1321.Proofs
open GapUnblockJB1321 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro R _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact RingCon.ofMatrix_rel' z.i z.j⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro R _ z
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  exact RingCon.matrix_ofMatrix z.c⟩

end GapUnblockJB1321.Proofs
