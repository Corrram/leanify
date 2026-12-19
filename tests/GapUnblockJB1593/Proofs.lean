import GapUnblockJB1593.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1593.Proofs
open GapUnblockJB1593 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.c
  exact (PrimitiveSpectrum.gi z.gen).gc z.S (OrderDual.toDual z.u)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.c
  exact (PrimitiveSpectrum.gi z.gen).gc.le_u_l z.S⟩

end GapUnblockJB1593.Proofs
