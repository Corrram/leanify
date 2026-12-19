import GapUnblockJB1592.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1592.Proofs
open GapUnblockJB1592 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.c
  exact PrimitiveSpectrum.kernel_hull z.gen z.u⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.c
  exact (PrimitiveSpectrum.gi z.gen).l_u_eq (OrderDual.toDual z.u)⟩

end GapUnblockJB1592.Proofs
