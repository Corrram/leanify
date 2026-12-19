import GapUnblockJB737.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB737.Proofs
open GapUnblockJB737 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.l
  exact PrimitiveSpectrum.gc z.S (OrderDual.toDual z.a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.l
  exact (PrimitiveSpectrum.gc z.S (OrderDual.toDual (PrimitiveSpectrum.kernel z.S))).mp le_rfl⟩

end GapUnblockJB737.Proofs
