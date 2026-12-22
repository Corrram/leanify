import GapUnblockJB1807.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1807.Proofs
open GapUnblockJB1807 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d_map _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  simpa only [map_one] using (ModuleCat.Derivation.mk (f := z.f) (M := z.M) z.d z.add z.mul z.zero).d_map 1⟩

end GapUnblockJB1807.Proofs
