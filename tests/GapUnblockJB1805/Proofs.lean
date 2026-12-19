import GapUnblockJB1805.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1805.Proofs
open GapUnblockJB1805 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  let _ := z.c
  exact (congrArg (fun a => PrimitiveSpectrum.hull z.T (OrderDual.ofDual a)) ((PrimitiveSpectrum.gi z.gen).choice_eq z.S z.fixed)).trans (Set.Subset.antisymm z.fixed ((PrimitiveSpectrum.gi z.gen).gc.le_u_l z.S))⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  let _ := z.c
  exact PrimitiveSpectrum.kernel_hull z.gen _⟩

end GapUnblockJB1805.Proofs
