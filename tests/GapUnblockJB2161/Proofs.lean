import GapUnblockJB2161.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB2161.Proofs
open GapUnblockJB2161 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  exact ⟨(TopPair.Homotopy.mk (f := z.f) (g := z.g) (z.h z.x).fst (z.h z.x).snd (z.h z.x).w).symm,(z.h z.x).symm_symm⟩⟩

end GapUnblockJB2161.Proofs
