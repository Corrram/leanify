import GapUnblockJB175.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB175.Proofs
open GapUnblockJB175 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro f
  exact f.2.2.2.hom'.contMDiff.continuous⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro f
  exact map_one f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro f
  exact map_zero f⟩

end GapUnblockJB175.Proofs
