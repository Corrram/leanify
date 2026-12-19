import GapUnblockJB1122.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1122.Proofs
open GapUnblockJB1122 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact Complex.lim_re z⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact Complex.lim_im z⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact Complex.equiv_limAux z⟩

end GapUnblockJB1122.Proofs
