import GapUnblockJB1115.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1115.Proofs
open GapUnblockJB1115 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  let _ := z.hX
  exact _root_.Convexity.StdSimplex.comp_affineMapMk z.g z.f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact _root_.Convexity.StdSimplex.affineMap_id z.J⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  rfl⟩

end GapUnblockJB1115.Proofs
