import GapSortJF62.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF62.Proofs
open GapSortJF62 Leanify.Types CategoryTheory AlgebraicGeometry

/- conservativepoints -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro C _ J S hS T hT h; obtain ⟨⟨_, ⟨h⟩⟩, h2⟩ := h; exact ⟨hT, ⟨⟨fun f hf => @CategoryTheory.JointlyReflectIsomorphisms.isIso _ _ _ _ _ _ h _ _ f (fun Φ => hf ⟨Φ.1, h2 ⟨J, Φ.1⟩ Φ.2⟩)⟩⟩⟩⟩

end GapSortJF62.Proofs
