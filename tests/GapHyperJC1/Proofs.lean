import GapHyperJC1.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

set_option linter.unusedSimpArgs false

namespace GapHyperJC1.Proofs
open GapHyperJC1 Leanify.Types

/- `Let $A=\{x\}$.`: the set is defined for every `x`. -/
theorem defined0 : wellDefined0 := trivial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X H x y h; exact h.symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; rintro X H x y ⟨e, he, hx, _⟩; exact H.mem_vertexSet_of_mem_edgeSet he hx⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro X H A B h hA b hb; exact (h b).2 (H.mem_vertexSet_of_mem_edgeSet hA hb)⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; rintro X H A B h; obtain ⟨x, _, hx, hy⟩ := h.exists_vertex; exact ⟨x, hx, hy⟩⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4; rintro X H x y h ⟨e, he, hx, _⟩; exact h e he hx⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5; rintro X H x ⟨h, hx⟩; refine ⟨h _ ?_, x, rfl⟩; rintro b (rfl : b = x); exact hx⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6; intro X H h; exact h.isNonempty⟩

theorem proof7 : obligation7 := ⟨True.intro, by
  unfold claim7; intro X H h; exact h.not_isTrivial⟩

theorem proof8 : obligation8 := ⟨True.intro, by
  unfold claim8; intro X H h; exact h.isLinear⟩

end GapHyperJC1.Proofs
