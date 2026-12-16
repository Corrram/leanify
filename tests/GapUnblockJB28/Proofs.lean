import GapUnblockJB28.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB28.Proofs
open GapUnblockJB28 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X _ Y _ Z _ f g h A hA; rw [Set.image_comp]; exact h.2 _ (h.1 _ hA)⟩
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro X _ Y _ Z _ f hf g hg
  refine ⟨hg.1.comp hf.1, fun a b h => ?_⟩
  obtain ⟨c, hc, rfl⟩ := hg.2 h
  obtain ⟨d, hd, rfl⟩ := hf.2 hc
  exact ⟨d, hd, rfl⟩⟩

end GapUnblockJB28.Proofs
