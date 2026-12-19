import GapUnblockJB648.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB648.Proofs
open GapUnblockJB648 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro X
  exact ⟨X.isColimitCoconeN⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  let _ := z.property
  exact ⟨z.val.isColimitCoconeN'⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  let _ := z.property
  apply z.val.isColimitCoconeN'.hom_ext
  intro j
  simp⟩

end GapUnblockJB648.Proofs
