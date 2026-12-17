import GapSortJF59.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSortJF59.Proofs
open GapSortJF59 Leanify.Types CategoryTheory AlgebraicGeometry

/- constantvalue -/
theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intros; rename_i h; obtain ⟨h1, h2, ⟨i⟩⟩ := h; exact ⟨h1, h2, ⟨_, ⟨i.symm⟩⟩⟩⟩
/- globalsections -/
theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E C _ J F T hT hw h; obtain ⟨h, rfl⟩ := h; obtain ⟨hT⟩ := hT; have : CategoryTheory.Limits.HasTerminal C := hT.hasTerminal; exact ⟨hw, inferInstance, h, ⟨(CategoryTheory.Sheaf.ΓNatIsoSheafSections J LZAddCommGrpCatOf hT).symm.app ⟨JFPre C F, h⟩⟩⟩⟩

end GapSortJF59.Proofs
