import GapUnblockJB1085.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1085.Proofs
open GapUnblockJB1085 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro z
  exact (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types (X := z.X) _).mp z.F.property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro z
  exact TopCat.Presheaf.toType_isSheaf _ _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro z
  exact (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing_types (X := z.X) _).mp (TopCat.sheafToTypes z.X z.A).property⟩

end GapUnblockJB1085.Proofs
