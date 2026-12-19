import GapUnblockJB1053.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapUnblockJB1053.Proofs
open GapUnblockJB1053 Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0; intro E _ z
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1; intro E _ z
  exact TopCat.GlueData.rel_equiv _⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2; intro E _ z
  exact TopCat.GlueData.ι_eq_iff_rel (TopCat.GlueData.mk' z.D) z.i z.j z.p z.q⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3; intro E _ z
  exact TopCat.GlueData.ι_injective (TopCat.GlueData.mk' z.D) z.i⟩

end GapUnblockJB1053.Proofs
