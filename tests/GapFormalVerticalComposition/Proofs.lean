import GapFormalVerticalComposition.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFormalVerticalComposition.Proofs
open GapFormalVerticalComposition Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c S
  exact CategoryTheory.FreeBicategory.Rel.assoc S.f S.g S.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c S
  exact CategoryTheory.FreeBicategory.Rel.id_comp (S.f.vcomp (S.g.vcomp S.h))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C c S
  exact CategoryTheory.FreeBicategory.Rel.comp_id (S.f.vcomp (S.g.vcomp S.h))⟩

end GapFormalVerticalComposition.Proofs
