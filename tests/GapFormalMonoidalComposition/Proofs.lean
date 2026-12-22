import GapFormalMonoidalComposition.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapFormalMonoidalComposition.Proofs
open GapFormalMonoidalComposition Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro S
  exact CategoryTheory.FreeMonoidalCategory.HomEquiv.assoc S.f S.g S.h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro S
  exact CategoryTheory.FreeMonoidalCategory.HomEquiv.id_comp (S.f.comp (S.g.comp S.h))⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro S
  exact CategoryTheory.FreeMonoidalCategory.HomEquiv.comp_id (S.f.comp (S.g.comp S.h))⟩

end GapFormalMonoidalComposition.Proofs
