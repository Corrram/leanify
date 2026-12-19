import GapCoconeStageMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCoconeStageMaps.Proofs
open GapCoconeStageMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  exact CategoryTheory.SmallObject.SuccStruct.ofCocone_map_to_top A.c A.i.1 A.i.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.SmallObject.SuccStruct.ofCoconeObjIsoPt A.c).hom)⟩

end GapCoconeStageMaps.Proofs
