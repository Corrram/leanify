import GapSuccessorStageMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapSuccessorStageMaps.Proofs
open GapSuccessorStageMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C c A
  let _ := A.s
  exact CategoryTheory.SmallObject.SuccStruct.extendToSucc_map_le_succ A.h A.F A.t⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C c A
  let _ := A.s
  exact (inferInstance : CategoryTheory.IsIso (CategoryTheory.SmallObject.SuccStruct.extendToSuccObjSuccIso A.h A.F A.t).hom)⟩

end GapSuccessorStageMaps.Proofs
