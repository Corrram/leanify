import GapCategoryCodeMaps.Article

/-! # Proofs of the claims of `article.tex`

Every claim is about a type that a sentence binds with Mathlib's classes, so its statement is
Mathlib's and its proof is an instance or a lemma of Mathlib.

* `proofK : obligationK`: claim `K` is meaningful and holds. -/

namespace GapCategoryCodeMaps.Proofs
open GapCategoryCodeMaps Leanify.Types CategoryTheory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C A
  exact fun X => ⟨A.id X⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C A
  exact A.2.objEquiv.bijective⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C A
  exact fun X => ⟨(A.2.homEquiv (X := X) (Y := X)).symm (𝟙 _)⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C A
  exact fun {_ _} f => A.id_comp f⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C A
  exact fun X Y => (A.2.homEquiv (X := X) (Y := Y)).bijective⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro K A _
  exact A.2.2⟩

end GapCategoryCodeMaps.Proofs
