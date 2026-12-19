import GapFreeTensorNormalForms.Article

namespace GapFreeTensorNormalForms.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.FreeMonoidalCategory

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,X⟩
  exact ((fullNormalizeIso I).app X).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,X,Y,f⟩
  exact Groupoid.comp_inv (homMk f)⟩

end GapFreeTensorNormalForms.Proofs
