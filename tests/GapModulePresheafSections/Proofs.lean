import GapModulePresheafSections.Article

namespace GapModulePresheafSections.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,R,M,s,⟨h⟩,i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,R,M,X,x⟩
  exact (PresheafOfModules.freeYonedaEquiv (M := M) (X := X)).apply_symm_apply x⟩

end GapModulePresheafSections.Proofs
