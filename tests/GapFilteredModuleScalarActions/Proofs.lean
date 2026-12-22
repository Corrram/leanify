import GapFilteredModuleScalarActions.Article

namespace GapFilteredModuleScalarActions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨u⟩,R,M,a,⟨h⟩,x⟩
  let inst := filteredColimitsModule R M h
  exact one_smul (RingCat.FilteredColimits.colimit R) x⟩

end GapFilteredModuleScalarActions.Proofs
