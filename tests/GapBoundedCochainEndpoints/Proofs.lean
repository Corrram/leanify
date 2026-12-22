import GapBoundedCochainEndpoints.Article

namespace GapBoundedCochainEndpoints.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,⟨h⟩,K⟩
  exact (CochainComplex.Plus.precylinder K).i₀_π⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,⟨h⟩,K⟩
  exact (CochainComplex.Plus.prepathObject K).ι_p₀⟩

end GapBoundedCochainEndpoints.Proofs
