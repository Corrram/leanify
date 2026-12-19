import GapLocalizationScalarEquivalences.Article

namespace GapLocalizationScalarEquivalences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,a,Q,f,h,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,P,Q,⟨h⟩,b,⟨t⟩,f,w,x⟩
  exact ⟨rfl,rfl⟩⟩

end GapLocalizationScalarEquivalences.Proofs
