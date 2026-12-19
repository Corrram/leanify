import GapGraphWalkLengths.Article

namespace GapGraphWalkLengths.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,i,j,k,p,q⟩
  exact p.length_reverseAux q⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,G,i,j,k,h,p⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,G,i⟩
  rfl⟩

end GapGraphWalkLengths.Proofs
