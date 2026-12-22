import GapResidueFieldUniversalMaps.Article

namespace GapResidueFieldUniversalMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,P,Q,f,h,x⟩
  exact Ideal.ResidueField.map_algebraMap _ _ f h.down x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,P,f,h,g,x⟩
  exact Ideal.ResidueField.lift_algebraMap _ f h.down g.down x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,P,x⟩
  exact Ideal.algEquivResidueFieldOfField_apply _ x⟩

end GapResidueFieldUniversalMaps.Proofs
