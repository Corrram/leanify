import GapTridentMapComparisons.Article

namespace GapTridentMapComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  exact (Trident.ext (s := s) (t := t) e h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,t,Z,h,x⟩
  exact (Trident.IsLimit.homIso h Z).symm_apply_apply x⟩

end GapTridentMapComparisons.Proofs
