import GapCotridentMapComparisons.Article

namespace GapCotridentMapComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  exact (Cotrident.ext (s := s) (t := t) e h).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,s,t,e,⟨h⟩⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,X,Y,J,⟨n⟩,f,t,Z,h,x⟩
  exact (Cotrident.IsColimit.homIso h Z).symm_apply_apply x⟩

end GapCotridentMapComparisons.Proofs
