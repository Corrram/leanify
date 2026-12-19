import GapCoinductionAdjunctions.Article

namespace GapCoinductionAdjunctions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,H,h,φ,A,B,x⟩
  exact (Rep.resCoindHomEquiv φ B A).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,H,h,φ,A,B,f,x,y⟩
  exact map_add ((Rep.resCoindToHom φ B A f).hom) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,H,h,φ,A,z,x,y⟩
  exact map_add (Representation.coind' φ A z) x y⟩

end GapCoinductionAdjunctions.Proofs
