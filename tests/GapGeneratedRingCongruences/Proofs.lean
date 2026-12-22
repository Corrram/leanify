import GapGeneratedRingCongruences.Article

namespace GapGeneratedRingCongruences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,S,f,c,h,k⟩
  exact RingCon.mapGen_eq_map_of_surjective f h.down k.down⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,c⟩
  exact (RingCon.gi R).l_u_eq c⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,c,r,x⟩
  rfl⟩

end GapGeneratedRingCongruences.Proofs
