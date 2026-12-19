import GapFlatRankTransport.Article

namespace GapFlatRankTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,f⟩
  exact CommRingCat.flat_ofHom_iff f⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,a,⟨h⟩,⟨k⟩,x⟩
  exact congrFun (RingHom.finrank_algebraMap (R := R) (S := S)) x⟩

end GapFlatRankTransport.Proofs
