import GapPerfectionRingMaps.Article

namespace GapPerfectionRingMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,S,s,p,⟨h⟩,⟨i⟩,⟨j⟩,⟨d⟩,x⟩
  exact (Perfection.lift p R S).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,S,s,p,⟨h⟩,⟨i⟩,⟨j⟩,f,x,n⟩
  exact Perfection.coeff_map p f x n⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,S,s,p,⟨h⟩,⟨i⟩,⟨j⟩,⟨d⟩,f,⟨m⟩,x⟩
  exact (PerfectionMap.equiv m).symm_apply_apply x⟩

end GapPerfectionRingMaps.Proofs
