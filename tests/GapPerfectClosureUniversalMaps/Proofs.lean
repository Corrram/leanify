import GapPerfectClosureUniversalMaps.Article

namespace GapPerfectClosureUniversalMaps.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,p,⟨u⟩,⟨c⟩,x,y⟩
  exact map_add _ _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,p,⟨u⟩,⟨c⟩,f,⟨h⟩,x⟩
  exact PerfectClosure.liftOn_mk f h x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨K,k,p,⟨u⟩,⟨c⟩,L,l,⟨w⟩,⟨a⟩,x⟩
  exact (PerfectClosure.lift K p L).symm_apply_apply x⟩

end GapPerfectClosureUniversalMaps.Proofs
