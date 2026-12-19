import GapRootScalingAutomorphisms.Article

namespace GapRootScalingAutomorphisms.Proofs
open Leanify.Types
open Polynomial

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨K,k,n,a,u,v⟩
  exact map_mul _ u v⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨K,k,n,a,u,v⟩
  exact map_mul _ u v⟩

end GapRootScalingAutomorphisms.Proofs
