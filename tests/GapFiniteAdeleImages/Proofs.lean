import GapFiniteAdeleImages.Article

namespace GapFiniteAdeleImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x,y⟩
  exact map_mul (IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion K v) x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,U,n,x,v⟩
  rfl⟩

end GapFiniteAdeleImages.Proofs
