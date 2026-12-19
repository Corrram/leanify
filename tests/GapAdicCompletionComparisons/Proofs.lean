import GapAdicCompletionComparisons.Article

namespace GapAdicCompletionComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact ⟨rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact IsDedekindDomain.HeightOneSpectrum.coe_algebraMap_mem R K v x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨d⟩,v,x⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,x⟩
  exact IsDedekindDomain.HeightOneSpectrum.Support.finite R x⟩

end GapAdicCompletionComparisons.Proofs
