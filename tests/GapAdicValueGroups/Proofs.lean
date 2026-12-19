import GapAdicValueGroups.Article

namespace GapAdicValueGroups.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact (IsDedekindDomain.HeightOneSpectrum.adicCompletion.valueGroupEquiv K v).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact (IsDedekindDomain.HeightOneSpectrum.adicCompletion.valueGroupOrderIso K v).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,c,h,x⟩
  dsimp only [IsDedekindDomain.HeightOneSpectrum.adicAbvDef, IsDedekindDomain.HeightOneSpectrum.intAdicAbvDef]
  rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]⟩

end GapAdicValueGroups.Proofs
