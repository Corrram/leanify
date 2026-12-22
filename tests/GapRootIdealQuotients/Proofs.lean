import GapRootIdealQuotients.Article

namespace GapRootIdealQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,f,I,x⟩
  exact (AdjoinRoot.quotMapOfEquivQuotMapCMapMk I f).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,f,I,x⟩
  exact (AdjoinRoot.quotMapCMapSpanMkEquivQuotMapCQuotMapMk I f).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,f,I,x⟩
  exact (AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R,r,f,I,x⟩
  exact (AdjoinRoot.quotEquivQuotMap f I).symm_apply_apply x⟩

end GapRootIdealQuotients.Proofs
