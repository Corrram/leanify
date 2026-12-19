import GapResidueFactorPairs.Article

namespace GapResidueFactorPairs.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,p,⟨h⟩,z,⟨hp⟩,Q,⟨hq⟩,x⟩
  exact (RingOfIntegers.ZModXQuotSpanEquivQuotSpanPair hp hq).symm_apply_apply x⟩

end GapResidueFactorPairs.Proofs
