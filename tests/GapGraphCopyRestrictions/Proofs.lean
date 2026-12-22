import GapGraphCopyRestrictions.Article

namespace GapGraphCopyRestrictions.Proofs
open Leanify.Types SimpleGraph

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,G,s,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V,W,G,f,x⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V,W,G,H,f,K,x⟩
  exact (f.isoSubgraphMap K).symm_apply_apply x⟩

end GapGraphCopyRestrictions.Proofs
