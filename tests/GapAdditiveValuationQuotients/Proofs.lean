import GapAdditiveValuationQuotients.Article

namespace GapAdditiveValuationQuotients.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,G,g,v,x⟩
  let := g
  exact v.mem_supp_iff x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,G,g,v,I,h⟩
  let := g
  exact v.onQuot_comap_eq h.down⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,G,g,v,I,h,x⟩
  rfl⟩

end GapAdditiveValuationQuotients.Proofs
