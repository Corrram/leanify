import GapValuationValueTransport.Article

namespace GapValuationValueTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,G,g,H,h,e,v,x⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,G,g,H,h,v,w,b,x⟩
  exact b.down.orderMonoidIso_spec₀ x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,G,g,H,h,v,w,b,x⟩
  exact b.down.orderMonoidIso_spec₀ x⟩

end GapValuationValueTransport.Proofs
