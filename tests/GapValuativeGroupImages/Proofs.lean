import GapValuativeGroupImages.Article

namespace GapValuativeGroupImages.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,v,Γ,l,w,h,a⟩
  let _ := h.down
  exact ValuativeRel.ValueGroupWithZero.embed_valuation_eq_restrict₀ w a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R,r,v,Γ,l,w,h,a⟩
  let _ := h.down
  exact ValuativeRel.ValueGroupWithZero.orderMonoidIso_valuation_eq_restrict₀ w a⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R,r,v,h⟩
  let _ := h.down
  exact ValuativeRel.uniformizer_lt_one⟩

end GapValuativeGroupImages.Proofs
