import GapValuativeExtensionValues.Article

namespace GapValuativeExtensionValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,a,B,b,r,s,l,⟨e⟩,x⟩
  exact ValuativeExtension.mapValueGroupWithZero_valuation x⟩

end GapValuativeExtensionValues.Proofs
