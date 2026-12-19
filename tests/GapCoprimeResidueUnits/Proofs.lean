import GapCoprimeResidueUnits.Article

namespace GapCoprimeResidueUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨n,x,h⟩
  exact ZMod.coe_unitOfCoprime x h⟩

end GapCoprimeResidueUnits.Proofs
