import GapConnectedSingletonColimits.Article

namespace GapConnectedSingletonColimits.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,⟨h⟩⟩
  exact (Types.colimitConstPUnitIsoPUnit.{0,0,0} C).hom_inv_id⟩

end GapConnectedSingletonColimits.Proofs
