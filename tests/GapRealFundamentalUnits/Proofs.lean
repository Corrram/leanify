import GapRealFundamentalUnits.Article

namespace GapRealFundamentalUnits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,⟨h⟩⟩
  exact NumberField.IsCMField.closure_realFundSystem_sup_torsion R⟩

end GapRealFundamentalUnits.Proofs
