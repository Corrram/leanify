import GapUnitSequenceBounds.Article

namespace GapUnitSequenceBounds.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R,r,⟨a⟩,w,B,⟨h⟩,n⟩
  exact NumberField.Units.dirichletUnitTheorem.seq_norm_le R w h n⟩

end GapUnitSequenceBounds.Proofs
