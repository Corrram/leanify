import GapLocalSheafGeneratorRestrictions.Article

namespace GapLocalSheafGeneratorRestrictions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D
  rfl⟩

end GapLocalSheafGeneratorRestrictions.Proofs
