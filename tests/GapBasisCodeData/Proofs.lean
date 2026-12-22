import GapBasisCodeData.Article

namespace GapBasisCodeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ B
  exact B.1.isOpen B.2⟩

end GapBasisCodeData.Proofs
