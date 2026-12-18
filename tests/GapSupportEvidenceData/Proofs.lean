import GapSupportEvidenceData.Article

namespace GapSupportEvidenceData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X p
  rfl⟩

end GapSupportEvidenceData.Proofs
