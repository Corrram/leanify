import GapModelReductData.Article

namespace GapModelReductData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro T ⟨S,m⟩ h
  change S = T at h
  subst T
  rfl⟩

end GapModelReductData.Proofs
