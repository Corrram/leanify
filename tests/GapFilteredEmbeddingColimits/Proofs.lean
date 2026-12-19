import GapFilteredEmbeddingColimits.Article

namespace GapFilteredEmbeddingColimits.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨J,j,F⟩
  intro d c h s i
  exact ⟨(PartOrdEmb.Limits.isColimitCocone h).fac s i, rfl⟩⟩

end GapFilteredEmbeddingColimits.Proofs
