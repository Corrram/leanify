import GapModuleSectionMaps.Article

namespace GapModuleSectionMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, U, M, N, P, f, g, x⟩
  rfl⟩

end GapModuleSectionMaps.Proofs
