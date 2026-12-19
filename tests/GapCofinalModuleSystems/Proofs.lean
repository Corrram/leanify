import GapCofinalModuleSystems.Article

namespace GapCofinalModuleSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, N, I, a, ⟨ha⟩, f, ⟨h⟩, n⟩
  exact IsAdicComplete.StrictMono.extend_eq ha f h n⟩

end GapCofinalModuleSystems.Proofs
