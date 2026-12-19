import GapReindexedMachines.Article

namespace GapReindexedMachines.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, S, T, M, f, g⟩
  exact congrArg (fun N => (⟨B, T, N⟩ : ChangedMachine)) (DFA.comap_reindex M f g)⟩

end GapReindexedMachines.Proofs
