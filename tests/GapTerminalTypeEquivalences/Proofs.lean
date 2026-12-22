import GapTerminalTypeEquivalences.Article

namespace GapTerminalTypeEquivalences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,x⟩
  exact (Types.isTerminalEquivUnique X).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,x⟩
  exact (Types.isTerminalEquivIsoPUnit X).symm_apply_apply x⟩

end GapTerminalTypeEquivalences.Proofs
