import GapModuleScalarSequences.Article

namespace GapModuleScalarSequences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, M, r⟩
  exact ModuleCat.smulShortComplex_exact M r⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, M, N, J, f, x, i⟩
  rfl⟩

end GapModuleScalarSequences.Proofs
