import GapLocalizedModuleMaps.Article

namespace GapLocalizedModuleMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, s, D, M, N, n, f, ⟨ht⟩, ⟨hs⟩, ⟨hf⟩, I, v, i⟩
  apply Module.Basis.ofIsLocalizedModule_apply⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, s, D, M, N, n, f, ⟨ht⟩, ⟨hs⟩, ⟨hf⟩, e, x⟩
  rfl⟩

end GapLocalizedModuleMaps.Proofs
