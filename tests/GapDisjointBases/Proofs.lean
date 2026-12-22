import GapDisjointBases.Article

namespace GapDisjointBases.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, S, a, A, B, ⟨h⟩, ⟨g⟩, I, b, i⟩
  exact h.basisOfBasisLeft_apply g b i⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, S, a, A, B, ⟨h⟩, ⟨g⟩, I, b, i⟩
  exact h.algebraMap_basisOfBasisRight_apply g b i⟩

end GapDisjointBases.Proofs
