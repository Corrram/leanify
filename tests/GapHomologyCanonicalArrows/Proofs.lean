import GapHomologyCanonicalArrows.Article

namespace GapHomologyCanonicalArrows.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, S⟩
  exact imageToKernel_arrow S.f S.g S.zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X, Y, f, i, ⟨p⟩⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, i, j⟩
  rfl⟩

end GapHomologyCanonicalArrows.Proofs
