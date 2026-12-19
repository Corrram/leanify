import GapMatrixIndexMaps.Article

namespace GapMatrixIndexMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, R, M, p⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, R, S, i, r, s, f, M⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  classical
  rintro ⟨I, J, i, j, f, M⟩
  exact Matrix.liftLinear_apply ℝ f M⟩

end GapMatrixIndexMaps.Proofs
