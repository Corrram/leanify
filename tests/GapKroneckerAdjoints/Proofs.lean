import GapKroneckerAdjoints.Article

namespace GapKroneckerAdjoints.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, s, m, n, x⟩
  exact map_star (Matrix.kroneckerStarAlgEquiv (Fin m) (Fin n) R) x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, s, m, n, x⟩
  exact map_star (Matrix.kroneckerTMulStarAlgEquiv (Fin m) (Fin n) R R R R) x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, m, n, x⟩
  exact map_mul (Matrix.kroneckerTMulAlgEquiv (Fin m) (Fin n) R R R R) x x⟩

end GapKroneckerAdjoints.Proofs
