import GapSparseDescent.Article

namespace GapSparseDescent.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I, M, z, s, f, ⟨h⟩, i⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I, B, M, z, f⟩
  exact congrArg (fun g => (⟨I, B, M, z, g⟩ : TotalSparseSection)) ((sigmaFinsuppAddEquivDFinsupp (η := B) (N := M)).symm_apply_apply f)⟩

end GapSparseDescent.Proofs
