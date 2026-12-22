import GapLanguageSums.Article

namespace GapLanguageSums.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, M, N, f, g⟩
  exact FirstOrder.Language.LHom.sumInl_injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, M, N, f, g⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, M, N, f, g⟩
  exact FirstOrder.Language.LHom.sumInr_injective⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L, M, N, f, g⟩
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨L, M, f⟩
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro ⟨L, M, f⟩
  rfl⟩

end GapLanguageSums.Proofs
