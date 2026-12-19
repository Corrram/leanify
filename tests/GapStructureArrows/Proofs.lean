import GapStructureArrows.Article

namespace GapStructureArrows.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨L, M, N, s, t, f⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨L, M, N, s, t, f⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨L, M, N, s, t, f⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨L, M, N, s, t, f⟩
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨L, M, N, s, t, f⟩
  rfl⟩

end GapStructureArrows.Proofs
