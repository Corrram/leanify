import GapCochainMapConstruction.Article

namespace GapCochainMapConstruction.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, Y, f, n⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, n⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, X, Y⟩
  intro u w h t
  exact ⟨rfl, rfl⟩⟩

end GapCochainMapConstruction.Proofs
