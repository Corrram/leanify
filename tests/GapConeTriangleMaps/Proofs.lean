import GapConeTriangleMaps.Article

namespace GapConeTriangleMaps.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, X, Y, f⟩
  exact ⟨X, Y, f, ⟨CategoryTheory.Iso.refl _⟩⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, X, Y, f⟩
  intro A B g u w p
  rfl⟩

end GapConeTriangleMaps.Proofs
