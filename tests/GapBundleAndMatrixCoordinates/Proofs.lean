import GapBundleAndMatrixCoordinates.Article

namespace GapBundleAndMatrixCoordinates.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨f,x⟩
  exact ⟨rfl,rfl,rfl⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨f,a,b⟩
  exact map_add (AddMonoidHom.mapDMatrix (α := fun (_ _ : ℕ) => ℤ) (β := fun _ _ => ℤ) (fun {_ _} => f)) a b⟩

end GapBundleAndMatrixCoordinates.Proofs
