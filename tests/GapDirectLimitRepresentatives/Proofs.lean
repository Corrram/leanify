import GapDirectLimitRepresentatives.Article

namespace GapDirectLimitRepresentatives.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨I,p,F⟩
  intro j T f t e C u h i x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨I,p,F⟩
  intro j T f t e b u h i
  exact DirectLimit.map₀_def f u h i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨I,p,F⟩
  intro j T f t e u h i x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨I,p,F⟩
  intro j T f t e u h i x y
  exact DirectLimit.map₂_def f f f u h i x y⟩

end GapDirectLimitRepresentatives.Proofs
