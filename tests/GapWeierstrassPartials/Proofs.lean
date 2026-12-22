import GapWeierstrassPartials.Article

namespace GapWeierstrassPartials.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, r, W⟩
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, r, W⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, r, W⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, r, W⟩
  rfl⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro ⟨R, r, W⟩
  rfl⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  rintro ⟨R, r, W⟩
  rfl⟩

end GapWeierstrassPartials.Proofs
