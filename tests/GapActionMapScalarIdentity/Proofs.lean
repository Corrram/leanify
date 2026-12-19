import GapActionMapScalarIdentity.Article

namespace GapActionMapScalarIdentity.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro M _ X d
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro M _ X d
  rfl⟩

end GapActionMapScalarIdentity.Proofs
