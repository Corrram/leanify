import GapAdditiveNumberRepresentations.Article

namespace GapAdditiveNumberRepresentations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨a,b⟩
  exact Int.natCast_add a b⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨a,b⟩
  rfl⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨a,b⟩
  exact sub_add_cancel a b⟩

end GapAdditiveNumberRepresentations.Proofs
