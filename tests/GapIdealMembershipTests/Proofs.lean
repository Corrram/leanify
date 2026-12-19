import GapIdealMembershipTests.Article

namespace GapIdealMembershipTests.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, I, p⟩
  exact mem_reesAlgebra_iff I p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, J, I, x⟩
  rfl⟩

end GapIdealMembershipTests.Proofs
