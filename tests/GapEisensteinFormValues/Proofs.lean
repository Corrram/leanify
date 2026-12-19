import GapEisensteinFormValues.Article

namespace GapEisensteinFormValues.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨N,⟨h⟩,k,⟨hk⟩,a,z⟩
  rfl⟩

end GapEisensteinFormValues.Proofs
