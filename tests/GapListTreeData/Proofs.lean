import GapListTreeData.Article

namespace GapListTreeData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro X t l rfl
  exact WType.leftInverse_list X t⟩

end GapListTreeData.Proofs
