import GapRuleComponentsData.Article

namespace GapRuleComponentsData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro T N ⟨x,u⟩
  simp⟩

end GapRuleComponentsData.Proofs
