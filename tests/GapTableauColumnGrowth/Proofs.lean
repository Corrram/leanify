import GapTableauColumnGrowth.Article

namespace GapTableauColumnGrowth.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨d,f,h,g,z⟩
  intro i j p
  exact g i (i+1) j (Nat.lt_succ_self i) p⟩

end GapTableauColumnGrowth.Proofs
