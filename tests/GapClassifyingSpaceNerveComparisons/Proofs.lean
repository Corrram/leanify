import GapClassifyingSpaceNerveComparisons.Article

namespace GapClassifyingSpaceNerveComparisons.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨G,g,n,x⟩
  let e := (classifyingSpaceUniversalCover.cechNerveTerminalFromIso G).app n
  exact congrArg (fun f : CategoryTheory.End ((classifyingSpaceUniversalCover G).obj n) => f.hom x) e.inv_hom_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨G,g,n,x⟩
  exact CategoryTheory.Iso.inv_hom_id_apply ((classifyingSpaceUniversalCover.cechNerveTerminalFromIsoCompForget G).app n) x⟩

end GapClassifyingSpaceNerveComparisons.Proofs
