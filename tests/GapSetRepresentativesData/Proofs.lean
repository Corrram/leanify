import GapSetRepresentativesData.Article

namespace GapSetRepresentativesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro a
  exact @ZFSet.Definable₁.mk_out a.1 a.2.1 a.2.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro b
  exact @ZFSet.Definable₂.mk_out b.1 b.2.1 b.2.2.1 b.2.2.2⟩

end GapSetRepresentativesData.Proofs
