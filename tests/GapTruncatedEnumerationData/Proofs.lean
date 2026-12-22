import GapTruncatedEnumerationData.Article

namespace GapTruncatedEnumerationData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro A
  obtain ⟨n,e⟩ := A.2.out
  exact Finite.of_injective e e.injective⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro A
  let := A.2
  exact inferInstanceAs (Finite A.1)⟩

end GapTruncatedEnumerationData.Proofs
