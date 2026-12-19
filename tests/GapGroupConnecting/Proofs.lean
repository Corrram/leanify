import GapGroupConnecting.Article

namespace GapGroupConnecting.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨R, G, X, ⟨h⟩, n⟩
  exact (groupHomology.mapShortComplex₁ h (i := n+1) (j := n) rfl).zero⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨R, G, X, ⟨h⟩, n⟩
  exact (groupHomology.mapShortComplex₃ h (i := n+1) (j := n) rfl).zero⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨R, G, X, ⟨h⟩, n⟩
  exact (groupCohomology.mapShortComplex₁ h (i := n) (j := n+1) rfl).zero⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨R, G, X, ⟨h⟩, n⟩
  exact (groupCohomology.mapShortComplex₃ h (i := n) (j := n+1) rfl).zero⟩

end GapGroupConnecting.Proofs
