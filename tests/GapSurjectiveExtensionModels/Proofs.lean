import GapSurjectiveExtensionModels.Article

namespace GapSurjectiveExtensionModels.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ A _ _ x  a
  let P := ExtensionFromAlgebraSurjection x
  exact congrArg (fun y => (⟨P,y⟩ : ExtensionRingData R A)) (MvPolynomial.aeval_X (R := R) P.σ a)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ A _ _ x  P u _ h
  subst u
  rfl⟩

end GapSurjectiveExtensionModels.Proofs
