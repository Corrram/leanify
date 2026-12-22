import GapCoprimeDifferentBases.Article

namespace GapCoprimeDifferentBases.Proofs
open Leanify.Types
attribute [local instance] FractionRing.liftAlgebra

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, R₁, R₂⟩
  intro K L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ F₁ F₂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ h₃ ι b i
  exact Module.Basis.ofIsCoprimeDifferentIdeal_apply A B R₁ R₂ h₁ h₂ h₃ b i⟩

end GapCoprimeDifferentBases.Proofs
