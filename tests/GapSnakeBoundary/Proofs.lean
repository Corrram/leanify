import GapSnakeBoundary.Article

namespace GapSnakeBoundary.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ x
  exact congrArg (Sigma.mk x) (SnakeLemma.δ'_eq x.i₁ x.i₂ x.i₃ x.f₁ x.f₂ x.hf x.g₁ x.g₂ x.hg x.h₁ x.h₂ x.inc x.hi x.proj x.hp (Function.RightInverse.surjective (congrFun x.hσ)) (Function.LeftInverse.injective (congrFun x.hρ)) x.x _ (congrFun x.hσ (x.inc x.x)) _ (SnakeLemma.δ_aux x.i₂ x.i₃ x.f₂ x.g₁ x.g₂ x.hg x.h₂ x.σ x.hσ x.ρ x.hρ x.inc x.hi x.x))⟩

end GapSnakeBoundary.Proofs
