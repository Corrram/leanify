import GapCoinvariantClasses.Article

namespace GapCoinvariantClasses.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ G _ c
  exact Representation.Coinvariants.mk_surjective c.1.ρ c.2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro R _ G _ ⟨Y,c⟩
  exact congrArg (Sigma.mk Y) (neg_neg c)⟩

end GapCoinvariantClasses.Proofs
