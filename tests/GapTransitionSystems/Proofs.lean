import GapTransitionSystems.Article

namespace GapTransitionSystems.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X, f, a, b⟩
  intro h; induction h with
  | refl => exact StateTransition.Reaches₀.refl _
  | tail _ step ih => exact ih.tail step⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X, f, a, b⟩
  intro h; exact Relation.TransGen.to_reflTransGen h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X, Y, f, g, t⟩
  exact StateTransition.fun_respects⟩

end GapTransitionSystems.Proofs
