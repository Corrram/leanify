import GapComparisonRulesData.Article

namespace GapComparisonRulesData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X c
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X c h
  let := c.1.decidableEq
  exact of_decide_eq_true h⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X c h
  let := c.1.lt
  let := c.1.decidableLT
  exact of_decide_eq_true h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro X c h
  let := c.1.le
  let := c.1.decidableLE
  exact of_decide_eq_true h⟩

end GapComparisonRulesData.Proofs
