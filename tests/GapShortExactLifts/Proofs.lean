import GapShortExactLifts.Article

namespace GapShortExactLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, S⟩
  intro h Y _ k p
  exact h.lift_f k p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, S⟩
  intro h Y _ k p
  exact h.g_desc k p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, S⟩
  intro h Y _ k p
  exact h.liftFromProjective_comp k p⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, S⟩
  intro h Y _ k p
  exact h.comp_descToInjective k p⟩

end GapShortExactLifts.Proofs
