import GapDifferentialFactorizations.Article

namespace GapDifferentialFactorizations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h Y f p
  exact X.liftCycles_i f j h p⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h Y f p
  exact X.p_descOpcycles f j h p⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h Y f p
  exact X.liftCycles_i f j (c.next_eq' h) p⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨V, v, a, I, c, X, i⟩
  intro j h Y f p
  exact X.p_descOpcycles f j (c.prev_eq' h) p⟩

end GapDifferentialFactorizations.Proofs
