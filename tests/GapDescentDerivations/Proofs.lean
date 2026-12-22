import GapDescentDerivations.Article

namespace GapDescentDerivations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A, B, f, d, ⟨hf⟩, ⟨hd⟩, x⟩
  exact Derivation.liftOfSurjective_apply (d := d) hf hd x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A, B, f, s, d, ⟨hf⟩, ⟨hd⟩, x⟩
  exact Derivation.liftOfRightInverse_apply (d := d) hf hd x⟩

end GapDescentDerivations.Proofs
