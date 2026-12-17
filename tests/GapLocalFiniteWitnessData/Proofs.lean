import GapLocalFiniteWitnessData.Article

namespace GapLocalFiniteWitnessData.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ w
  exact (w.2.2.2.1.bas w.2.2.2.2).2⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ w
  exact w.2.2.1.isOpen _⟩

end GapLocalFiniteWitnessData.Proofs
