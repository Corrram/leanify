import GapAlgebraColimitCongruences.Article

namespace GapAlgebraColimitCongruences.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X _ D u _
  exact ⟨rfl, MonCat.Colimits.Relation.mul_one _⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X _ D u _
  exact ⟨rfl, RingCat.Colimits.Relation.mul_one _⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ D u _
  exact ⟨rfl, CommRingCat.Colimits.Relation.mul_one _⟩⟩

end GapAlgebraColimitCongruences.Proofs
