import GapCochainShiftTransport.Article

namespace GapCochainShiftTransport.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro C _ _ x
  rfl⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro C _ _ x
  simp only [CochainComplex.HomComplex.Cochain.leftUnshift_leftShift]⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro C _ _ x
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro C _ _ x
  simp only [CochainComplex.HomComplex.Cochain.rightUnshift_rightShift]⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro C _ _ x
  rfl⟩

end GapCochainShiftTransport.Proofs
