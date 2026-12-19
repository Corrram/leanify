import GapPrimePairProjections.Article

namespace GapPrimePairProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨P,p,I⟩
  intro h
  exact ⟨rfl,h.toPrimePair.isCompl_I_F⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨P,p,F⟩
  intro h
  exact ⟨rfl,h.toPrimePair.isCompl_I_F⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨P,p,F⟩
  intro h
  exact Order.PFilter.infGi.choice_eq _ h⟩

end GapPrimePairProjections.Proofs
