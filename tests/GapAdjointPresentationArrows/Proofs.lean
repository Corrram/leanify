import GapAdjointPresentationArrows.Article

namespace GapAdjointPresentationArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,F,G,X,u,⟨h⟩,P⟩
  exact (u.mapInjectivePresentation X P).mono⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,F,G,X,u,⟨h⟩,P⟩
  exact (u.mapProjectivePresentation X P).epi⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,F,G,X,u,⟨h⟩,⟨r⟩,P⟩
  exact (u.injectivePresentationOfMap X P).mono⟩

end GapAdjointPresentationArrows.Proofs
