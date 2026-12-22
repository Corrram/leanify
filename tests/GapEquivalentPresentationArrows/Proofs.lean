import GapEquivalentPresentationArrows.Article

namespace GapEquivalentPresentationArrows.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,E,X,P⟩
  exact (E.injectivePresentationOfMapInjectivePresentation X P).mono⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,E,X,P⟩
  exact (E.projectivePresentationOfMapProjectivePresentation X P).epi⟩

end GapEquivalentPresentationArrows.Proofs
