import GapCofanProductFactorizations.Article

namespace GapCofanProductFactorizations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,⟨p⟩,s,⟨a⟩,t,i⟩
  exact (Cofan.isColimitOfIsIsoSigmaDesc s).fac t ⟨i⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,I,J,X,s,t,h,k,u,i,j⟩
  exact (Cofan.IsColimit.prod s h t k).fac u ⟨(i,j)⟩⟩

end GapCofanProductFactorizations.Proofs
