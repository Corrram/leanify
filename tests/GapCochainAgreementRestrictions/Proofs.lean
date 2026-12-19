import GapCochainAgreementRestrictions.Article

namespace GapCochainAgreementRestrictions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,n,x,y,i,j,⟨w⟩,⟨h⟩⟩
  exact fun p q e u => h p q e (u.trans w)⟩

end GapCochainAgreementRestrictions.Proofs
