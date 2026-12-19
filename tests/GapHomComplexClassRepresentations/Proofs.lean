import GapHomComplexClassRepresentations.Article

namespace GapHomComplexClassRepresentations.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,K,L,n,x⟩
  exact (CochainComplex.HomComplex.homologyAddEquiv K L n).apply_symm_apply x⟩

end GapHomComplexClassRepresentations.Proofs
