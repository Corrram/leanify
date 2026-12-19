import GapDependentCoproductFactors.Article

namespace GapDependentCoproductFactors.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,I,F,t,J,Y,q,h,k,u,⟨i,j⟩⟩
  exact (Cofan.isColimitTrans t h q k).fac u ⟨⟨i,j⟩⟩⟩

end GapDependentCoproductFactors.Proofs
