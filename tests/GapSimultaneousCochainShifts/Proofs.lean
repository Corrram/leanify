import GapSimultaneousCochainShifts.Article

namespace GapSimultaneousCochainShifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,R,r,l,K,L,n,d,x,y⟩
  exact map_add (Cochain.shiftLinearMap R K L n d) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,K,L,n,d,x,y⟩
  apply Subtype.ext
  exact Cochain.shift_add x.val y.val d⟩

end GapSimultaneousCochainShifts.Proofs
