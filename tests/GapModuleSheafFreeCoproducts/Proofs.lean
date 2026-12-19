import GapModuleSheafFreeCoproducts.Article

namespace GapModuleSheafFreeCoproducts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,J,R,I,i⟩
  exact (SheafOfModules.isColimitFreeCofan (R := R) I).fac _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,R,S,f⟩
  infer_instance⟩

end GapModuleSheafFreeCoproducts.Proofs
