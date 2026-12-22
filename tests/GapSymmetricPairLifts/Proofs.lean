import GapSymmetricPairLifts.Article

namespace GapSymmetricPairLifts.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,B,x⟩
  exact ((Sym2.lift (α := A) (β := B))).apply_symm_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,B,C,x⟩
  exact ((Sym2.lift₂ (α := A) (β := B) (γ := C))).apply_symm_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,f,x,y⟩
  exact f.sym2Map.injective.eq_iff⟩

end GapSymmetricPairLifts.Proofs
