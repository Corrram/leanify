import GapPadicValuationOperations.Article

namespace GapPadicValuationOperations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨p,⟨h⟩,x,y⟩
  exact map_mul (Int.padicValuation p) x y⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨p,⟨h⟩,x,y⟩
  exact map_mul Padic.mulValuation x y⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨p,⟨h⟩,x⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨p,⟨h⟩,x⟩
  exact Padic.eq_ratNorm x⟩

end GapPadicValuationOperations.Proofs
