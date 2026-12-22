import GapZeroTerminalComparisons.Article

namespace GapZeroTerminalComparisons.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,⟨h⟩,x⟩
  exact h.isTerminal.hom_ext _ _⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,X,Y,⟨h⟩,x⟩
  exact (h.isoIsTerminal x).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,⟨a⟩,X,x⟩
  exact (HasZeroObject.zeroIsoIsTerminal x).hom_inv_id⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨C,c,⟨a⟩,X,x⟩
  exact (HasZeroObject.zeroIsTerminal (C := C)).hom_ext _ _⟩

end GapZeroTerminalComparisons.Proofs
