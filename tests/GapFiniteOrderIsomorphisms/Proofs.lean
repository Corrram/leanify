import GapFiniteOrderIsomorphisms.Article

namespace GapFiniteOrderIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact ⟨(FinBddDistLat.Iso.mk (α := X) (β := Y) f).hom_inv_id, (FinBddDistLat.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact ⟨(FinBoolAlg.Iso.mk (α := X) (β := Y) f).hom_inv_id, (FinBoolAlg.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f⟩
  exact ⟨(NonemptyFinLinOrd.Iso.mk (α := X) (β := Y) f).hom_inv_id, (NonemptyFinLinOrd.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X,Y,f⟩
  exact (Frm.Iso.mk (α := X) (β := Y) f).hom_inv_id⟩

end GapFiniteOrderIsomorphisms.Proofs
