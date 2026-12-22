import GapPartialOrderIsomorphisms.Article

namespace GapPartialOrderIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact ⟨(PartOrd.Iso.mk (α := X) (β := Y) f).hom_inv_id, (PartOrd.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact ⟨(Preord.Iso.mk (α := X) (β := Y) f).hom_inv_id, (Preord.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f⟩
  exact ⟨(PartOrdEmb.Iso.mk (α := X) (β := Y) f).hom_inv_id, (PartOrdEmb.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨X,Y,f⟩
  exact ⟨(LinOrd.Iso.mk (α := X) (β := Y) f).hom_inv_id, (LinOrd.dualEquiv.unitIso.app X).hom_inv_id⟩⟩

end GapPartialOrderIsomorphisms.Proofs
