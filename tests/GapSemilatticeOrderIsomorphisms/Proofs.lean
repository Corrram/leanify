import GapSemilatticeOrderIsomorphisms.Article

namespace GapSemilatticeOrderIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨X,Y,f⟩
  exact (HeytAlg.Iso.mk (α := X) (β := Y) f).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨X,Y,f⟩
  exact (SemilatInfCat.Iso.mk (α := X) (β := Y) f).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨X,Y,f⟩
  exact (SemilatSupCat.Iso.mk (α := X) (β := Y) f).hom_inv_id⟩

end GapSemilatticeOrderIsomorphisms.Proofs
