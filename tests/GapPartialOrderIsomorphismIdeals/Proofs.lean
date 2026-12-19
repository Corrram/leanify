import GapPartialOrderIsomorphismIdeals.Article

namespace GapPartialOrderIsomorphismIdeals.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,l,B,m,I⟩
  intro d b t n x h
  exact (Order.PartialIso.funOfIdeal x I h).property⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,l,B,m,I⟩
  intro d b t n y h
  exact (Order.PartialIso.invOfIdeal y I h).property⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,l,B,m,f⟩
  intro x y h
  exact Finset.mem_image.mpr ⟨(x,y), h, rfl⟩⟩

end GapPartialOrderIsomorphismIdeals.Proofs
