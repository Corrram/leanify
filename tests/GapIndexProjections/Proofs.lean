import GapIndexProjections.Article

namespace GapIndexProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro X m a b
  exact le_total (m.toSyn a) (m.toSyn b)⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro X R c _
  exact ⟨c.ser.head,0,rfl⟩⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro X _ g a s h
  rcases h with ⟨rfl,rfl⟩
  rfl⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro K _ V _ _ p i
  exact p.2.reflectionPerm_sq i⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro K _ V _ _ P Q f _
  exact f.2.2.toHom.indexEquiv.injective⟩

end GapIndexProjections.Proofs
