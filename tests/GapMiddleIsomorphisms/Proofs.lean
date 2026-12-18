import GapMiddleIsomorphisms.Article

namespace GapMiddleIsomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ N _ s t e _ f _ h
  subst f
  exact e.2.2.rightHom_comm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ N _ s t e _ f _ h
  subst f
  exact e.2.2.rightHom_comm⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ I _ _ s i j h
  rw [h.1,h.2]
  exact s.hij⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ I _ _ s a b h
  exact h.1.trans h.2.symm⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro R _ c
  exact c.toSubsemiring.one_mem⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro R _ f
  exact MulOpposite.opEquiv.symm.bijective.comp f.toRingEquiv.bijective⟩

end GapMiddleIsomorphisms.Proofs
