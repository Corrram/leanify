import GapPresentationProjections.Article

namespace GapPresentationProjections.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro R _ X _ _ P Q f _ a
  exact f.2.2.toRingHom_algebraMap a⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro R _ X _ _ G H f _ i
  exact f.2.2.aeval_val i⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro R _ X _ _ p
  exact p.2.2.map_inj⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro R _ X _ _ p
  exact p.2.map_surjective⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  intro G _ N _ s x u _ h
  subst u
  exact s.2.rightHom_inl x⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ N _ s x u _ h
  subst u
  exact s.2.rightHom_inl x⟩

theorem proof6 : obligation6 := ⟨True.intro, by
  unfold claim6
  intro G _ f
  exact f.2.closure_eq_top⟩

end GapPresentationProjections.Proofs
