import GapActionAutomorphisms.Article

namespace GapActionAutomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro G _ X _ _ f g h ⟨rfl,rfl⟩
  apply MulDistribMulActionHom.ext
  exact (Equiv.ofBijective f.1 f.2).left_inv⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ X _ _ f
  exact f.2⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro G _ X _ _ f g h ⟨rfl,rfl⟩
  apply MulSemiringActionHom.ext
  exact (Equiv.ofBijective f.1 f.2).left_inv⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro G _ X _ _ f
  exact f.2⟩

theorem proof4 : obligation4 := ⟨True.intro, by
  unfold claim4
  rintro G _ X _ _ f g h ⟨rfl,rfl⟩
  apply DistribMulActionHom.ext
  exact (Equiv.ofBijective f.1 f.2).left_inv⟩

theorem proof5 : obligation5 := ⟨True.intro, by
  unfold claim5
  intro G _ X _ _ f
  exact f.2⟩

end GapActionAutomorphisms.Proofs
