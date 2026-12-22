import GapActionPermutations.Article

namespace GapActionPermutations.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro G _ X _ _ f x g h
  subst g
  exact congrArg (fun r : ActingPermutation G X => r.val x) ((Equiv.Perm.subgroupOfMulAction G X).apply_symm_apply f).symm⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro G _ X _ _ f g h
  subst g
  exact map_inv (Equiv.Perm.subgroupOfMulAction G X).symm f⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro G _ X _ _ f h
  exact (congrArg (Equiv.Perm.subgroupOfMulAction G X).symm h).trans (map_one _)⟩

end GapActionPermutations.Proofs
