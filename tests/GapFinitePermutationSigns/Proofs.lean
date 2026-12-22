import GapFinitePermutationSigns.Article

namespace GapFinitePermutationSigns.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  intro x h
  exact Equiv.Perm.signBijAux_mem (f := x.2.1) x.2.2 h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  intro x
  exact Equiv.Perm.mem_ofSign.mpr (Equiv.Perm.mem_alternatingGroup.mp x.2.property)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  intro x h
  exact Subgroup.subset_closure (a := x.2) (k := {g : alternatingGroup (Fin x.1) | g.val.cycleType = {2,2}}) h⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  intro x h
  exact Equiv.Perm.viaEmbeddingHom_injective x.2.2.1 (h.trans (map_one (Equiv.Perm.viaEmbeddingHom x.2.2.1)).symm)⟩

end GapFinitePermutationSigns.Proofs
