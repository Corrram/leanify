import GapRelationPairDecompositions.Article

namespace GapRelationPairDecompositions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,P,z,⟨h⟩⟩
  exact Sym2.attachWith_map_subtypeVal h⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,r,h⟩
  exact congrArg Subtype.val ((Sym2.fromRelOrderIso A).symm_apply_apply ⟨r,h⟩)⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,B,r,f,⟨h⟩,⟨i⟩⟩
  exact (Equiv.sigmaFiberFromRel h i).bijective⟩

end GapRelationPairDecompositions.Proofs
