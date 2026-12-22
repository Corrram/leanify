import GapUnorderedPairConversions.Article

namespace GapUnorderedPairConversions.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨A,x⟩
  exact (Sym2.equivMultiset A).symm_apply_apply x⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨A,o,x⟩
  exact ((Sym2.sortEquiv (α := A))).symm_apply_apply x⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨A,x⟩
  exact ((Sym2.diagElemEquiv (α := A))).symm_apply_apply x⟩

theorem proof3 : obligation3 := ⟨True.intro, by
  unfold claim3
  rintro ⟨A,a,b,c⟩
  exact (Sym2.mkEmbedding a).injective.eq_iff⟩

end GapUnorderedPairConversions.Proofs
