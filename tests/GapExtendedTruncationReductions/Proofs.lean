import GapExtendedTruncationReductions.Article

namespace GapExtendedTruncationReductions.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,l,n⟩
  exact (asIso (t.eTruncLTGELTSelfToGELT l n)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,l,n⟩
  exact (asIso (t.eTruncLTGELTSelfToLTGE l n)).inv_hom_id⟩

end GapExtendedTruncationReductions.Proofs
