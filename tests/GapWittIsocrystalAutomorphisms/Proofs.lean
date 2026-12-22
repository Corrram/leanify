import GapWittIsocrystalAutomorphisms.Article

namespace GapWittIsocrystalAutomorphisms.Proofs
open Leanify.Types

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨V,a,i,x⟩
  exact (WittVector.Isocrystal.frobenius 2 (ZMod 2) (V := V)).toEquiv.symm_apply_apply x⟩

end GapWittIsocrystalAutomorphisms.Proofs
