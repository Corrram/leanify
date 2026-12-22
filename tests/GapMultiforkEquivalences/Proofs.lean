import GapMultiforkEquivalences.Article

namespace GapMultiforkEquivalences.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,X,Y,J,a,b,f,g,x⟩
  exact ((MulticospanIndex.multiforkOfParallelHomsEquivFork J f g).counitIso.app x).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,J,I,s,t,e,⟨h⟩,x⟩
  exact (Multifork.isLimitEquivOfIsos s t e (fun _ => Iso.refl _) (fun _ => Iso.refl _) (by simp) (by simp) (by simpa using h)).symm_apply_apply x⟩

end GapMultiforkEquivalences.Proofs
