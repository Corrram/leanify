import GapInternalAlgebraIsoLifts.Article

namespace GapInternalAlgebraIsoLifts.Proofs
open Leanify.Types
open CategoryTheory CategoryTheory.Limits

theorem proof0 : obligation0 := ⟨True.intro, by
  unfold claim0
  rintro ⟨C,c,m,X,Y,f⟩
  exact (Mon.mkIso (M := X) (N := Y) ((Mon.forget C).mapIso f)).hom_inv_id⟩

theorem proof1 : obligation1 := ⟨True.intro, by
  unfold claim1
  rintro ⟨C,c,m,X,Y,f⟩
  exact (AddMon.mkIso (M := X) (N := Y) ((AddMon.forget C).mapIso f)).hom_inv_id⟩

theorem proof2 : obligation2 := ⟨True.intro, by
  unfold claim2
  rintro ⟨C,c,m,h,X,Y,f⟩
  exact (CommMon.mkIso (M := X) (N := Y) ((CommMon.forget₂Mon C ⋙ Mon.forget C).mapIso f) (IsMonHom.one_hom f.hom.hom.hom) (IsMonHom.mul_hom f.hom.hom.hom)).hom_inv_id⟩

end GapInternalAlgebraIsoLifts.Proofs
