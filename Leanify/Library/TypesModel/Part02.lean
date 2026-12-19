import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section DerivedExtensions
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFKDerLeftKanOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (S : JFLeftExtOf C D H) : Prop := S.2.2.right.IsLeftKanExtension S.2.2.hom
open Classical in
noncomputable abbrev JFKDerRightDerivedOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (W : Set (ArrowsOf C)) (S : JFLeftExtOf C D H) : Prop := ∃ (_ : S.1.IsLocalization (UMorphismPropertyOf W)), S.2.2.right.IsRightDerivedFunctor S.2.2.hom (UMorphismPropertyOf W)
open Classical in
noncomputable abbrev JFKDerRightKanOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (S : JFRightExtOf C D H) : Prop := S.2.2.left.IsRightKanExtension S.2.2.hom
open Classical in
noncomputable abbrev JFKDerLeftDerivedOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (W : Set (ArrowsOf C)) (S : JFRightExtOf C D H) : Prop := ∃ (_ : S.1.IsLocalization (UMorphismPropertyOf W)), S.2.2.left.IsLeftDerivedFunctor S.2.2.hom (UMorphismPropertyOf W)
end DerivedExtensions
section ShiftCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSHCPointOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (M : AddMonCat.{0}) (s : HasShift D M) (t : HasShift C M) (F : D ⥤ C), letI := s; letI := t; F.CommShift M × M × D
abbrev JFSHCTransformationOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (M : AddMonCat.{0}) (s : HasShift D M) (t : HasShift C M) (F G : D ⥤ C), letI := s; letI := t; F.CommShift M × G.CommShift M × (F ⟶ G)
open Classical in
noncomputable abbrev JFSHCComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHCPointOf C) : letI := S.2.2.1; letI := S.2.2.2.1; (shiftFunctor S.1 S.2.2.2.2.2.2.1 ⋙ S.2.2.2.2.1).obj S.2.2.2.2.2.2.2 ⟶ (S.2.2.2.2.1 ⋙ shiftFunctor C S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2 := letI := S.2.2.1; letI := S.2.2.2.1; letI := S.2.2.2.2.2.1; (Functor.CommShift.commShiftIso S.2.2.2.2.1 S.2.2.2.2.2.2.1).hom.app S.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFSHCCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHCTransformationOf C) : Prop := letI := S.2.2.1; letI := S.2.2.2.1; letI := S.2.2.2.2.2.2.1; letI := S.2.2.2.2.2.2.2.1; NatTrans.CommShift S.2.2.2.2.2.2.2.2 S.2.1
open Classical in
noncomputable abbrev JFSHCEachOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHCTransformationOf C) : Prop := letI := S.2.2.1; letI := S.2.2.2.1; letI := S.2.2.2.2.2.2.1; letI := S.2.2.2.2.2.2.2.1; ∀ i : S.2.1, NatTrans.CommShiftCore S.2.2.2.2.2.2.2.2 i
end ShiftCompatibility
section SequenceShifts
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSHSPointOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (M : AddMonCat.{0}) (s : HasShift D M) (F : D ⥤ C), letI := s; F.ShiftSequence M × D
abbrev JFSHSDegreeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (M : AddMonCat.{0}) (s : HasShift D M) (F : D ⥤ C), letI := s; F.ShiftSequence M × M × D
abbrev JFSHSAdditionOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (M : AddMonCat.{0}) (s : HasShift D M) (F : D ⥤ C), letI := s; F.ShiftSequence M × M × M × D
abbrev JFSHSArrowOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (M : AddMonCat.{0}) (s : HasShift D M) (F : D ⥤ C), letI := s; F.ShiftSequence M × (Σ (n : M) (_ : M) (Y X : D), X ⟶ (shiftFunctor D n).obj Y)
open Classical in
noncomputable abbrev JFSHSZeroOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSPointOf C) : letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let X := S.2.2.2.2.2; (F.shift (0 : S.2.1)).obj X ⟶ F.obj X := letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let X := S.2.2.2.2.2; (F.isoShiftZero S.2.1).hom.app X
open Classical in
noncomputable abbrev JFSHSZeroFieldOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSPointOf C) : letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let X := S.2.2.2.2.2; (F.shift (0 : S.2.1)).obj X ⟶ F.obj X := letI := S.2.2.1; letI := S.2.2.2.2.1; let _F := S.2.2.2.1; let X := S.2.2.2.2.2; (S.2.2.2.2.1.isoZero).hom.app X
open Classical in
noncomputable abbrev JFSHSValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSDegreeOf C) : C := letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; (F.shift n).obj S.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFSHSPointIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSDegreeOf C) : letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let X := S.2.2.2.2.2.2; (shiftFunctor S.1 n ⋙ F).obj X ⟶ (F.shift n).obj X := letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let X := S.2.2.2.2.2.2; (F.isoShift n).hom.app X
open Classical in
noncomputable abbrev JFSHSSumOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSAdditionOf C) : letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let Y := S.2.2.2.2.2.2.2; (shiftFunctor S.1 n ⋙ F.shift a).obj Y ⟶ (F.shift (n+a)).obj Y := letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let Y := S.2.2.2.2.2.2.2; (F.shiftIso n a (n+a) rfl).hom.app Y
open Classical in
noncomputable abbrev JFSHSSumFieldOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSAdditionOf C) : letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let Y := S.2.2.2.2.2.2.2; (shiftFunctor S.1 n ⋙ F.shift a).obj Y ⟶ (F.shift (n+a)).obj Y := letI := S.2.2.1; letI := S.2.2.2.2.1; let _F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let Y := S.2.2.2.2.2.2.2; (S.2.2.2.2.1.shiftIso n a (n+a) rfl).hom.app Y
open Classical in
noncomputable abbrev JFSHSMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSArrowOf C) : letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let Y := S.2.2.2.2.2.2.2.1; let _f := S.2.2.2.2.2.2.2.2.2; (F.shift a).obj S.2.2.2.2.2.2.2.2.1 ⟶ (F.shift (n+a)).obj Y := letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let _Y := S.2.2.2.2.2.2.2.1; let f := S.2.2.2.2.2.2.2.2.2; F.shiftMap (n := n) f a (n+a) rfl
open Classical in
noncomputable abbrev JFSHSCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHSArrowOf C) : letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let Y := S.2.2.2.2.2.2.2.1; let _f := S.2.2.2.2.2.2.2.2.2; (F.shift a).obj S.2.2.2.2.2.2.2.2.1 ⟶ (F.shift (n+a)).obj Y := letI := S.2.2.1; letI := S.2.2.2.2.1; let F := S.2.2.2.1; let n := S.2.2.2.2.2.1; let a := S.2.2.2.2.2.2.1; let Y := S.2.2.2.2.2.2.2.1; let f := S.2.2.2.2.2.2.2.2.2; (F.shift a).map f ≫ (F.shiftIso n a (n+a) rfl).hom.app Y
end SequenceShifts
section DiagramComparisons
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDGCConeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cone F
abbrev JFDGCCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cocone F
abbrev JFDGCIsoOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : J ⥤ C), F ≅ G
open Classical in
noncomputable abbrev JFDGCLimitingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDGCConeOf C) : Prop := Nonempty (IsLimit S.2.2)
open Classical in
noncomputable abbrev JFDGCLimitArrowOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasLimits C] (S : JFDGCConeOf C) : S.2.2.pt ⟶ limit S.2.1 := limit.lift S.2.1 S.2.2
open Classical in
noncomputable abbrev JFDGCLimitComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasLimits C] (S : JFDGCConeOf C) : S.2.2.pt ⟶ limit S.2.1 := (limit.isLimit S.2.1).lift S.2.2
open Classical in
noncomputable abbrev JFDGCLimitTransportOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasLimits C] (S : JFDGCIsoOf C) : limit S.2.1 ⟶ limit S.2.2.1 := lim.map S.2.2.2.hom
open Classical in
noncomputable abbrev JFDGCColimitingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDGCCoconeOf C) : Prop := Nonempty (IsColimit S.2.2)
open Classical in
noncomputable abbrev JFDGCColimitArrowOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFDGCCoconeOf C) : colimit S.2.1 ⟶ S.2.2.pt := colimit.desc S.2.1 S.2.2
open Classical in
noncomputable abbrev JFDGCColimitComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFDGCCoconeOf C) : colimit S.2.1 ⟶ S.2.2.pt := (colimit.isColimit S.2.1).desc S.2.2
open Classical in
noncomputable abbrev JFDGCColimitTransportOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFDGCIsoOf C) : colimit S.2.1 ⟶ colimit S.2.2.1 := colim.map S.2.2.2.hom
end DiagramComparisons
section YonedaUniverses
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFYUVYonedaElementOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : Cᵒᵖ ⥤ Type), P.obj (Opposite.op X)
abbrev JFYUVSmallYonedaOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : Cᵒᵖ ⥤ Type), (shrinkYoneda.{0}.obj X ⟶ P)
open Classical in
noncomputable abbrev JFYUVSmallYonedaValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVSmallYonedaOf C) : JFYUVYonedaElementOf C := ⟨S.1, S.2.1, ((shrinkYonedaEquiv.{0} (X := S.1) (P := S.2.1)) S.2.2)⟩
open Classical in
noncomputable abbrev JFYUVSmallYonedaMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVYonedaElementOf C) : JFYUVSmallYonedaOf C := ⟨S.1, S.2.1, (shrinkYonedaEquiv.{0} (X := S.1) (P := S.2.1)).symm S.2.2⟩
abbrev JFYUVLargeYonedaOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : Cᵒᵖ ⥤ Type), (uliftYoneda.{1}.obj X ⟶ (P ⋙ uliftFunctor.{1,0}))
open Classical in
noncomputable abbrev JFYUVLargeYonedaValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVLargeYonedaOf C) : JFYUVYonedaElementOf C := ⟨S.1, S.2.1, ((uliftYonedaEquiv.{1} (X := S.1) (F := (S.2.1 ⋙ uliftFunctor.{1,0}))) S.2.2).down⟩
open Classical in
noncomputable abbrev JFYUVLargeYonedaMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVYonedaElementOf C) : JFYUVLargeYonedaOf C := ⟨S.1, S.2.1, (uliftYonedaEquiv.{1} (X := S.1) (F := (S.2.1 ⋙ uliftFunctor.{1,0}))).symm (ULift.up S.2.2)⟩
abbrev JFYUVCoyonedaElementOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : C ⥤ Type), P.obj X
abbrev JFYUVSmallCoyonedaOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : C ⥤ Type), (shrinkCoyoneda.{0}.obj (Opposite.op X) ⟶ P)
open Classical in
noncomputable abbrev JFYUVSmallCoyonedaValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVSmallCoyonedaOf C) : JFYUVCoyonedaElementOf C := ⟨S.1, S.2.1, ((shrinkCoyonedaEquiv.{0} (X := (Opposite.op S.1)) (P := S.2.1)) S.2.2)⟩
open Classical in
noncomputable abbrev JFYUVSmallCoyonedaMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVCoyonedaElementOf C) : JFYUVSmallCoyonedaOf C := ⟨S.1, S.2.1, (shrinkCoyonedaEquiv.{0} (X := (Opposite.op S.1)) (P := S.2.1)).symm S.2.2⟩
abbrev JFYUVLargeCoyonedaOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : C ⥤ Type), (uliftCoyoneda.{1}.obj (Opposite.op X) ⟶ (P ⋙ uliftFunctor.{1,0}))
open Classical in
noncomputable abbrev JFYUVLargeCoyonedaValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVLargeCoyonedaOf C) : JFYUVCoyonedaElementOf C := ⟨S.1, S.2.1, ((uliftCoyonedaEquiv.{1} (X := (Opposite.op S.1)) (F := (S.2.1 ⋙ uliftFunctor.{1,0}))) S.2.2).down⟩
open Classical in
noncomputable abbrev JFYUVLargeCoyonedaMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYUVCoyonedaElementOf C) : JFYUVLargeCoyonedaOf C := ⟨S.1, S.2.1, (uliftCoyonedaEquiv.{1} (X := (Opposite.op S.1)) (F := (S.2.1 ⋙ uliftFunctor.{1,0}))).symm (ULift.up S.2.2)⟩
end YonedaUniverses
section AdditiveYonedaGroups
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFAYGYonedaOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (Y : C) (X : C) : LZAddCommGrpCatOf := (preadditiveYoneda.obj Y).obj (Opposite.op X)
open Classical in
noncomputable abbrev JFAYGCoyonedaOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (X : C) (Y : C) : LZAddCommGrpCatOf := (preadditiveCoyoneda.obj (Opposite.op X)).obj Y
open Classical in
noncomputable abbrev JFAYGYonedaModuleOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (Y : C) (X : C) : LZAddCommGrpCatOf := (forget₂ _ AddCommGrpCat).obj ((preadditiveYonedaObj Y).obj (Opposite.op X))
open Classical in
noncomputable abbrev JFAYGCoyonedaModuleOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (X : C) (Y : C) : LZAddCommGrpCatOf := (forget₂ _ AddCommGrpCat).obj ((preadditiveCoyonedaObj X).obj Y)
end AdditiveYonedaGroups
section ActionCoherenceMaps
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open Classical in
noncomputable abbrev JFACMLeftUnitOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] (A : D) : (MonoidalLeftActionStruct.actionObj (𝟙_ C) A) ⟶ A := (MonoidalLeftActionStruct.actionUnitIso (C := C) A).hom
open Classical in
noncomputable abbrev JFACMLeftUnitNaturalOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] (A : D) : (MonoidalLeftActionStruct.actionObj (𝟙_ C) A) ⟶ A := (MonoidalLeftAction.actionUnitNatIso C D).hom.app A
open Classical in
noncomputable abbrev JFACMLeftAssocOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] (X : C) (Y : C) (A : D) : (MonoidalLeftActionStruct.actionObj (X ⊗ Y) A) ⟶ (MonoidalLeftActionStruct.actionObj X (MonoidalLeftActionStruct.actionObj Y A)) := (MonoidalLeftActionStruct.actionAssocIso X Y A).hom
open Classical in
noncomputable abbrev JFACMLeftAssocNaturalOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] (X : C) (Y : C) (A : D) : (MonoidalLeftActionStruct.actionObj (X ⊗ Y) A) ⟶ (MonoidalLeftActionStruct.actionObj X (MonoidalLeftActionStruct.actionObj Y A)) := (((MonoidalLeftAction.actionAssocNatIso C D).hom.app X).app Y).app A
open Classical in
noncomputable abbrev JFACMRightUnitOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] (A : D) : (MonoidalRightActionStruct.actionObj A (𝟙_ C)) ⟶ A := (MonoidalRightActionStruct.actionUnitIso (C := C) A).hom
open Classical in
noncomputable abbrev JFACMRightUnitNaturalOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] (A : D) : (MonoidalRightActionStruct.actionObj A (𝟙_ C)) ⟶ A := (MonoidalRightAction.actionUnitNatIso C D).hom.app A
open Classical in
noncomputable abbrev JFACMRightAssocOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] (X : C) (Y : C) (A : D) : (MonoidalRightActionStruct.actionObj A (X ⊗ Y)) ⟶ (MonoidalRightActionStruct.actionObj (MonoidalRightActionStruct.actionObj A X) Y) := (MonoidalRightActionStruct.actionAssocIso A X Y).hom
open Classical in
noncomputable abbrev JFACMRightAssocNaturalOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] (X : C) (Y : C) (A : D) : (MonoidalRightActionStruct.actionObj A (X ⊗ Y)) ⟶ (MonoidalRightActionStruct.actionObj (MonoidalRightActionStruct.actionObj A X) Y) := (((MonoidalRightAction.actionAssocNatIso C D).hom.app X).app Y).app A
end ActionCoherenceMaps
section ActionMorphisms
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open Classical in
noncomputable abbrev JFAMOLeftObjectOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] {A B : D} (X : C) (g : A ⟶ B) : (MonoidalLeftActionStruct.actionObj X A) ⟶ (MonoidalLeftActionStruct.actionObj X B) := MonoidalLeftActionStruct.actionHomRight X g
open Classical in
noncomputable abbrev JFAMOLeftTranslationOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] {A B : D} (g : A ⟶ B) (X : C) : (MonoidalLeftActionStruct.actionObj X A) ⟶ (MonoidalLeftActionStruct.actionObj X B) := (MonoidalLeftAction.actionLeft D X).map g
open Classical in
noncomputable abbrev JFAMOLeftComponentOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] {X Y : C} (f : X ⟶ Y) (A : D) : (MonoidalLeftActionStruct.actionObj X A) ⟶ (MonoidalLeftActionStruct.actionObj Y A) := MonoidalLeftActionStruct.actionHomLeft f A
open Classical in
noncomputable abbrev JFAMOLeftOrbitOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] {X Y : C} (f : X ⟶ Y) (A : D) : (MonoidalLeftActionStruct.actionObj X A) ⟶ (MonoidalLeftActionStruct.actionObj Y A) := (MonoidalLeftAction.actionRight C A).map f
open Classical in
noncomputable abbrev JFAMOLeftJointOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] {X Y : C} {A B : D} (f : X ⟶ Y) (g : A ⟶ B) : (MonoidalLeftActionStruct.actionObj X A) ⟶ (MonoidalLeftActionStruct.actionObj Y B) := MonoidalLeftActionStruct.actionHom f g
open Classical in
noncomputable abbrev JFAMOLeftCurriedOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalLeftAction C D] {X Y : C} {A B : D} (f : X ⟶ Y) (g : A ⟶ B) : (MonoidalLeftActionStruct.actionObj X A) ⟶ (MonoidalLeftActionStruct.actionObj Y B) := ((MonoidalLeftAction.curriedAction C D).map f).app A ≫ ((MonoidalLeftAction.curriedAction C D).obj Y).map g
open Classical in
noncomputable abbrev JFAMORightObjectOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] {A B : D} (X : C) (g : A ⟶ B) : (MonoidalRightActionStruct.actionObj A X) ⟶ (MonoidalRightActionStruct.actionObj B X) := MonoidalRightActionStruct.actionHomLeft g X
open Classical in
noncomputable abbrev JFAMORightTranslationOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] {A B : D} (g : A ⟶ B) (X : C) : (MonoidalRightActionStruct.actionObj A X) ⟶ (MonoidalRightActionStruct.actionObj B X) := (MonoidalRightAction.actionRight D X).map g
open Classical in
noncomputable abbrev JFAMORightComponentOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] {X Y : C} (f : X ⟶ Y) (A : D) : (MonoidalRightActionStruct.actionObj A X) ⟶ (MonoidalRightActionStruct.actionObj A Y) := MonoidalRightActionStruct.actionHomRight A f
open Classical in
noncomputable abbrev JFAMORightOrbitOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] {X Y : C} (f : X ⟶ Y) (A : D) : (MonoidalRightActionStruct.actionObj A X) ⟶ (MonoidalRightActionStruct.actionObj A Y) := (MonoidalRightAction.actionLeft C A).map f
open Classical in
noncomputable abbrev JFAMORightJointOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] {X Y : C} {A B : D} (f : X ⟶ Y) (g : A ⟶ B) : (MonoidalRightActionStruct.actionObj A X) ⟶ (MonoidalRightActionStruct.actionObj B Y) := MonoidalRightActionStruct.actionHom g f
open Classical in
noncomputable abbrev JFAMORightCurriedOf {D C : Type} [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalRightAction C D] {X Y : C} {A B : D} (f : X ⟶ Y) (g : A ⟶ B) : (MonoidalRightActionStruct.actionObj A X) ⟶ (MonoidalRightActionStruct.actionObj B Y) := ((MonoidalRightAction.curriedAction C D).map f).app A ≫ ((MonoidalRightAction.curriedAction C D).obj Y).map g
end ActionMorphisms
section CategoricalEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFECQDataOf (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] := C ≌ D
abbrev JFECQOppOf (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] := Cᵒᵖ ≌ Dᵒᵖ
open Classical in
noncomputable abbrev JFECQOnOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (S : JFECQDataOf C D) : Prop := S.functor = F
open Classical in
noncomputable abbrev JFECQReverseOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) : JFECQDataOf D C := S.symm
open Classical in
noncomputable abbrev JFECQOpOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) : JFECQOppOf C D := S.op
open Classical in
noncomputable abbrev JFECQUnopOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQOppOf C D) : JFECQDataOf C D := S.unop
open Classical in
noncomputable abbrev JFECQUnitAdjOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) (X : C) : X ⟶ S.inverse.obj (S.functor.obj X) := S.toAdjunction.unit.app X
open Classical in
noncomputable abbrev JFECQCounitAdjOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) (X : D) : S.functor.obj (S.inverse.obj X) ⟶ X := S.toAdjunction.counit.app X
open Classical in
noncomputable abbrev JFECQUnitOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) (X : C) : X ⟶ S.inverse.obj (S.functor.obj X) := S.unit.app X
open Classical in
noncomputable abbrev JFECQUnitInverseOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) (X : C) : S.inverse.obj (S.functor.obj X) ⟶ X := S.unitInv.app X
open Classical in
noncomputable abbrev JFECQCounitOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) (X : D) : S.functor.obj (S.inverse.obj X) ⟶ X := S.counit.app X
open Classical in
noncomputable abbrev JFECQCounitInverseOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) (X : D) : X ⟶ S.functor.obj (S.inverse.obj X) := S.counitInv.app X
end CategoricalEquivalences
section BifunctorSubstitution
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFBFSLeftPointOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B D H : JFCatSmallOf) (_ : A ⥤ B ⥤ H) (_ : H ⥤ D ⥤ C), A × B × D
abbrev JFBFSLeftMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B D H : JFCatSmallOf) (F G : A ⥤ B ⥤ H) (_ : F ⟶ G) (_ : H ⥤ D ⥤ C), A × B × D
open Classical in
noncomputable abbrev JFBFSLeftValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSLeftPointOf C) : C := (((bifunctorComp₁₂ S.2.2.2.2.1 S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSLeftFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSLeftPointOf C) : C := ((((bifunctorComp₁₂Functor.obj S.2.2.2.2.1).obj S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSLeftComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSLeftPointOf C) : ((((bifunctorComp₁₂ S.2.2.2.2.1 S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2) ⟶ ((((bifunctorComp₁₂ S.2.2.2.2.1 S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2) := ((((Functor.bifunctorComp₁₂Iso S.2.2.2.2.1 S.2.2.2.2.2.1).hom).app S.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSLeftMapFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSLeftMapOf C) : ((((bifunctorComp₁₂ S.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) ⟶ ((((bifunctorComp₁₂ S.2.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) := ((((bifunctorComp₁₂Functor.map S.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSLeftComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSLeftMapOf C) : ((((bifunctorComp₁₂ S.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) ⟶ ((((bifunctorComp₁₂ S.2.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) := ((((bifunctorComp₁₂FunctorMap S.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.2
abbrev JFBFSRightPointOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B D H : JFCatSmallOf) (_ : A ⥤ H ⥤ C) (_ : B ⥤ D ⥤ H), A × B × D
abbrev JFBFSRightMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B D H : JFCatSmallOf) (F G : A ⥤ H ⥤ C) (_ : F ⟶ G) (_ : B ⥤ D ⥤ H), A × B × D
open Classical in
noncomputable abbrev JFBFSRightValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSRightPointOf C) : C := (((bifunctorComp₂₃ S.2.2.2.2.1 S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSRightFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSRightPointOf C) : C := ((((bifunctorComp₂₃Functor.obj S.2.2.2.2.1).obj S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSRightComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSRightPointOf C) : ((((bifunctorComp₂₃ S.2.2.2.2.1 S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2) ⟶ ((((bifunctorComp₂₃ S.2.2.2.2.1 S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2) := ((((Functor.bifunctorComp₂₃Iso S.2.2.2.2.1 S.2.2.2.2.2.1).hom).app S.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSRightMapFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSRightMapOf C) : ((((bifunctorComp₂₃ S.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) ⟶ ((((bifunctorComp₂₃ S.2.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) := ((((bifunctorComp₂₃Functor.map S.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFBFSRightComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBFSRightMapOf C) : ((((bifunctorComp₂₃ S.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) ⟶ ((((bifunctorComp₂₃ S.2.2.2.2.2.1 S.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2.2.2.2) := ((((bifunctorComp₂₃FunctorMap S.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.1).app S.2.2.2.2.2.2.2.2.2.2
end BifunctorSubstitution
section EquivalenceTransport
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFETRForwardOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFECQDataOf C D) : UFunctorOf C D := S.functor
open Classical in
noncomputable abbrev JFETRTransOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (S : JFECQDataOf C D) (T : JFECQDataOf D H) : JFECQDataOf C H := S.trans T
open Classical in
noncomputable abbrev JFETRSourceOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (F : UFunctorOf C H) (S : JFECQDataOf C D) : UFunctorOf D H := (S.congrLeft).functor.obj F
open Classical in
noncomputable abbrev JFETRSourceFunctorOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (F : UFunctorOf C H) (S : JFECQDataOf C D) : UFunctorOf D H := (((Equivalence.congrLeftFunctor C D H).obj S).unop).functor.obj F
open Classical in
noncomputable abbrev JFETRTargetOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (F : UFunctorOf H C) (S : JFECQDataOf C D) : UFunctorOf H D := (S.congrRight).functor.obj F
open Classical in
noncomputable abbrev JFETRTargetFunctorOf {C D H : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallCategory H] (F : UFunctorOf H C) (S : JFECQDataOf C D) : UFunctorOf H D := ((Equivalence.congrRightFunctor H).obj S).functor.obj F
end EquivalenceTransport
section LocalizedFunctors
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFLFCProblemOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B : JFCatSmallOf) (W : MorphismProperty A) (_ : {L : A ⥤ B // L.IsLocalization W}) (_ : {F : A ⥤ C // W.IsInvertedBy F}), A
abbrev JFLFCLiftOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B : JFCatSmallOf) (W : MorphismProperty A) (L : {L : A ⥤ B // L.IsLocalization W}) (F : A ⥤ C) (G : B ⥤ C) (_ : Localization.Lifting L.1 W F G), A
structure JFLFCTransformation (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  W : MorphismProperty A
  L : A ⥤ B
  hL : L.IsLocalization W
  F : A ⥤ C
  G : A ⥤ C
  H : B ⥤ C
  K : B ⥤ C
  hF : Localization.Lifting L W F H
  hG : Localization.Lifting L W G K
  m : F ⟶ G
  X : A
abbrev JFLFCNatOf (C : Type) [Leanify.Types.SmallCategory C] := JFLFCTransformation C
open Classical in
noncomputable abbrev JFLFCSolutionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLFCProblemOf C) : JFLFCLiftOf C := letI := S.2.2.2.1.2; ⟨S.1,S.2.1,S.2.2.1,S.2.2.2.1,S.2.2.2.2.1.1,Localization.lift S.2.2.2.2.1.1 S.2.2.2.2.1.2 S.2.2.2.1.1,inferInstance,S.2.2.2.2.2⟩
open Classical in
noncomputable abbrev JFLFCFactorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLFCProblemOf C) : letI := S.2.2.2.1.2; (S.2.2.2.1.1 ⋙ Localization.lift S.2.2.2.2.1.1 S.2.2.2.2.1.2 S.2.2.2.1.1).obj S.2.2.2.2.2 ⟶ S.2.2.2.2.1.1.obj S.2.2.2.2.2 := letI := S.2.2.2.1.2; (Localization.fac S.2.2.2.2.1.1 S.2.2.2.2.1.2 S.2.2.2.1.1).hom.app S.2.2.2.2.2
open Classical in
noncomputable abbrev JFLFCCompareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLFCLiftOf C) : (S.2.2.2.1.1 ⋙ S.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2 ⟶ S.2.2.2.2.1.obj S.2.2.2.2.2.2.2 := letI := S.2.2.2.2.2.2.1; (Localization.Lifting.iso S.2.2.2.1.1 S.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2.1).hom.app S.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFLFCInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLFCNatOf C) : S.H.obj (S.L.obj S.X) ⟶ S.K.obj (S.L.obj S.X) := letI := S.hL; letI := S.hF; letI := S.hG; (Localization.liftNatTrans S.L S.W S.F S.G S.H S.K S.m).app (S.L.obj S.X)
open Classical in
noncomputable abbrev JFLFCCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLFCNatOf C) : S.H.obj (S.L.obj S.X) ⟶ S.K.obj (S.L.obj S.X) := letI := S.hF; letI := S.hG; (Localization.Lifting.iso S.L S.W S.F S.H).hom.app S.X ≫ S.m.app S.X ≫ (Localization.Lifting.iso S.L S.W S.G S.K).inv.app S.X
end LocalizedFunctors
section MultivariableLocalization
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLMVSource where
  A : JFCatSmallOf
  B : JFCatSmallOf
  W : MorphismProperty A
  L : A ⥤ B
  allId : W.ContainsIdentities
  loc : L.IsLocalization W
  x : A
abbrev JFLMVBiProblemOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X Y : JFLMVSource) (F : X.A ⥤ Y.A ⥤ C), PLift (MorphismProperty.IsInvertedBy₂ X.W Y.W F)
abbrev JFLMVBiSolutionOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X Y : JFLMVSource) (F : X.A ⥤ Y.A ⥤ C) (G : X.B ⥤ Y.B ⥤ C), Localization.Lifting₂ X.L Y.L X.W Y.W F G
open Classical in
noncomputable abbrev JFLMVBiSolveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVBiProblemOf C) : JFLMVBiSolutionOf C := letI := S.1.allId; letI := S.1.loc; letI := S.2.1.allId; letI := S.2.1.loc; let G := Localization.lift₂ S.2.2.1 S.2.2.2.down S.1.L S.2.1.L; ⟨S.1, S.2.1, S.2.2.1, G, inferInstance⟩
open Classical in
noncomputable abbrev JFLMVBiOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVBiProblemOf C) : C := ((S.2.2.1).obj S.1.x).obj S.2.1.x
open Classical in
noncomputable abbrev JFLMVBiTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVBiSolutionOf C) : C := ((S.2.2.1).obj S.1.x).obj S.2.1.x
open Classical in
noncomputable abbrev JFLMVBiCompareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVBiSolutionOf C) : ((S.2.2.2.1).obj (S.1.L.obj S.1.x)).obj (S.2.1.L.obj S.2.1.x) ⟶ ((S.2.2.1).obj S.1.x).obj S.2.1.x := ((S.2.2.2.2.iso.hom).app S.1.x).app S.2.1.x
abbrev JFLMVTriProblemOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X Y Z : JFLMVSource) (F : X.A ⥤ Y.A ⥤ Z.A ⥤ C), PLift (MorphismProperty.IsInvertedBy₃ X.W Y.W Z.W F)
abbrev JFLMVTriSolutionOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X Y Z : JFLMVSource) (F : X.A ⥤ Y.A ⥤ Z.A ⥤ C) (G : X.B ⥤ Y.B ⥤ Z.B ⥤ C), Localization.Lifting₃ X.L Y.L Z.L X.W Y.W Z.W F G
open Classical in
noncomputable abbrev JFLMVTriSolveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVTriProblemOf C) : JFLMVTriSolutionOf C := letI := S.1.allId; letI := S.1.loc; letI := S.2.1.allId; letI := S.2.1.loc; letI := S.2.2.1.allId; letI := S.2.2.1.loc; let G := Localization.lift₃ S.2.2.2.1 S.2.2.2.2.down S.1.L S.2.1.L S.2.2.1.L; ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, G, inferInstance⟩
open Classical in
noncomputable abbrev JFLMVTriOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVTriProblemOf C) : C := (((S.2.2.2.1).obj S.1.x).obj S.2.1.x).obj S.2.2.1.x
open Classical in
noncomputable abbrev JFLMVTriTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVTriSolutionOf C) : C := (((S.2.2.2.1).obj S.1.x).obj S.2.1.x).obj S.2.2.1.x
open Classical in
noncomputable abbrev JFLMVTriCompareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLMVTriSolutionOf C) : (((S.2.2.2.2.1).obj (S.1.L.obj S.1.x)).obj (S.2.1.L.obj S.2.1.x)).obj (S.2.2.1.L.obj S.2.2.1.x) ⟶ (((S.2.2.2.1).obj S.1.x).obj S.2.1.x).obj S.2.2.1.x := (((S.2.2.2.2.2.iso.hom).app S.1.x).app S.2.1.x).app S.2.2.1.x
end MultivariableLocalization
section ProductSymmetries
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFPBRSwapOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] (X : P) : (VZProdCatOf.ofProd (P := P)).obj ((VZProdCatOf.toProd (C := C) (D := D)).obj X) ⟶ (VZProdCatOf.ofProd (P := P)).obj ((VZProdCatOf.toProd (C := C) (D := D)).obj X) := (VZProdCatOf.ofProd (P := P)).map ((Prod.symmetry C D).hom.app ((VZProdCatOf.toProd (C := C) (D := D)).obj X))
open Classical in
noncomputable abbrev JFPBRBraidOf {P C D : Type} [Leanify.Types.SmallCategory P] [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] [VZProdCatOf C D P] (X : P) : (VZProdCatOf.ofProd (P := P)).obj ((VZProdCatOf.toProd (C := C) (D := D)).obj X) ⟶ (VZProdCatOf.ofProd (P := P)).obj ((VZProdCatOf.toProd (C := C) (D := D)).obj X) := (VZProdCatOf.ofProd (P := P)).map ((Prod.braiding C D).unitIso.inv.app ((VZProdCatOf.toProd (C := C) (D := D)).obj X))
end ProductSymmetries
section ProductDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPDILeftOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A B D : JFCatSmallOf, (A × B) × D ⥤ C
abbrev JFPDIRightOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A B D : JFCatSmallOf, A × B × D ⥤ C
abbrev JFPDIFourOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A B D E : JFCatSmallOf, (A × B) × (D × E) ⥤ C
abbrev JFPDIInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B D E : JFCatSmallOf) (_ : A ≌ D) (_ : B ≌ E) (_ : D × E ⥤ C), A × B
open Classical in
noncomputable abbrev JFPDIAssociateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDILeftOf C) : JFPDIRightOf C := ⟨S.1,S.2.1,S.2.2.1,prod.inverseAssociator S.1 S.2.1 S.2.2.1 ⋙ S.2.2.2⟩
open Classical in
noncomputable abbrev JFPDIReturnOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDIRightOf C) : JFPDILeftOf C := ⟨S.1,S.2.1,S.2.2.1,prod.associator S.1 S.2.1 S.2.2.1 ⋙ S.2.2.2⟩
open Classical in
noncomputable abbrev JFPDITransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDILeftOf C) : JFPDIRightOf C := ⟨S.1,S.2.1,S.2.2.1,(prod.associativity S.1 S.2.1 S.2.2.1).inverse ⋙ S.2.2.2⟩
open Classical in
noncomputable abbrev JFPDIInterchangeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDIFourOf C) : JFPDIFourOf C := ⟨S.1,S.2.2.1,S.2.1,S.2.2.2.1,(prod.prodμ ..).functor ⋙ S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFPDIJointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDIInputOf C) : C := ((S.2.2.2.2.1.prod S.2.2.2.2.2.1).functor ⋙ S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFPDISeparateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDIInputOf C) : C := ((S.2.2.2.2.1.functor.prod S.2.2.2.2.2.1.functor) ⋙ S.2.2.2.2.2.2.1).obj S.2.2.2.2.2.2.2
end ProductDiagrams
section ShiftIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSFIPairOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : JFHShShift C, A.M × A.M × C
abbrev JFSFISplitOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A : JFHShShift C) (i j : A.M) (_ : {k : A.M // i+j = k}), C
abbrev JFSFICancelOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A : JFHShShift C) (x : A.M × A.M), PLift (x.1+x.2 = 0) × C
abbrev JFSFISymOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : JFHShCommShift C, A.M × A.M × C
open Classical in
noncomputable abbrev JFSFISumOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSFIPairOf C) : letI := S.1.s; (shiftFunctor C (S.2.1 + S.2.2.1)).obj S.2.2.2 ⟶ (shiftFunctor C S.2.1 ⋙ shiftFunctor C S.2.2.1).obj S.2.2.2 := letI := S.1.s; (shiftFunctorAdd C S.2.1 S.2.2.1).hom.app S.2.2.2
open Classical in
noncomputable abbrev JFSFISplitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSFISplitOf C) : letI := S.1.s; (shiftFunctor C S.2.2.2.1.1).obj S.2.2.2.2 ⟶ (shiftFunctor C S.2.1 ⋙ shiftFunctor C S.2.2.1).obj S.2.2.2.2 := letI := S.1.s; (shiftFunctorAdd' C S.2.1 S.2.2.1 S.2.2.2.1.1 S.2.2.2.1.2).hom.app S.2.2.2.2
open Classical in
noncomputable abbrev JFSFICancelMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSFICancelOf C) : letI := S.1.s; (shiftFunctor C S.2.1.1 ⋙ shiftFunctor C S.2.1.2).obj S.2.2.2 ⟶ S.2.2.2 := letI := S.1.s; (shiftFunctorCompIsoId C S.2.1.1 S.2.1.2 S.2.2.1.down).hom.app S.2.2.2
open Classical in
noncomputable abbrev JFSFICommuteOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSFISymOf C) : letI := S.1.s; (shiftFunctor C S.2.1 ⋙ shiftFunctor C S.2.2.1).obj S.2.2.2 ⟶ (shiftFunctor C S.2.2.1 ⋙ shiftFunctor C S.2.1).obj S.2.2.2 := letI := S.1.s; (shiftFunctorComm C S.2.1 S.2.2.1).hom.app S.2.2.2
end ShiftIsomorphisms
section ForkFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFFKFKernelOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := Σ (X Y : C) (f : X ⟶ Y), KernelFork f
open Classical in
noncomputable abbrev JFFKFKernelLegOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFFKFKernelOf C) : S.2.2.2.pt ⟶ S.1 := S.2.2.2.ι
open Classical in
noncomputable abbrev JFFKFKernelArrowOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [HasKernels C] (S : JFFKFKernelOf C) : S.2.2.2.pt ⟶ kernel S.2.2.1 := kernel.lift S.2.2.1 S.2.2.2.ι (KernelFork.condition S.2.2.2)
open Classical in
noncomputable abbrev JFFKFKernelCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [HasKernels C] (S : JFFKFKernelOf C) : S.2.2.2.pt ⟶ S.1 := kernel.lift S.2.2.1 S.2.2.2.ι (KernelFork.condition S.2.2.2) ≫ kernel.ι S.2.2.1
abbrev JFFKFCokernelOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := Σ (X Y : C) (f : X ⟶ Y), CokernelCofork f
open Classical in
noncomputable abbrev JFFKFCokernelLegOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFFKFCokernelOf C) : S.2.1 ⟶ S.2.2.2.pt := S.2.2.2.π
open Classical in
noncomputable abbrev JFFKFCokernelArrowOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [HasCokernels C] (S : JFFKFCokernelOf C) : cokernel S.2.2.1 ⟶ S.2.2.2.pt := cokernel.desc S.2.2.1 S.2.2.2.π (CokernelCofork.condition S.2.2.2)
open Classical in
noncomputable abbrev JFFKFCokernelCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [HasCokernels C] (S : JFFKFCokernelOf C) : S.2.1 ⟶ S.2.2.2.pt := cokernel.π S.2.2.1 ≫ cokernel.desc S.2.2.1 S.2.2.2.π (CokernelCofork.condition S.2.2.2)
end ForkFactorizations
section SheafPostcomposition
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSHPEvaluationOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D A : JFCatSmallOf) (J : GrothendieckTopology D) (_ : {F : A ⥤ C // J.HasSheafCompose F}) (_ : Sheaf J A), D
abbrev JFSHPTransformationOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D A : JFCatSmallOf) (J : GrothendieckTopology D) (F G : {F : A ⥤ C // J.HasSheafCompose F}) (_ : F.1 ⟶ G.1) (_ : Sheaf J A), D
open Classical in
noncomputable abbrev JFSHPImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHPEvaluationOf C) : C := letI := S.2.2.2.1.2; ((sheafCompose S.2.2.1 S.2.2.2.1.1).obj S.2.2.2.2.1).obj.obj (Opposite.op S.2.2.2.2.2)
open Classical in
noncomputable abbrev JFSHPValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHPEvaluationOf C) : C := S.2.2.2.1.1.obj (S.2.2.2.2.1.obj.obj (Opposite.op S.2.2.2.2.2))
open Classical in
noncomputable abbrev JFSHPNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHPTransformationOf C) : S.2.2.2.1.1.obj (S.2.2.2.2.2.2.1.obj.obj (Opposite.op S.2.2.2.2.2.2.2)) ⟶ S.2.2.2.2.1.1.obj (S.2.2.2.2.2.2.1.obj.obj (Opposite.op S.2.2.2.2.2.2.2)) := letI := S.2.2.2.1.2; letI := S.2.2.2.2.1.2; ((sheafCompose_map S.2.2.1 S.2.2.2.2.2.1).app S.2.2.2.2.2.2.1).hom.app (Opposite.op S.2.2.2.2.2.2.2)
open Classical in
noncomputable abbrev JFSHPComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHPTransformationOf C) : S.2.2.2.1.1.obj (S.2.2.2.2.2.2.1.obj.obj (Opposite.op S.2.2.2.2.2.2.2)) ⟶ S.2.2.2.2.1.1.obj (S.2.2.2.2.2.2.1.obj.obj (Opposite.op S.2.2.2.2.2.2.2)) := S.2.2.2.2.2.1.app (S.2.2.2.2.2.2.1.obj.obj (Opposite.op S.2.2.2.2.2.2.2))
abbrev JFSHPSetupOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D A : JFCatSmallOf) (_ : GrothendieckTopology D), A ⥤ C
open Classical in
noncomputable abbrev JFSHPLimitsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHPSetupOf C) : Prop := Limits.PreservesLimitsOfSize.{0, 0} S.2.2.2
open Classical in
noncomputable abbrev JFSHPPreservesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHPSetupOf C) : Prop := S.2.2.1.HasSheafCompose S.2.2.2
end SheafPostcomposition
section RelativePullbacks
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFRPLPairOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : {F : C ⥤ D // F.Full ∧ F.Faithful}) (A B : C) (Y : D) (_ : {f : F.1.obj A ⟶ Y // F.1.relativelyRepresentable f}), {g : F.1.obj B ⟶ Y // F.1.relativelyRepresentable g}
abbrev JFRPLThreeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : {F : C ⥤ D // F.Full}) (A B E : C) (Y : D) (_ : {f : F.1.obj A ⟶ Y // F.1.relativelyRepresentable f}) (_ : F.1.obj B ⟶ Y), F.1.obj E ⟶ Y
open Classical in
noncomputable abbrev JFRPLObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPLPairOf C) : C := S.2.2.2.2.2.1.2.pullback S.2.2.2.2.2.2.1
open Classical in
noncomputable abbrev JFRPLFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPLPairOf C) : S.2.2.2.2.2.1.2.pullback S.2.2.2.2.2.2.1 ⟶ S.2.2.1 := letI := S.2.1.2.1; S.2.2.2.2.2.1.2.fst' S.2.2.2.2.2.2.1
open Classical in
noncomputable abbrev JFRPLSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPLPairOf C) : S.2.2.2.2.2.1.2.pullback S.2.2.2.2.2.2.1 ⟶ S.2.2.2.1 := S.2.2.2.2.2.1.2.snd S.2.2.2.2.2.2.1
open Classical in
noncomputable abbrev JFRPLSymmetryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPLPairOf C) : S.2.2.2.2.2.1.2.pullback S.2.2.2.2.2.2.1 ⟶ S.2.2.2.2.2.2.2.pullback S.2.2.2.2.2.1.1 := letI := S.2.1.2.1; letI := S.2.1.2.2; (S.2.2.2.2.2.1.2.symmetryIso S.2.2.2.2.2.2.2).hom
open Classical in
noncomputable abbrev JFRPLSwapFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPLPairOf C) : S.2.2.2.2.2.1.2.pullback S.2.2.2.2.2.2.1 ⟶ S.2.2.2.1 := letI := S.2.1.2.1; letI := S.2.1.2.2; (S.2.2.2.2.2.1.2.symmetryIso S.2.2.2.2.2.2.2).hom ≫ S.2.2.2.2.2.2.2.fst' S.2.2.2.2.2.1.1
open Classical in
noncomputable abbrev JFRPLSwapSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPLPairOf C) : S.2.2.2.2.2.1.2.pullback S.2.2.2.2.2.2.1 ⟶ S.2.2.1 := letI := S.2.1.2.1; letI := S.2.1.2.2; (S.2.2.2.2.2.1.2.symmetryIso S.2.2.2.2.2.2.2).hom ≫ S.2.2.2.2.2.2.2.snd S.2.2.2.2.2.1.1
open Classical in
noncomputable abbrev JFRPLTripleOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFRPLThreeOf C) : C := letI := S.2.1.2; S.2.2.2.2.2.2.1.2.pullback₃ S.2.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFRPLIteratedOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFRPLThreeOf C) : letI := S.2.1.2; S.2.2.2.2.2.2.1.2.pullback₃ S.2.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.2 ⟶ S.2.2.1 := letI := S.2.1.2; pullback.fst (S.2.2.2.2.2.2.1.2.fst' S.2.2.2.2.2.2.2.1) (S.2.2.2.2.2.2.1.2.fst' S.2.2.2.2.2.2.2.2) ≫ S.2.2.2.2.2.2.1.2.fst' S.2.2.2.2.2.2.2.1
open Classical in
noncomputable abbrev JFRPLTripleLegOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFRPLThreeOf C) : letI := S.2.1.2; S.2.2.2.2.2.2.1.2.pullback₃ S.2.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.2 ⟶ S.2.2.1 := letI := S.2.1.2; Functor.relativelyRepresentable.pullback₃.p₁ S.2.2.2.2.2.2.1.2 S.2.2.2.2.2.2.2.1 S.2.2.2.2.2.2.2.2
end RelativePullbacks
section KanFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFKFVLeftPointOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B : JFCatSmallOf) (_ : {L : A ⥤ B // ∀ F : A ⥤ C, L.HasLeftKanExtension F}) (_ : A ⥤ C), A
open Classical in
noncomputable abbrev JFKFVLeftChosenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVLeftPointOf C) : C := letI := S.2.2.1.2; (S.2.2.1.1.leftKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2)
open Classical in
noncomputable abbrev JFKFVLeftValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVLeftPointOf C) : C := letI := S.2.2.1.2; (S.2.2.1.1.lan.obj S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2)
open Classical in
noncomputable abbrev JFKFVLeftComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVLeftPointOf C) : letI := S.2.2.1.2; S.2.2.2.1.obj S.2.2.2.2 ⟶ (S.2.2.1.1.leftKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2) := letI := S.2.2.1.2; (S.2.2.1.1.leftKanExtensionUnit S.2.2.2.1).app S.2.2.2.2
open Classical in
noncomputable abbrev JFKFVLeftFamilyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVLeftPointOf C) : letI := S.2.2.1.2; S.2.2.2.1.obj S.2.2.2.2 ⟶ (S.2.2.1.1.leftKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2) := letI := S.2.2.1.2; (S.2.2.1.1.lanUnit.app S.2.2.2.1).app S.2.2.2.2
open Classical in
noncomputable abbrev JFKFVLeftAdjunctionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVLeftPointOf C) : letI := S.2.2.1.2; S.2.2.2.1.obj S.2.2.2.2 ⟶ (S.2.2.1.1.leftKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2) := letI := S.2.2.1.2; ((S.2.2.1.1.lanAdjunction C).unit.app S.2.2.2.1).app S.2.2.2.2
abbrev JFKFVRightPointOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B : JFCatSmallOf) (_ : {L : A ⥤ B // ∀ F : A ⥤ C, L.HasRightKanExtension F}) (_ : A ⥤ C), A
open Classical in
noncomputable abbrev JFKFVRightChosenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVRightPointOf C) : C := letI := S.2.2.1.2; (S.2.2.1.1.rightKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2)
open Classical in
noncomputable abbrev JFKFVRightValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVRightPointOf C) : C := letI := S.2.2.1.2; (S.2.2.1.1.ran.obj S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2)
open Classical in
noncomputable abbrev JFKFVRightComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVRightPointOf C) : letI := S.2.2.1.2; (S.2.2.1.1.rightKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2) ⟶ S.2.2.2.1.obj S.2.2.2.2 := letI := S.2.2.1.2; (S.2.2.1.1.rightKanExtensionCounit S.2.2.2.1).app S.2.2.2.2
open Classical in
noncomputable abbrev JFKFVRightFamilyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVRightPointOf C) : letI := S.2.2.1.2; (S.2.2.1.1.rightKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2) ⟶ S.2.2.2.1.obj S.2.2.2.2 := letI := S.2.2.1.2; (S.2.2.1.1.ranCounit.app S.2.2.2.1).app S.2.2.2.2
open Classical in
noncomputable abbrev JFKFVRightAdjunctionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKFVRightPointOf C) : letI := S.2.2.1.2; (S.2.2.1.1.rightKanExtension S.2.2.2.1).obj (S.2.2.1.1.obj S.2.2.2.2) ⟶ S.2.2.2.1.obj S.2.2.2.2 := letI := S.2.2.1.2; ((S.2.2.1.1.ranAdjunction C).counit.app S.2.2.2.1).app S.2.2.2.2
end KanFunctorValues
section CartesianComparisons
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCPCPullbackOf (C : Type) [Leanify.Types.SmallCategory C] := {A : Square C // IsPullback A.f₁₂ A.f₁₃ A.f₂₄ A.f₃₄}
open Classical in
noncomputable abbrev JFCPCPullbackLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCPCPullbackOf C) : S.1.X₁ ⟶ S.1.X₂ := S.2.cone.fst
open Classical in
noncomputable abbrev JFCPCPullbackEdgeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCPCPullbackOf C) : S.1.X₁ ⟶ S.1.X₂ := S.1.f₁₂
open Classical in
noncomputable abbrev JFCPCPullbackIdentificationOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFCPCPullbackOf C) : S.1.X₁ ⟶ pullback S.1.f₂₄ S.1.f₃₄ := S.2.isoPullback.hom
open Classical in
noncomputable abbrev JFCPCPullbackMapOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFCPCPullbackOf C) : S.1.X₁ ⟶ pullback S.1.f₂₄ S.1.f₃₄ := pullback.lift S.1.f₁₂ S.1.f₁₃ S.1.fac
abbrev JFCPCPushoutOf (C : Type) [Leanify.Types.SmallCategory C] := {A : Square C // IsPushout A.f₁₂ A.f₁₃ A.f₂₄ A.f₃₄}
open Classical in
noncomputable abbrev JFCPCPushoutLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCPCPushoutOf C) : S.1.X₂ ⟶ S.1.X₄ := S.2.cocone.inl
open Classical in
noncomputable abbrev JFCPCPushoutEdgeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCPCPushoutOf C) : S.1.X₂ ⟶ S.1.X₄ := S.1.f₂₄
open Classical in
noncomputable abbrev JFCPCPushoutIdentificationOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPushouts C] (S : JFCPCPushoutOf C) : pushout S.1.f₁₂ S.1.f₁₃ ⟶ S.1.X₄ := S.2.isoPushout.inv
open Classical in
noncomputable abbrev JFCPCPushoutMapOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPushouts C] (S : JFCPCPushoutOf C) : pushout S.1.f₁₂ S.1.f₁₃ ⟶ S.1.X₄ := pushout.desc S.1.f₂₄ S.1.f₃₄ S.1.fac
end CartesianComparisons
section TensorImages
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
abbrev JFTIMPairOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ (D : JFCatSmallOf) (_ : MonoidalCategory D) (_ : D ⥤ C) (_ : D), D
abbrev JFTIMTripleOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ (D : JFCatSmallOf) (_ : MonoidalCategory D) (_ : D ⥤ C) (_ _ : D), D
open Classical in
noncomputable abbrev JFTIMBeforeOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMPairOf C) : C := letI := S.2.1; let F := S.2.2.1; ((curriedTensorPre F).obj S.2.2.2.1).obj S.2.2.2.2
open Classical in
noncomputable abbrev JFTIMBeforeValueOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMPairOf C) : C := letI := S.2.1; let F := S.2.2.1; ((curriedTensorPreFunctor.obj F).obj S.2.2.2.1).obj S.2.2.2.2
open Classical in
noncomputable abbrev JFTIMAfterOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMPairOf C) : C := letI := S.2.1; let F := S.2.2.1; ((curriedTensorPost F).obj S.2.2.2.1).obj S.2.2.2.2
open Classical in
noncomputable abbrev JFTIMAfterValueOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMPairOf C) : C := letI := S.2.1; let F := S.2.2.1; ((curriedTensorPostFunctor.obj F).obj S.2.2.2.1).obj S.2.2.2.2
open Classical in
noncomputable abbrev JFTIMLeftImagesOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : C := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((curriedTensorPrePre F).obj X).obj Y).obj Z
open Classical in
noncomputable abbrev JFTIMLeftMixedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : C := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((curriedTensorPostPre F).obj X).obj Y).obj Z
open Classical in
noncomputable abbrev JFTIMLeftImageOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : C := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((curriedTensorPostPost F).obj X).obj Y).obj Z
open Classical in
noncomputable abbrev JFTIMRightImagesOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : C := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((curriedTensorPrePre' F).obj X).obj Y).obj Z
open Classical in
noncomputable abbrev JFTIMRightMixedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : C := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((curriedTensorPrePost F).obj X).obj Y).obj Z
open Classical in
noncomputable abbrev JFTIMRightImageOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : C := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((curriedTensorPostPost' F).obj X).obj Y).obj Z
open Classical in
noncomputable abbrev JFTIMLaxImagesOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : JFTIMLeftImagesOf S ⟶ JFTIMRightImagesOf S := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((Functor.LaxMonoidal.ofBifunctor.secondMap₁ F).app X).app Y).app Z
open Classical in
noncomputable abbrev JFTIMOplaxImagesOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : JFTIMLeftImagesOf S ⟶ JFTIMRightImagesOf S := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((Functor.OplaxMonoidal.ofBifunctor.firstMap₃ F).app X).app Y).app Z
open Classical in
noncomputable abbrev JFTIMLaxImageOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : JFTIMLeftImageOf S ⟶ JFTIMRightImageOf S := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((Functor.LaxMonoidal.ofBifunctor.firstMap₃ F).app X).app Y).app Z
open Classical in
noncomputable abbrev JFTIMOplaxImageOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTIMTripleOf C) : JFTIMLeftImageOf S ⟶ JFTIMRightImageOf S := letI := S.2.1; let F := S.2.2.1; let X := S.2.2.2.1; let Y := S.2.2.2.2.1; let Z := S.2.2.2.2.2; (((Functor.OplaxMonoidal.ofBifunctor.secondMap₁ F).app X).app Y).app Z
end TensorImages
section OppositeLegs
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOPLConeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C) (_ : Cone F), J
open Classical in
noncomputable abbrev JFOPLConeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLConeOf C) : S.2.2.1.pt ⟶ S.2.1.obj S.2.2.2 := S.2.2.1.π.app S.2.2.2
open Classical in
noncomputable abbrev JFOPLConeDualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLConeOf C) : S.2.2.1.pt ⟶ S.2.1.obj S.2.2.2 := ((Cone.op S.2.2.1).ι.app (Opposite.op S.2.2.2)).unop
open Classical in
noncomputable abbrev JFOPLConeComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLConeOf C) : S.2.2.1.pt ⟶ S.2.1.obj S.2.2.2 := ((NatTrans.op S.2.2.1.π).app (Opposite.op S.2.2.2)).unop
open Classical in
noncomputable abbrev JFOPLConeRestoredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLConeOf C) : S.2.2.1.pt ⟶ S.2.1.obj S.2.2.2 := (Cocone.unop (Cone.op S.2.2.1)).π.app S.2.2.2
abbrev JFOPLCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C) (_ : Cocone F), J
open Classical in
noncomputable abbrev JFOPLCoconeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLCoconeOf C) : S.2.1.obj S.2.2.2 ⟶ S.2.2.1.pt := S.2.2.1.ι.app S.2.2.2
open Classical in
noncomputable abbrev JFOPLCoconeDualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLCoconeOf C) : S.2.1.obj S.2.2.2 ⟶ S.2.2.1.pt := ((Cocone.op S.2.2.1).π.app (Opposite.op S.2.2.2)).unop
open Classical in
noncomputable abbrev JFOPLCoconeComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLCoconeOf C) : S.2.1.obj S.2.2.2 ⟶ S.2.2.1.pt := ((NatTrans.op S.2.2.1.ι).app (Opposite.op S.2.2.2)).unop
open Classical in
noncomputable abbrev JFOPLCoconeRestoredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOPLCoconeOf C) : S.2.1.obj S.2.2.2 ⟶ S.2.2.1.pt := (Cone.unop (Cocone.op S.2.2.1)).ι.app S.2.2.2
end OppositeLegs
section LocalizationCriteria
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFLCRFunctorOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : UFunctorOf C D := S.2.2.functor
open Classical in
noncomputable abbrev JFLCRSourceOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : UFunctorOf C D := ((LocalizerMorphism.id S.1).comp S.2.2).functor
open Classical in
noncomputable abbrev JFLCRTargetOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : UFunctorOf C D := (S.2.2.comp (LocalizerMorphism.id S.2.1)).functor
open Classical in
noncomputable abbrev JFLCRIsEquivalenceOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : Prop := S.2.2.IsLocalizedEquivalence
open Classical in
noncomputable abbrev JFLCRDualEquivalenceOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : Prop := S.2.2.op.IsLocalizedEquivalence
open Classical in
noncomputable abbrev JFLCREquivalenceOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : Prop := (S.2.2.localizedFunctor S.1.Q S.2.1.Q).IsEquivalence
open Classical in
noncomputable abbrev JFLCRIsFaithfulOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : Prop := S.2.2.IsLocalizedFullyFaithful
open Classical in
noncomputable abbrev JFLCRDualFaithfulOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : Prop := S.2.2.op.IsLocalizedFullyFaithful
open Classical in
noncomputable abbrev JFLCRFaithfulOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPDnLocalizerOf C D) : Prop := Nonempty (S.2.2.localizedFunctor S.1.Q S.2.1.Q).FullyFaithful
end LocalizationCriteria
section RepresentingObjects
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFREPzRepSetOf (C : Type) [Leanify.Types.SmallCategory C] := Cᵒᵖ ⥤ Type
open Classical in
noncomputable abbrev JFREPzRepFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpRepresentableByOf C) : JFREPzRepSetOf C := S.1
open Classical in
noncomputable abbrev JFREPzRepExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFREPzRepSetOf C) : Prop := S.IsRepresentable
open Classical in
noncomputable abbrev JFREPzRepObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpRepresentableByOf C) : C := letI := S.2.2.isRepresentable; S.1.reprX
open Classical in
noncomputable abbrev JFREPzRepComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpRepresentableByOf C) : letI := S.2.2.isRepresentable; S.2.1 ⟶ S.1.reprX := letI := S.2.2.isRepresentable; S.2.2.isoReprX.hom
abbrev JFREPzCorepSetOf (C : Type) [Leanify.Types.SmallCategory C] := C ⥤ Type
open Classical in
noncomputable abbrev JFREPzCorepFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpCorepresentableByOf C) : JFREPzCorepSetOf C := S.1
open Classical in
noncomputable abbrev JFREPzCorepExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFREPzCorepSetOf C) : Prop := S.IsCorepresentable
open Classical in
noncomputable abbrev JFREPzCorepObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpCorepresentableByOf C) : C := letI := S.2.2.isCorepresentable; S.1.coreprX
open Classical in
noncomputable abbrev JFREPzCorepComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCpCorepresentableByOf C) : letI := S.2.2.isCorepresentable; S.2.1 ⟶ S.1.coreprX := letI := S.2.2.isCorepresentable; S.2.2.isoCoreprX.hom
end RepresentingObjects
section IndexedFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIVFFamilyOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (I : Type) (A : I → JFCatSmallOf) (_ : ∀ i, A i ⥤ C) (_ : ∀ i, A i), I
open Classical in
noncomputable abbrev JFIVFFamilyValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFFamilyOf C) : C := (Functor.pi (C := fun i => S.2.1 i) (D := fun _ => C) S.2.2.1).obj S.2.2.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFIVFFamilyEntryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFFamilyOf C) : C := (S.2.2.1 S.2.2.2.2).obj (S.2.2.2.1 S.2.2.2.2)
abbrev JFIVFTransOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (I : Type) (A : I → JFCatSmallOf) (F G : ∀ i, A i ⥤ C) (_ : ∀ i, F i ⟶ G i) (_ : ∀ i, A i), I
open Classical in
noncomputable abbrev JFIVFTransValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFTransOf C) : (S.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) ⟶ (S.2.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) := (NatTrans.pi (C := fun i => S.2.1 i) (D := fun _ => C) (F := S.2.2.1) (G := S.2.2.2.1) S.2.2.2.2.1).app S.2.2.2.2.2.1 S.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFIVFTransEntryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFTransOf C) : (S.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) ⟶ (S.2.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) := (S.2.2.2.2.1 S.2.2.2.2.2.2).app (S.2.2.2.2.2.1 S.2.2.2.2.2.2)
abbrev JFIVFIsoOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (I : Type) (A : I → JFCatSmallOf) (F G : ∀ i, A i ⥤ C) (_ : ∀ i, F i ≅ G i) (_ : ∀ i, A i), I
open Classical in
noncomputable abbrev JFIVFIsoValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFIsoOf C) : (S.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) ⟶ (S.2.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) := (NatIso.pi (C := fun i => S.2.1 i) (D := fun _ => C) (F := S.2.2.1) (G := S.2.2.2.1) S.2.2.2.2.1).hom.app S.2.2.2.2.2.1 S.2.2.2.2.2.2
open Classical in
noncomputable abbrev JFIVFIsoEntryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFIsoOf C) : (S.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) ⟶ (S.2.2.2.1 S.2.2.2.2.2.2).obj (S.2.2.2.2.2.1 S.2.2.2.2.2.2) := (S.2.2.2.2.1 S.2.2.2.2.2.2).hom.app (S.2.2.2.2.2.1 S.2.2.2.2.2.2)
abbrev JFIVFEquivalentOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (I : Type) (A : I → JFCatSmallOf) (_ : ∀ i, A i ≌ C) (_ : ∀ i, A i), I
open Classical in
noncomputable abbrev JFIVFEquivalentValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFEquivalentOf C) : C := (Equivalence.pi (C := fun i => S.2.1 i) (D := fun _ => C) S.2.2.1).functor.obj S.2.2.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFIVFEquivalentEntryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIVFEquivalentOf C) : C := (S.2.2.1 S.2.2.2.2).functor.obj (S.2.2.2.1 S.2.2.2.2)
end IndexedFunctorValues
section PointwiseClasses
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPWCDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : J ⥤ C) (_ : F ⟶ G), J
open Classical in
noncomputable abbrev JFPWCDiagramInOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFPWCDiagramOf C) : Prop := (UMorphismPropertyOf W).functorCategory S.1 S.2.2.2.1
open Classical in
noncomputable abbrev JFPWCDiagramSelectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPWCDiagramOf C) : S.2.1.obj S.2.2.2.2 ⟶ S.2.2.1.obj S.2.2.2.2 := S.2.2.2.1.app S.2.2.2.2
abbrev JFPWCSquareOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A B : Arrow C), A ⟶ B
open Classical in
noncomputable abbrev JFPWCSquareInOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFPWCSquareOf C) : Prop := (UMorphismPropertyOf W).arrow S.2.2
open Classical in
noncomputable abbrev JFPWCSquareLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPWCSquareOf C) : S.1.left ⟶ S.2.1.left := S.2.2.left
open Classical in
noncomputable abbrev JFPWCSquareRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPWCSquareOf C) : S.1.right ⟶ S.2.1.right := S.2.2.right
abbrev JFPWCFamilyOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (I : Type) (A B : I → C) (_ : ∀ i, A i ⟶ B i), I
open Classical in
noncomputable abbrev JFPWCFamilyInOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFPWCFamilyOf C) : Prop := MorphismProperty.pi (C := fun _ : S.1 => C) (fun _ => (UMorphismPropertyOf W)) (X := S.2.1) (Y := S.2.2.1) S.2.2.2.1
open Classical in
noncomputable abbrev JFPWCFamilySelectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPWCFamilyOf C) : S.2.1 S.2.2.2.2 ⟶ S.2.2.1 S.2.2.2.2 := S.2.2.2.1 S.2.2.2.2
abbrev JFPWCPairOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X Y : C × C), X ⟶ Y
open Classical in
noncomputable abbrev JFPWCPairInOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFPWCPairOf C) : Prop := (UMorphismPropertyOf W).prod (UMorphismPropertyOf W) S.2.2
open Classical in
noncomputable abbrev JFPWCPairFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPWCPairOf C) : S.1.1 ⟶ S.2.1.1 := S.2.2.1
open Classical in
noncomputable abbrev JFPWCPairSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPWCPairOf C) : S.1.2 ⟶ S.2.1.2 := S.2.2.2
end PointwiseClasses
section PresheafFibers
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPFRPointOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (J : GrothendieckTopology D) (p : GrothendieckTopology.Point.{0} J) (_ : Dᵒᵖ ⥤ C) (X : D), p.fiber.obj X
abbrev JFPFRSheafOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (J : GrothendieckTopology D) (_ : GrothendieckTopology.Point.{0} J), Sheaf J C
open Classical in
noncomputable abbrev JFPFRLegOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFPFRPointOf C) : S.2.2.2.1.obj (Opposite.op S.2.2.2.2.1) ⟶ S.2.2.1.presheafFiber.obj S.2.2.2.1 := S.2.2.1.toPresheafFiber S.2.2.2.2.1 S.2.2.2.2.2 S.2.2.2.1
open Classical in
noncomputable abbrev JFPFRNatOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFPFRPointOf C) : S.2.2.2.1.obj (Opposite.op S.2.2.2.2.1) ⟶ S.2.2.1.presheafFiber.obj S.2.2.2.1 := (S.2.2.1.toPresheafFiberNatTrans S.2.2.2.2.1 S.2.2.2.2.2).app S.2.2.2.1
open Classical in
noncomputable abbrev JFPFRCoconeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFPFRPointOf C) : S.2.2.2.1.obj (Opposite.op S.2.2.2.2.1) ⟶ S.2.2.1.presheafFiber.obj S.2.2.2.1 := (S.2.2.1.presheafFiberCocone S.2.2.2.1).ι.app (Opposite.op (S.2.2.1.fiber.elementsMk S.2.2.2.2.1 S.2.2.2.2.2))
open Classical in
noncomputable abbrev JFPFRSheafFiberOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFPFRSheafOf C) : C := S.2.2.1.sheafFiber.obj S.2.2.2
open Classical in
noncomputable abbrev JFPFRFiberOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFPFRSheafOf C) : C := S.2.2.1.presheafFiber.obj S.2.2.2.obj
open Classical in
noncomputable abbrev JFPFRInverseOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFPFRSheafOf C) : S.2.2.1.sheafFiber.obj S.2.2.2 ⟶ S.2.2.1.presheafFiber.obj S.2.2.2.obj := (S.2.2.1.sheafToPresheafCompPresheafFiberIso (A := C)).inv.app S.2.2.2
open Classical in
noncomputable abbrev JFPFRComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFPFRSheafOf C) : S.2.2.1.presheafFiber.obj S.2.2.2.obj ⟶ S.2.2.1.sheafFiber.obj S.2.2.2 := (S.2.2.1.sheafToPresheafCompPresheafFiberIso (A := C)).hom.app S.2.2.2
end PresheafFibers
section MappedFibers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMFPMap (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  J : GrothendieckTopology D
  K : GrothendieckTopology E
  point : GrothendieckTopology.Point.{0} J
  F : D ⥤ E
  cocontinuous : F.IsCocontinuous J K
  X : D
  x : point.fiber.obj X
  P : Eᵒᵖ ⥤ C
abbrev JFMFPDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFMFPMap C
open Classical in
noncomputable abbrev JFMFPLegOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFMFPDataOf C) : letI := S.cocontinuous; S.P.obj (Opposite.op (S.F.obj S.X)) ⟶ (S.point.map S.F S.K).presheafFiber.obj S.P := letI := S.cocontinuous; S.point.toPresheafFiberMap S.F S.K S.P S.X S.x
open Classical in
noncomputable abbrev JFMFPCoconeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFMFPDataOf C) : letI := S.cocontinuous; S.P.obj (Opposite.op (S.F.obj S.X)) ⟶ (S.point.map S.F S.K).presheafFiber.obj S.P := letI := S.cocontinuous; (S.point.presheafFiberMapCocone S.F S.K S.P).ι.app (Opposite.op (S.point.fiber.elementsMk S.X S.x))
open Classical in
noncomputable abbrev JFMFPCompareOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFMFPDataOf C) : letI := S.cocontinuous; (S.point.map S.F S.K).presheafFiber.obj S.P ⟶ S.point.presheafFiber.obj (S.F.op ⋙ S.P) := letI := S.cocontinuous; (S.point.presheafFiberMapObjIso S.F S.K S.P).hom
open Classical in
noncomputable abbrev JFMFPNatOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFMFPDataOf C) : letI := S.cocontinuous; (S.point.map S.F S.K).presheafFiber.obj S.P ⟶ S.point.presheafFiber.obj (S.F.op ⋙ S.P) := letI := S.cocontinuous; (S.point.presheafFiberMapIso S.F S.K C).hom.app S.P
open Classical in
noncomputable abbrev JFMFPTransportOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFMFPDataOf C) : letI := S.cocontinuous; S.P.obj (Opposite.op (S.F.obj S.X)) ⟶ S.point.presheafFiber.obj (S.F.op ⋙ S.P) := letI := S.cocontinuous; S.point.toPresheafFiberMap S.F S.K S.P S.X S.x ≫ (S.point.presheafFiberMapObjIso S.F S.K S.P).hom
open Classical in
noncomputable abbrev JFMFPRestrictedOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasColimits C] (S : JFMFPDataOf C) : letI := S.cocontinuous; S.P.obj (Opposite.op (S.F.obj S.X)) ⟶ S.point.presheafFiber.obj (S.F.op ⋙ S.P) := letI := S.cocontinuous; S.point.toPresheafFiber S.X S.x (S.F.op ⋙ S.P)
end MappedFibers
section GradedBifunctors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGBFDiagram (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  I : Type
  J : Type
  K : Type
  p : I × J → K
  F : A ⥤ B ⥤ C
  X : GradedObject I A
  Y : GradedObject J B
  i : I
  j : J
structure JFGBFMaps (C : Type) [Leanify.Types.SmallCategory C] extends JFGBFDiagram C where
  T : C
  legs : ∀ i' j', p (i',j') = p (i,j) → ((F.obj (X i')).obj (Y j') ⟶ T)
abbrev JFGBFInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGBFDiagram C
abbrev JFGBFCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := JFGBFMaps C
open GradedObject
open Classical in
noncomputable abbrev JFGBFValueOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFInputOf C) : C := mapBifunctorMapObj S.F S.p S.X S.Y (S.p (S.i,S.j))
open Classical in
noncomputable abbrev JFGBFRegroupOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFInputOf C) : C := (((mapBifunctor S.F S.I S.J).obj S.X).obj S.Y).mapObj S.p (S.p (S.i,S.j))
open Classical in
noncomputable abbrev JFGBFImageOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFInputOf C) : C := ((mapBifunctorMap S.F S.p).obj S.X).obj S.Y (S.p (S.i,S.j))
open Classical in
noncomputable abbrev JFGBFLegOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFInputOf C) : (S.F.obj (S.X S.i)).obj (S.Y S.j) ⟶ mapBifunctorMapObj S.F S.p S.X S.Y (S.p (S.i,S.j)) := ιMapBifunctorMapObj S.F S.p S.X S.Y S.i S.j (S.p (S.i,S.j)) rfl
open Classical in
noncomputable abbrev JFGBFInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFInputOf C) : (S.F.obj (S.X S.i)).obj (S.Y S.j) ⟶ mapBifunctorMapObj S.F S.p S.X S.Y (S.p (S.i,S.j)) := (((mapBifunctor S.F S.I S.J).obj S.X).obj S.Y).ιMapObj S.p (S.i,S.j) (S.p (S.i,S.j)) rfl
open Classical in
noncomputable abbrev JFGBFDescOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFCoconeOf C) : mapBifunctorMapObj S.F S.p S.X S.Y (S.p (S.i,S.j)) ⟶ S.T := mapBifunctorMapObjDesc (F := S.F) (p := S.p) (X := S.X) (Y := S.Y) (k := (S.p (S.i,S.j))) S.legs
open Classical in
noncomputable abbrev JFGBFDescendOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFCoconeOf C) : mapBifunctorMapObj S.F S.p S.X S.Y (S.p (S.i,S.j)) ⟶ S.T := GradedObject.descMapObj (((mapBifunctor S.F S.I S.J).obj S.X).obj S.Y) S.p (j := (S.p (S.i,S.j))) (fun ij h => S.legs ij.1 ij.2 h)
open Classical in
noncomputable abbrev JFGBFRestrictOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFCoconeOf C) : (S.F.obj (S.X S.i)).obj (S.Y S.j) ⟶ S.T := ιMapBifunctorMapObj S.F S.p S.X S.Y S.i S.j (S.p (S.i,S.j)) rfl ≫ mapBifunctorMapObjDesc (F := S.F) (p := S.p) (X := S.X) (Y := S.Y) (k := (S.p (S.i,S.j))) S.legs
open Classical in
noncomputable abbrev JFGBFEntryOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGBFCoconeOf C) : (S.F.obj (S.X S.i)).obj (S.Y S.j) ⟶ S.T := S.legs S.i S.j rfl
end GradedBifunctors
section GradedTrifunctors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGTFDiagram (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  D : JFCatSmallOf
  I : Type
  J : Type
  K : Type
  T : Type
  p : I × J × K → T
  F : A ⥤ B ⥤ D ⥤ C
  X : GradedObject I A
  Y : GradedObject J B
  Z : GradedObject K D
  i : I
  j : J
  k : K
structure JFGTFMaps (C : Type) [Leanify.Types.SmallCategory C] extends JFGTFDiagram C where
  U : GradedObject I A
  V : GradedObject J B
  W : GradedObject K D
  f : X ⟶ U
  g : Y ⟶ V
  h : Z ⟶ W
abbrev JFGTFInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGTFDiagram C
abbrev JFGTFArrowOf (C : Type) [Leanify.Types.SmallCategory C] := JFGTFMaps C
open GradedObject
open Classical in
noncomputable abbrev JFGTFValueOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFInputOf C) : C := mapTrifunctorMapObj S.F S.p S.X S.Y S.Z (S.p (S.i,S.j,S.k))
open Classical in
noncomputable abbrev JFGTFRegroupOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFInputOf C) : C := ((((mapTrifunctor S.F S.I S.J S.K).obj S.X).obj S.Y).obj S.Z).mapObj S.p (S.p (S.i,S.j,S.k))
open Classical in
noncomputable abbrev JFGTFComponentOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFInputOf C) : C := (((mapTrifunctorMap S.F S.p).obj S.X).obj S.Y).obj S.Z (S.p (S.i,S.j,S.k))
open Classical in
noncomputable abbrev JFGTFPartialOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFInputOf C) : C := ((mapTrifunctorMapFunctorObj S.F S.p S.X).obj S.Y).obj S.Z (S.p (S.i,S.j,S.k))
open Classical in
noncomputable abbrev JFGTFLegOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFInputOf C) : ((S.F.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k) ⟶ mapTrifunctorMapObj S.F S.p S.X S.Y S.Z (S.p (S.i,S.j,S.k)) := ιMapTrifunctorMapObj S.F S.p S.X S.Y S.Z S.i S.j S.k (S.p (S.i,S.j,S.k)) rfl
open Classical in
noncomputable abbrev JFGTFInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFInputOf C) : ((S.F.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k) ⟶ mapTrifunctorMapObj S.F S.p S.X S.Y S.Z (S.p (S.i,S.j,S.k)) := ((((mapTrifunctor S.F S.I S.J S.K).obj S.X).obj S.Y).obj S.Z).ιMapObj S.p (S.i,S.j,S.k) (S.p (S.i,S.j,S.k)) rfl
open Classical in
noncomputable abbrev JFGTFMapOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFArrowOf C) : mapTrifunctorMapObj S.F S.p S.X S.Y S.Z (S.p (S.i,S.j,S.k)) ⟶ mapTrifunctorMapObj S.F S.p S.U S.V S.W (S.p (S.i,S.j,S.k)) := mapTrifunctorMapMap S.F S.p S.f S.g S.h (S.p (S.i,S.j,S.k))
open Classical in
noncomputable abbrev JFGTFCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFArrowOf C) : ((S.F.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k) ⟶ mapTrifunctorMapObj S.F S.p S.U S.V S.W (S.p (S.i,S.j,S.k)) := ιMapTrifunctorMapObj S.F S.p S.X S.Y S.Z S.i S.j S.k (S.p (S.i,S.j,S.k)) rfl ≫ mapTrifunctorMapMap S.F S.p S.f S.g S.h (S.p (S.i,S.j,S.k))
open Classical in
noncomputable abbrev JFGTFImageOf {C : Type} [Leanify.Types.SmallCategory C] [HasCoproductsOf C] (S : JFGTFArrowOf C) : ((S.F.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k) ⟶ mapTrifunctorMapObj S.F S.p S.U S.V S.W (S.p (S.i,S.j,S.k)) := ((S.F.map (S.f S.i)).app (S.Y S.j)).app (S.Z S.k) ≫ ((S.F.obj (S.U S.i)).map (S.g S.j)).app (S.Z S.k) ≫ ((S.F.obj (S.U S.i)).obj (S.V S.j)).map (S.h S.k) ≫ ιMapTrifunctorMapObj S.F S.p S.U S.V S.W S.i S.j S.k (S.p (S.i,S.j,S.k)) rfl
end GradedTrifunctors
section MonoidalCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFMCAPairOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ (D : JFCatSmallOf) (m : MonoidalCategory D) (E : C ≌ D), letI := m; E.functor.Monoidal × E.inverse.Monoidal
abbrev JFMCAForwardOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ (D : JFCatSmallOf) (m : MonoidalCategory D) (E : C ≌ D), letI := m; E.functor.Monoidal
abbrev JFMCALeftOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ (D : JFCatSmallOf) (m : MonoidalCategory D) (F : C ⥤ D) (G : D ⥤ C) (_ : F ⊣ G), letI := m; F.OplaxMonoidal
abbrev JFMCARightOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ (D : JFCatSmallOf) (m : MonoidalCategory D) (F : C ⥤ D) (G : D ⥤ C) (_ : F ⊣ G), letI := m; F.OplaxMonoidal × G.LaxMonoidal
open Classical in
noncomputable abbrev JFMCAEquivalenceOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMCAPairOf C) : Prop := letI := S.2.1; letI := S.2.2.2.1; letI := S.2.2.2.2; S.2.2.1.IsMonoidal
open Classical in
noncomputable abbrev JFMCAAdjunctionOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMCAPairOf C) : Prop := letI := S.2.1; letI := S.2.2.2.1; letI := S.2.2.2.2; S.2.2.1.toAdjunction.IsMonoidal
open Classical in
noncomputable abbrev JFMCAInverseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMCAForwardOf C) : JFMCAPairOf C := letI := S.2.1; letI := S.2.2.2; ⟨S.1,S.2.1,S.2.2.1,S.2.2.2,S.2.2.1.inverseMonoidal⟩
open Classical in
noncomputable abbrev JFMCAAgreementOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMCARightOf C) : Prop := letI := S.2.1; letI := S.2.2.2.2.2.1; letI := S.2.2.2.2.2.2; S.2.2.2.2.1.IsMonoidal
open Classical in
noncomputable abbrev JFMCAInducedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMCALeftOf C) : JFMCARightOf C := letI := S.2.1; letI := S.2.2.2.2.2; ⟨S.1,S.2.1,S.2.2.1,S.2.2.2.1,S.2.2.2.2.1,S.2.2.2.2.2,S.2.2.2.2.1.rightAdjointLaxMonoidal⟩
end MonoidalCompatibility
section SheafificationTests
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPSTProblem (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  A : JFCatSmallOf
  J : GrothendieckTopology D
  F : A ⥤ C
  left : HasWeakSheafify J A
  right : HasWeakSheafify J C
  P : Dᵒᵖ ⥤ A
  X : D
abbrev JFPSTDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFPSTProblem C
abbrev JFPSTCompatibleOf (C : Type) [Leanify.Types.SmallCategory C] := {S : JFPSTProblem C // S.J.PreservesSheafification S.F}
open Classical in
noncomputable abbrev JFPSTPreservesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSTDataOf C) : Prop := S.J.PreservesSheafification S.F
open Classical in
noncomputable abbrev JFPSTCompareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSTDataOf C) : letI := S.left; letI := S.right; ((presheafToSheaf S.J C).obj (S.P ⋙ S.F)).obj.obj (Opposite.op S.X) ⟶ ((Sheaf.composeAndSheafify S.J S.F).obj ((presheafToSheaf S.J S.A).obj S.P)).obj.obj (Opposite.op S.X) := letI := S.left; letI := S.right; ((toPresheafToSheafCompComposeAndSheafify S.J S.F).app S.P).hom.app (Opposite.op S.X)
open Classical in
noncomputable abbrev JFPSTUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSTDataOf C) : letI := S.left; letI := S.right; ((presheafToSheaf S.J C).obj (S.P ⋙ S.F)).obj.obj (Opposite.op S.X) ⟶ ((Sheaf.composeAndSheafify S.J S.F).obj ((presheafToSheaf S.J S.A).obj S.P)).obj.obj (Opposite.op S.X) := letI := S.left; letI := S.right; ((presheafToSheaf S.J C).map (Functor.whiskerRight ((sheafificationAdjunction S.J S.A).unit.app S.P) S.F)).hom.app (Opposite.op S.X)
open Classical in
noncomputable abbrev JFPSTTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSTDataOf C) : C := letI := S.left; letI := S.right; ((Sheaf.composeAndSheafify S.J S.F).obj ((presheafToSheaf S.J S.A).obj S.P)).obj.obj (Opposite.op S.X)
open Classical in
noncomputable abbrev JFPSTForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSTCompatibleOf C) : letI := S.2; let S := S.1; letI := S.left; letI := S.right; ((presheafToSheaf S.J C).obj (S.P ⋙ S.F)).obj.obj (Opposite.op S.X) ⟶ ((Sheaf.composeAndSheafify S.J S.F).obj ((presheafToSheaf S.J S.A).obj S.P)).obj.obj (Opposite.op S.X) := letI := S.2; let S := S.1; letI := S.left; letI := S.right; ((presheafToSheafCompComposeAndSheafifyIso S.J S.F).inv.app S.P).hom.app (Opposite.op S.X)
open Classical in
noncomputable abbrev JFPSTInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSTCompatibleOf C) : letI := S.2; let S := S.1; letI := S.left; letI := S.right; ((Sheaf.composeAndSheafify S.J S.F).obj ((presheafToSheaf S.J S.A).obj S.P)).obj.obj (Opposite.op S.X) ⟶ ((presheafToSheaf S.J C).obj (S.P ⋙ S.F)).obj.obj (Opposite.op S.X) := letI := S.2; let S := S.1; letI := S.left; letI := S.right; ((presheafToSheafCompComposeAndSheafifyIso S.J S.F).hom.app S.P).hom.app (Opposite.op S.X)
end SheafificationTests
section CartesianLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFCLBase (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  p : C ⥤ D
  X : D
  Y : D
  f : X ⟶ Y
  A : C
  B : C
  u : A ⟶ B
abbrev JFFCLCandidateOf (C : Type) [Leanify.Types.SmallCategory C] := JFFCLBase C
open Classical in
noncomputable abbrev JFFCLLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCandidateOf C) : Prop := S.p.IsHomLift S.f S.u
open Classical in
noncomputable abbrev JFFCLCartesianOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCandidateOf C) : Prop := S.p.IsCartesian S.f S.u
open Classical in
noncomputable abbrev JFFCLStrongCartesianOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCandidateOf C) : Prop := S.p.IsStronglyCartesian S.f S.u
open Classical in
noncomputable abbrev JFFCLCocartesianOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCandidateOf C) : Prop := S.p.IsCocartesian S.f S.u
open Classical in
noncomputable abbrev JFFCLStrongCocartesianOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCandidateOf C) : Prop := S.p.IsStronglyCocartesian S.f S.u
structure JFFCLCartesian (C : Type) [Leanify.Types.SmallCategory C] extends JFFCLBase C where
  first : p.IsCartesian f u
  Z : C
  v : Z ⟶ B
  second : p.IsHomLift f v
abbrev JFFCLCartesianPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFFCLCartesian C
open Classical in
noncomputable abbrev JFFCLCartesianVerticalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCartesianPairOf C) : S.Z ⟶ S.A := letI := S.first; letI := S.second; Functor.IsCartesian.map S.p S.f S.u S.v
open Classical in
noncomputable abbrev JFFCLCartesianFacOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCartesianPairOf C) : S.Z ⟶ S.B := letI := S.first; letI := S.second; Functor.IsCartesian.map S.p S.f S.u S.v ≫ S.u
open Classical in
noncomputable abbrev JFFCLCartesianOtherOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCartesianPairOf C) : S.Z ⟶ S.B := S.v
structure JFFCLCocartesian (C : Type) [Leanify.Types.SmallCategory C] extends JFFCLBase C where
  first : p.IsCocartesian f u
  Z : C
  v : A ⟶ Z
  second : p.IsHomLift f v
abbrev JFFCLCocartesianPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFFCLCocartesian C
open Classical in
noncomputable abbrev JFFCLCocartesianVerticalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCocartesianPairOf C) : S.B ⟶ S.Z := letI := S.first; letI := S.second; Functor.IsCocartesian.map S.p S.f S.u S.v
open Classical in
noncomputable abbrev JFFCLCocartesianFacOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCocartesianPairOf C) : S.A ⟶ S.Z := letI := S.first; letI := S.second; S.u ≫ Functor.IsCocartesian.map S.p S.f S.u S.v
open Classical in
noncomputable abbrev JFFCLCocartesianOtherOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCLCocartesianPairOf C) : S.A ⟶ S.Z := S.v
end CartesianLifts
section AbelianDerivedValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFADVLeft (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  D : JFCatSmallOf
  ab : Abelian D
  res : letI := ab; HasProjectiveResolutions D
  F : D ⥤ C
  add : letI := ab; F.Additive
  X : D
  P : letI := ab; ProjectiveResolution X
  n : ℕ
abbrev JFADVLeftDataOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFADVLeft C
open Classical in
noncomputable abbrev JFADVLeftValueOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVLeftDataOf C) : C := letI := S.ab; letI := S.res; letI := S.add; (S.F.leftDerived S.n).obj S.X
open Classical in
noncomputable abbrev JFADVLeftHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVLeftDataOf C) : C := letI := S.ab; letI := S.res; letI := S.add; (HomotopyCategory.homologyFunctor C (ComplexShape.down ℕ) S.n).obj (S.F.leftDerivedToHomotopyCategory.obj S.X)
open Classical in
noncomputable abbrev JFADVLeftCompareOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVLeftDataOf C) : letI := S.ab; letI := S.res; letI := S.add; (S.F.leftDerived S.n).obj S.X ⟶ (HomologicalComplex.homologyFunctor C (ComplexShape.down ℕ) S.n).obj ((S.F.mapHomologicalComplex (ComplexShape.down ℕ)).obj S.P.complex) := letI := S.ab; letI := S.res; letI := S.add; (S.P.isoLeftDerivedObj S.F S.n).hom
open Classical in
noncomputable abbrev JFADVLeftIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVLeftDataOf C) : letI := S.ab; letI := S.res; letI := S.add; (S.F.leftDerived S.n).obj S.X ⟶ (S.F.leftDerived S.n).obj S.X := letI := S.ab; letI := S.res; letI := S.add; (NatTrans.leftDerived (𝟙 S.F) S.n).app S.X
structure JFADVRight (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  D : JFCatSmallOf
  ab : Abelian D
  res : letI := ab; HasInjectiveResolutions D
  F : D ⥤ C
  add : letI := ab; F.Additive
  X : D
  P : letI := ab; InjectiveResolution X
  n : ℕ
abbrev JFADVRightDataOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFADVRight C
open Classical in
noncomputable abbrev JFADVRightValueOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVRightDataOf C) : C := letI := S.ab; letI := S.res; letI := S.add; (S.F.rightDerived S.n).obj S.X
open Classical in
noncomputable abbrev JFADVRightHomologyOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVRightDataOf C) : C := letI := S.ab; letI := S.res; letI := S.add; (HomotopyCategory.homologyFunctor C (ComplexShape.up ℕ) S.n).obj (S.F.rightDerivedToHomotopyCategory.obj S.X)
open Classical in
noncomputable abbrev JFADVRightCompareOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVRightDataOf C) : letI := S.ab; letI := S.res; letI := S.add; (S.F.rightDerived S.n).obj S.X ⟶ (HomologicalComplex.homologyFunctor C (ComplexShape.up ℕ) S.n).obj ((S.F.mapHomologicalComplex (ComplexShape.up ℕ)).obj S.P.cocomplex) := letI := S.ab; letI := S.res; letI := S.add; (S.P.isoRightDerivedObj S.F S.n).hom
open Classical in
noncomputable abbrev JFADVRightIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFADVRightDataOf C) : letI := S.ab; letI := S.res; letI := S.add; (S.F.rightDerived S.n).obj S.X ⟶ (S.F.rightDerived S.n).obj S.X := letI := S.ab; letI := S.res; letI := S.add; (NatTrans.rightDerived (𝟙 S.F) S.n).app S.X
end AbelianDerivedValues
section StructuredArrowCategories
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSACStructuredValueOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (X : D) : JFCatSmallOf := (StructuredArrow.functor F).obj (Opposite.op X)
open Classical in
noncomputable abbrev JFSACStructuredCategoryOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (X : D) : JFCatSmallOf := Cat.of (StructuredArrow X F)
open Classical in
noncomputable abbrev JFSACCostructuredValueOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (X : D) : JFCatSmallOf := (CostructuredArrow.functor F).obj X
open Classical in
noncomputable abbrev JFSACCostructuredCategoryOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) (X : D) : JFCatSmallOf := Cat.of (CostructuredArrow F X)
abbrev JFSACCommaOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf) (L : D ⥤ C) (R : E ⥤ C), Comma L R
open Classical in
noncomputable abbrev JFSACMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSACCommaOf C) : S.2.2.1.obj S.2.2.2.2.left ⟶ S.2.2.2.1.obj S.2.2.2.2.right := S.2.2.2.2.hom
open Classical in
noncomputable abbrev JFSACRecoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSACCommaOf C) : S.2.2.1.obj S.2.2.2.2.left ⟶ S.2.2.2.1.obj S.2.2.2.2.right := ((CostructuredArrow.grothendieckPrecompFunctorToComma S.2.2.1 S.2.2.2.1).obj ((CostructuredArrow.commaToGrothendieckPrecompFunctor S.2.2.1 S.2.2.2.1).obj S.2.2.2.2)).hom
open Classical in
noncomputable abbrev JFSACEquivalenceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSACCommaOf C) : S.2.2.1.obj S.2.2.2.2.left ⟶ S.2.2.2.1.obj S.2.2.2.2.right := ((CostructuredArrow.grothendieckPrecompFunctorEquivalence S.2.2.1 S.2.2.2.1).functor.obj ((CostructuredArrow.grothendieckPrecompFunctorEquivalence S.2.2.1 S.2.2.2.1).inverse.obj S.2.2.2.2)).hom
end StructuredArrowCategories
section AdjunctionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJCPTransform (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : C ⥤ D
  H : D ⥤ C
  I : C ⥤ D
  a : F ⊣ G
  b : H ⊣ I
  X : C
  t : H ⟶ F
abbrev JFJCPTransformDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFJCPTransform C
structure JFJCPIso (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : C ⥤ D
  G : D ⥤ C
  H : C ⥤ D
  I : D ⥤ C
  a : F ⊣ G
  b : H ⊣ I
  X : D
  t : H ≅ F
abbrev JFJCPIsoDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFJCPIso C
structure JFJCPSquare (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  B : JFCatSmallOf
  F : D ⥤ E
  G : E ⥤ D
  H : B ⥤ C
  I : C ⥤ B
  a : F ⊣ G
  b : H ⊣ I
  U : D ⥤ B
  V : E ⥤ C
  X : E
  t : TwoSquare U F H V
abbrev JFJCPSquareDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFJCPSquare C
structure JFJCPComposite (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ E
  G : E ⥤ D
  H : E ⥤ C
  I : C ⥤ E
  a : F ⊣ G
  b : H ⊣ I
  X : C
abbrev JFJCPCompositeDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFJCPComposite C
open Classical in
noncomputable abbrev JFJCPConjugateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPTransformDataOf C) : S.H.obj (S.G.obj S.X) ⟶ S.X := S.H.map ((conjugateEquiv S.a S.b S.t).app S.X) ≫ S.b.counit.app S.X
open Classical in
noncomputable abbrev JFJCPOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPTransformDataOf C) : S.H.obj (S.G.obj S.X) ⟶ S.X := S.t.app (S.G.obj S.X) ≫ S.a.counit.app S.X
open Classical in
noncomputable abbrev JFJCPIsoConjugateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPIsoDataOf C) : S.G.obj S.X ⟶ S.I.obj S.X := (conjugateIsoEquiv S.a S.b S.t).hom.app S.X
open Classical in
noncomputable abbrev JFJCPIsoForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPIsoDataOf C) : S.G.obj S.X ⟶ S.I.obj S.X := (conjugateEquiv S.a S.b S.t.hom).app S.X
open Classical in
noncomputable abbrev JFJCPMateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPSquareDataOf C) : S.H.obj (S.U.obj (S.G.obj S.X)) ⟶ S.V.obj S.X := S.H.map ((mateEquiv S.a S.b S.t).app S.X) ≫ S.b.counit.app (S.V.obj S.X)
open Classical in
noncomputable abbrev JFJCPSquareMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPSquareDataOf C) : S.H.obj (S.U.obj (S.G.obj S.X)) ⟶ S.V.obj S.X := S.t.app (S.G.obj S.X) ≫ S.V.map (S.a.counit.app S.X)
open Classical in
noncomputable abbrev JFJCPCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPCompositeDataOf C) : S.H.obj (S.F.obj (S.G.obj (S.I.obj S.X))) ⟶ S.X := (S.a.comp S.b).counit.app S.X
open Classical in
noncomputable abbrev JFJCPStagesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJCPCompositeDataOf C) : S.H.obj (S.F.obj (S.G.obj (S.I.obj S.X))) ⟶ S.X := S.H.map (S.a.counit.app (S.I.obj S.X)) ≫ S.b.counit.app S.X
end AdjunctionComponents
section BicategoricalKanChoices
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFKCBExtensionProblemOf (C : Type) [Leanify.Types.SmallBicategory C] := Σ (a b c : C) (_ : a ⟶ b), a ⟶ c
abbrev JFKCBExtensionDataOf (C : Type) [Leanify.Types.SmallBicategory C] := Σ (a b c : C) (f : a ⟶ b) (g : a ⟶ c), PLift (Bicategory.HasLeftKanExtension f g)
open Classical in
noncomputable abbrev JFKCBExtensionExistsOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBExtensionProblemOf C) : Prop := Bicategory.HasLeftKanExtension S.2.2.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFKCBExtensionAbsoluteOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBExtensionProblemOf C) : Prop := Bicategory.HasAbsLeftKanExtension S.2.2.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFKCBExtensionChoiceOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBExtensionDataOf C) : JFBKLeftExtensionOf C := letI := S.2.2.2.2.2.down; ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, Bicategory.lanLeftExtension S.2.2.2.1 S.2.2.2.2.1⟩
open Classical in
noncomputable abbrev JFKCBExtensionCellOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBExtensionDataOf C) : JFBKCellOf C := letI := S.2.2.2.2.2.down; ⟨S.2.1, S.2.2.1, Bicategory.lan S.2.2.2.1 S.2.2.2.2.1⟩
abbrev JFKCBLiftProblemOf (C : Type) [Leanify.Types.SmallBicategory C] := Σ (a b c : C) (_ : b ⟶ a), c ⟶ a
abbrev JFKCBLiftDataOf (C : Type) [Leanify.Types.SmallBicategory C] := Σ (a b c : C) (f : b ⟶ a) (g : c ⟶ a), PLift (Bicategory.HasLeftKanLift f g)
open Classical in
noncomputable abbrev JFKCBLiftExistsOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBLiftProblemOf C) : Prop := Bicategory.HasLeftKanLift S.2.2.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFKCBLiftAbsoluteOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBLiftProblemOf C) : Prop := Bicategory.HasAbsLeftKanLift S.2.2.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFKCBLiftChoiceOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBLiftDataOf C) : JFBKLeftLiftOf C := letI := S.2.2.2.2.2.down; ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, Bicategory.lanLiftLeftLift S.2.2.2.1 S.2.2.2.2.1⟩
open Classical in
noncomputable abbrev JFKCBLiftCellOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKCBLiftDataOf C) : JFBKCellOf C := letI := S.2.2.2.2.2.down; ⟨S.2.2.1, S.2.1, Bicategory.lanLift S.2.2.2.1 S.2.2.2.2.1⟩
end BicategoricalKanChoices
section EnrichedHomLimits
open CategoryTheory CategoryTheory.Limits Opposite
open Enriched.FunctorCategory
structure JFEHPTest (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  J : JFCatSmallOf
  enrich : EnrichedOrdinaryCategory C D
  F : J ⥤ D
  G : J ⥤ D
  j : J
structure JFEHPWitness (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] extends JFEHPTest C where
  globalHom : letI := enrich; HasEnrichedHom C F G
  localHom : letI := enrich; HasFunctorEnrichedHom C F G
  cone : letI := enrich; letI := localHom; Cone (functorEnrichedHom C F G)
abbrev JFEHPProblemOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEHPTest C
abbrev JFEHPConeOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEHPWitness C
open Classical in
noncomputable abbrev JFEHPExistsOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPProblemOf C) : Prop := letI := S.enrich; HasEnrichedHom C S.F S.G
open Classical in
noncomputable abbrev JFEHPLocalOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPProblemOf C) : Prop := letI := S.enrich; HasFunctorEnrichedHom C S.F S.G
open Classical in
noncomputable abbrev JFEHPHereOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPProblemOf C) : Prop := letI := S.enrich; HasEnrichedHom C (Under.forget S.j ⋙ S.F) (Under.forget S.j ⋙ S.G)
open Classical in
noncomputable abbrev JFEHPObjectOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPConeOf C) : C := letI := S.enrich; letI := S.localHom; letI := S.globalHom; enrichedHom C S.F S.G
open Classical in
noncomputable abbrev JFEHPVertexOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPConeOf C) : C := letI := S.enrich; letI := S.localHom; letI := S.globalHom; (coneFunctorEnrichedHom C S.F S.G).pt
open Classical in
noncomputable abbrev JFEHPValueOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPConeOf C) : C := letI := S.enrich; letI := S.localHom; letI := S.globalHom; (functorEnrichedHom C S.F S.G).obj S.j
open Classical in
noncomputable abbrev JFEHPUnderOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPConeOf C) : C := letI := S.enrich; letI := S.localHom; letI := S.globalHom; enrichedHom C (Under.forget S.j ⋙ S.F) (Under.forget S.j ⋙ S.G)
open Classical in
noncomputable abbrev JFEHPLiftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPConeOf C) : letI := S.enrich; letI := S.localHom; letI := S.globalHom; S.cone.pt ⟶ enrichedHom C S.F S.G := letI := S.enrich; letI := S.localHom; letI := S.globalHom; isLimitConeFunctorEnrichedHom.lift S.cone
open Classical in
noncomputable abbrev JFEHPFactorOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPConeOf C) : letI := S.enrich; letI := S.localHom; letI := S.globalHom; S.cone.pt ⟶ enrichedHom C S.F S.G := letI := S.enrich; letI := S.localHom; letI := S.globalHom; (isLimitConeFunctorEnrichedHom C S.F S.G).lift S.cone
open Classical in
noncomputable abbrev JFEHPComponentOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEHPConeOf C) : letI := S.enrich; letI := S.localHom; letI := S.globalHom; S.cone.pt ⟶ (functorEnrichedHom C S.F S.G).obj S.j := letI := S.enrich; letI := S.localHom; letI := S.globalHom; S.cone.π.app S.j
end EnrichedHomLimits
section OppositeShifts
open CategoryTheory CategoryTheory.Limits Opposite
open Pretriangulated Pretriangulated.Opposite
abbrev JFOSHInputOf (C : Type) [Leanify.Types.SmallCategory C] := HasShift C ℤ × ℤ × C
abbrev JFOSHTriangleOf (C : Type) [Leanify.Types.SmallCategory C] := Σ h : HasShift C ℤ, letI := h; Triangle C
open Classical in
noncomputable abbrev JFOSHShiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHInputOf C) : C := letI := S.1; ((opShiftFunctorEquivalence C S.2.1).functor.obj (Opposite.op S.2.2)).unop
open Classical in
noncomputable abbrev JFOSHNegativeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHInputOf C) : C := letI := S.1; (shiftFunctor C (-S.2.1)).obj S.2.2
open Classical in
noncomputable abbrev JFOSHCompareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHInputOf C) : letI := S.1; (shiftFunctor C (-S.2.1)).obj S.2.2 ⟶ ((opShiftFunctorEquivalence C S.2.1).functor.obj (Opposite.op S.2.2)).unop := letI := S.1; ((shiftFunctorOpIso C S.2.1 (-S.2.1) (add_neg_cancel _)).hom.app (Opposite.op S.2.2)).unop
open Classical in
noncomputable abbrev JFOSHInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHInputOf C) : letI := S.1; ((opShiftFunctorEquivalence C S.2.1).functor.obj (Opposite.op S.2.2)).unop ⟶ (shiftFunctor C (-S.2.1)).obj S.2.2 := letI := S.1; ((shiftFunctorOpIso C S.2.1 (-S.2.1) (add_neg_cancel _)).inv.app (Opposite.op S.2.2)).unop
open Classical in
noncomputable abbrev JFOSHSideFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₁ ⟶ S.2.obj₂ := letI := S.1; S.2.mor₁
open Classical in
noncomputable abbrev JFOSHDualFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₁ ⟶ S.2.obj₂ := letI := S.1; ((triangleOpEquivalence C).functor.obj (Opposite.op S.2)).mor₂.unop
open Classical in
noncomputable abbrev JFOSHReverseFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₁ ⟶ S.2.obj₂ := letI := S.1; ((TriangleOpEquivalence.inverse C).obj ((triangleOpEquivalence C).functor.obj (Opposite.op S.2))).unop.mor₁
open Classical in
noncomputable abbrev JFOSHSideSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₂ ⟶ S.2.obj₃ := letI := S.1; S.2.mor₂
open Classical in
noncomputable abbrev JFOSHDualSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₂ ⟶ S.2.obj₃ := letI := S.1; ((triangleOpEquivalence C).functor.obj (Opposite.op S.2)).mor₁.unop
open Classical in
noncomputable abbrev JFOSHReverseSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₂ ⟶ S.2.obj₃ := letI := S.1; ((TriangleOpEquivalence.inverse C).obj ((triangleOpEquivalence C).functor.obj (Opposite.op S.2))).unop.mor₂
open Classical in
noncomputable abbrev JFOSHUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₂ ⟶ S.2.obj₂ := letI := S.1; ((TriangleOpEquivalence.unitIso C).hom.app (Opposite.op S.2)).unop.hom₂
open Classical in
noncomputable abbrev JFOSHCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOSHTriangleOf C) : letI := S.1; S.2.obj₂ ⟶ S.2.obj₂ := letI := S.1; ((TriangleOpEquivalence.counitIso C).hom.app ((TriangleOpEquivalence.functor C).obj (Opposite.op S.2))).hom₂.unop
end OppositeShifts
section TriangleProducts
open CategoryTheory CategoryTheory.Limits Opposite
open Pretriangulated
structure JFPRTInput (C : Type) [Leanify.Types.SmallCategory C] where
  shift : HasShift C ℤ
  J : Type
  T : letI := shift; J → Triangle C
  fan : letI := shift; Fan T
  j : J
abbrev JFPRTFanOf (C : Type) [Leanify.Types.SmallCategory C] := JFPRTInput C
open Classical in
noncomputable abbrev JFPRTSideOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; (productTriangle S.T).obj₁ ⟶ (productTriangle S.T).obj₂ := letI := S.shift; (productTriangle S.T).mor₁
open Classical in
noncomputable abbrev JFPRTProductOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; (productTriangle S.T).obj₁ ⟶ (productTriangle S.T).obj₂ := letI := S.shift; Limits.Pi.map (fun j => (S.T j).mor₁)
open Classical in
noncomputable abbrev JFPRTProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; (productTriangle S.T).obj₂ ⟶ (S.T S.j).obj₂ := letI := S.shift; (productTriangle.π S.T S.j).hom₂
open Classical in
noncomputable abbrev JFPRTFanProjOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; (productTriangle S.T).obj₂ ⟶ (S.T S.j).obj₂ := letI := S.shift; ((productTriangle.fan S.T).proj S.j).hom₂
open Classical in
noncomputable abbrev JFPRTLiftOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; S.fan.pt.obj₂ ⟶ (productTriangle S.T).obj₂ := letI := S.shift; (productTriangle.lift S.T S.fan.proj).hom₂
open Classical in
noncomputable abbrev JFPRTFactorOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; S.fan.pt.obj₂ ⟶ (productTriangle S.T).obj₂ := letI := S.shift; ((productTriangle.isLimitFan S.T).lift S.fan).hom₂
open Classical in
noncomputable abbrev JFPRTCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; S.fan.pt.obj₂ ⟶ (S.T S.j).obj₂ := letI := S.shift; (productTriangle.lift S.T S.fan.proj).hom₂ ≫ (productTriangle.π S.T S.j).hom₂
open Classical in
noncomputable abbrev JFPRTEntryOf {C : Type} [Leanify.Types.SmallCategory C] [HasProductsOf C] (S : JFPRTFanOf C) : letI := S.shift; S.fan.pt.obj₂ ⟶ (S.T S.j).obj₂ := letI := S.shift; (S.fan.proj S.j).hom₂
end TriangleProducts
section BijectionValues
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFEBVBijectionOf (C : Type) := Σ (D : Type) (_ : D ≃ C), D
abbrev JFEBVIsoOf (C : Type) := Σ (D : Type) (_ : D ≅ C), D
open Classical in
noncomputable abbrev JFEBVToIsoOf {C : Type} (S : JFEBVBijectionOf C) : C := (Equiv.toIso S.2.1).hom S.2.2
open Classical in
noncomputable abbrev JFEBVValueOf {C : Type} (S : JFEBVBijectionOf C) : C := S.2.1 S.2.2
open Classical in
noncomputable abbrev JFEBVToEquivOf {C : Type} (S : JFEBVIsoOf C) : C := (Iso.toEquiv S.2.1) S.2.2
open Classical in
noncomputable abbrev JFEBVIsoValueOf {C : Type} (S : JFEBVIsoOf C) : C := S.2.1.hom S.2.2
end BijectionValues
section LocalDirectedness
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLDRPair (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  x : F.obj X
  y : F.obj Y
  eq : F.map f x = F.map g y
abbrev JFLDRDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFLDRPair C
open Classical in
noncomputable abbrev JFLDRDirectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFREPzCorepSetOf C) : Prop := S.IsLocallyDirected
open Classical in
noncomputable abbrev JFLDRFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLDRDataOf C) : JFREPzCorepSetOf C := S.F
open Classical in
noncomputable abbrev JFLDRCommonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLDRDataOf C) : Prop := ∃ (U : C) (i : U ⟶ S.X) (j : U ⟶ S.Y) (z : S.F.obj U), S.F.map i z = S.x ∧ S.F.map j z = S.y
end LocalDirectedness
section LimitStages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWOCStage (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  order : PartialOrder J
  F : letI := order; J ⥤ C
  m : J
  hm : letI := order; Order.IsSuccLimit m
structure JFWOCFamily (C : Type) [Leanify.Types.SmallCategory C] extends JFWOCStage C where
  cont : letI := order; F.IsWellOrderContinuous
  cocone : letI := order; Cocone ((Set.principalSegIio m).monotone.functor ⋙ F)
  j : letI := order; Set.Iio m
abbrev JFWOCInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWOCStage C
abbrev JFWOCCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := JFWOCFamily C
open Classical in
noncomputable abbrev JFWOCContinuousOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWOCInputOf C) : Prop := letI := S.order; S.F.IsWellOrderContinuous
open Classical in
noncomputable abbrev JFWOCColimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWOCInputOf C) : Prop := letI := S.order; Nonempty (IsColimit ((Set.principalSegIio S.m).cocone S.F))
open Classical in
noncomputable abbrev JFWOCDescOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWOCCoconeOf C) : letI := S.order; S.F.obj S.m ⟶ S.cocone.pt := letI := S.order; letI := S.cont; (S.F.isColimitOfIsWellOrderContinuous S.m S.hm).desc S.cocone
open Classical in
noncomputable abbrev JFWOCTransitionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWOCCoconeOf C) : letI := S.order; S.F.obj S.j.1 ⟶ S.F.obj S.m := letI := S.order; ((Set.principalSegIio S.m).cocone S.F).ι.app S.j
open Classical in
noncomputable abbrev JFWOCFacOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWOCCoconeOf C) : letI := S.order; S.F.obj S.j.1 ⟶ S.cocone.pt := letI := S.order; letI := S.cont; ((Set.principalSegIio S.m).cocone S.F).ι.app S.j ≫ (S.F.isColimitOfIsWellOrderContinuous S.m S.hm).desc S.cocone
open Classical in
noncomputable abbrev JFWOCLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWOCCoconeOf C) : letI := S.order; S.F.obj S.j.1 ⟶ S.cocone.pt := letI := S.order; S.cocone.ι.app S.j
end LimitStages
section ImageCones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFICFConeImageOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J D : JFCatSmallOf) (F : J ⥤ D) (_ : D ⥤ C) (_ : Cone F), J
abbrev JFICFConeChainOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J D E : JFCatSmallOf) (F : J ⥤ D) (_ : D ⥤ E) (_ : E ⥤ C), Cone F
open Classical in
noncomputable abbrev JFICFConeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFConeImageOf C) : S.2.2.2.1.obj S.2.2.2.2.1.pt ⟶ S.2.2.2.1.obj (S.2.2.1.obj S.2.2.2.2.2) := ((Cone.functoriality S.2.2.1 S.2.2.2.1).obj S.2.2.2.2.1).π.app S.2.2.2.2.2
open Classical in
noncomputable abbrev JFICFConeMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFConeImageOf C) : S.2.2.2.1.obj S.2.2.2.2.1.pt ⟶ S.2.2.2.1.obj (S.2.2.1.obj S.2.2.2.2.2) := S.2.2.2.1.map (S.2.2.2.2.1.π.app S.2.2.2.2.2)
open Classical in
noncomputable abbrev JFICFConeCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFConeChainOf C) : S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) ⟶ S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) := ((Cone.functorialityCompFunctoriality S.2.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2.1).hom.app S.2.2.2.2.2.2).hom
open Classical in
noncomputable abbrev JFICFConeMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFConeChainOf C) : S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) ⟶ S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) := 𝟙 (S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt))
abbrev JFICFCoconeImageOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J D : JFCatSmallOf) (F : J ⥤ D) (_ : D ⥤ C) (_ : Cocone F), J
abbrev JFICFCoconeChainOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J D E : JFCatSmallOf) (F : J ⥤ D) (_ : D ⥤ E) (_ : E ⥤ C), Cocone F
open Classical in
noncomputable abbrev JFICFCoconeLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFCoconeImageOf C) : S.2.2.2.1.obj (S.2.2.1.obj S.2.2.2.2.2) ⟶ S.2.2.2.1.obj S.2.2.2.2.1.pt := ((Cocone.functoriality S.2.2.1 S.2.2.2.1).obj S.2.2.2.2.1).ι.app S.2.2.2.2.2
open Classical in
noncomputable abbrev JFICFCoconeMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFCoconeImageOf C) : S.2.2.2.1.obj (S.2.2.1.obj S.2.2.2.2.2) ⟶ S.2.2.2.1.obj S.2.2.2.2.1.pt := S.2.2.2.1.map (S.2.2.2.2.1.ι.app S.2.2.2.2.2)
open Classical in
noncomputable abbrev JFICFCoconeCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFCoconeChainOf C) : S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) ⟶ S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) := ((Cocone.functorialityCompFunctoriality S.2.2.2.1 S.2.2.2.2.1 S.2.2.2.2.2.1).hom.app S.2.2.2.2.2.2).hom
open Classical in
noncomputable abbrev JFICFCoconeMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFICFCoconeChainOf C) : S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) ⟶ S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt) := 𝟙 (S.2.2.2.2.2.1.obj (S.2.2.2.2.1.obj S.2.2.2.2.2.2.pt))
end ImageCones
section PermutedArguments
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPAGPairOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf) (_ : D ⥤ E ⥤ C) (_ : D), E
abbrev JFPAGNatOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf) (F G : D ⥤ E ⥤ C) (_ : F ⟶ G) (_ : D), E
structure JFPAGInput (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  A : JFCatSmallOf
  F : D ⥤ E ⥤ A ⥤ C
  X : D
  Y : E
  Z : A
abbrev JFPAGTripleOf (C : Type) [Leanify.Types.SmallCategory C] := JFPAGInput C
open Classical in
noncomputable abbrev JFPAGFlipOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGPairOf C) : C := (((flipFunctor S.1 S.2.1 C).obj S.2.2.1).obj S.2.2.2.2).obj S.2.2.2.1
open Classical in
noncomputable abbrev JFPAGOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGPairOf C) : C := (S.2.2.1.obj S.2.2.2.1).obj S.2.2.2.2
open Classical in
noncomputable abbrev JFPAGNaturalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGNatOf C) : (S.2.2.1.obj S.2.2.2.2.2.1).obj S.2.2.2.2.2.2 ⟶ (S.2.2.2.1.obj S.2.2.2.2.2.1).obj S.2.2.2.2.2.2 := (((flipFunctor S.1 S.2.1 C).map S.2.2.2.2.1).app S.2.2.2.2.2.2).app S.2.2.2.2.2.1
open Classical in
noncomputable abbrev JFPAGAppOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGNatOf C) : (S.2.2.1.obj S.2.2.2.2.2.1).obj S.2.2.2.2.2.2 ⟶ (S.2.2.2.1.obj S.2.2.2.2.2.1).obj S.2.2.2.2.2.2 := (S.2.2.2.2.1.flipApp S.2.2.2.2.2.2).app S.2.2.2.2.2.1
open Classical in
noncomputable abbrev JFPAGUncurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := (Functor.uncurry₃.obj S.F).obj (S.X,S.Y,S.Z)
open Classical in
noncomputable abbrev JFPAGValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := ((S.F.obj S.X).obj S.Y).obj S.Z
open Classical in
noncomputable abbrev JFPAGCurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := (((Functor.curry₃.obj (Functor.uncurry₃.obj S.F)).obj S.X).obj S.Y).obj S.Z
open Classical in
noncomputable abbrev JFPAGEquivalentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := (Functor.currying₃.functor.obj S.F).obj (S.X,S.Y,S.Z)
open Classical in
noncomputable abbrev JFPAGReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := (((Functor.flip₁₃ S.F).obj S.Z).obj S.Y).obj S.X
open Classical in
noncomputable abbrev JFPAGReversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := (((Functor.flip₁₃Functor.obj S.F).obj S.Z).obj S.Y).obj S.X
open Classical in
noncomputable abbrev JFPAGSwapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := (((Functor.flip₂₃ S.F).obj S.X).obj S.Z).obj S.Y
open Classical in
noncomputable abbrev JFPAGSwapFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPAGTripleOf C) : C := (((Functor.flip₂₃Functor.obj S.F).obj S.X).obj S.Z).obj S.Y
end PermutedArguments
section DependentEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDEZBase (C : Type) [Leanify.Types.SmallCategory C] where
  I : C
  J : C
  f : I ⟶ J
  pull : ChosenPullbacksAlong f
  adj : letI := pull; ExponentiableMorphism f
structure JFDEZSource (C : Type) [Leanify.Types.SmallCategory C] extends JFDEZBase C where
  X : Over I
structure JFDEZTarget (C : Type) [Leanify.Types.SmallCategory C] extends JFDEZBase C where
  A : Over J
structure JFDEZMap (C : Type) [Leanify.Types.SmallCategory C] extends JFDEZSource C where
  A : Over J
  u : letI := pull; (ChosenPullbacksAlong.pullback f).obj A ⟶ X
abbrev JFDEZSourceOf (C : Type) [Leanify.Types.SmallCategory C] := JFDEZSource C
abbrev JFDEZTargetOf (C : Type) [Leanify.Types.SmallCategory C] := JFDEZTarget C
abbrev JFDEZArrowOf (C : Type) [Leanify.Types.SmallCategory C] := JFDEZMap C
open Classical in
noncomputable abbrev JFDEZEvalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZSourceOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ChosenPullbacksAlong.pullback S.f).obj ((ExponentiableMorphism.pushforward S.f).obj S.X)).left ⟶ S.X.left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ExponentiableMorphism.ev S.f).app S.X).left
open Classical in
noncomputable abbrev JFDEZCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZSourceOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ChosenPullbacksAlong.pullback S.f).obj ((ExponentiableMorphism.pushforward S.f).obj S.X)).left ⟶ S.X.left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ExponentiableMorphism.pullbackPushforwardAdj S.f).counit.app S.X).left
open Classical in
noncomputable abbrev JFDEZCoevalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZTargetOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; S.A.left ⟶ ((ExponentiableMorphism.pushforward S.f).obj ((ChosenPullbacksAlong.pullback S.f).obj S.A)).left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ExponentiableMorphism.coev S.f).app S.A).left
open Classical in
noncomputable abbrev JFDEZUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZTargetOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; S.A.left ⟶ ((ExponentiableMorphism.pushforward S.f).obj ((ChosenPullbacksAlong.pullback S.f).obj S.A)).left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ExponentiableMorphism.pullbackPushforwardAdj S.f).unit.app S.A).left
open Classical in
noncomputable abbrev JFDEZCurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZArrowOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; S.A.left ⟶ ((ExponentiableMorphism.pushforward S.f).obj S.X).left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ExponentiableMorphism.pushforwardCurry (f := S.f) S.u)).left
open Classical in
noncomputable abbrev JFDEZAdjointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZArrowOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; S.A.left ⟶ ((ExponentiableMorphism.pushforward S.f).obj S.X).left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ExponentiableMorphism.pullbackPushforwardAdj S.f).homEquiv S.A S.X S.u).left
open Classical in
noncomputable abbrev JFDEZInitialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZArrowOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ChosenPullbacksAlong.pullback S.f).obj S.A).left ⟶ S.X.left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; (S.u).left
open Classical in
noncomputable abbrev JFDEZUncurriedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDEZArrowOf C) : letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; ((ChosenPullbacksAlong.pullback S.f).obj S.A).left ⟶ S.X.left := letI := S.pull; let _ : ExponentiableMorphism S.f := S.adj; (ExponentiableMorphism.pushforwardUncurry (f := S.f) (ExponentiableMorphism.pushforwardCurry (f := S.f) S.u)).left
end DependentEvaluations
section MonoidalModules
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory MonObj AddMonObj
open scoped MonoidalLeftAction
structure JFMAQBundle (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  tensor : MonoidalCategory D
  action : letI := tensor; MonoidalCategory.MonoidalLeftAction D C
  M : D
  monoid : letI := tensor; MonObj M
  X : C
  moduleObj : letI := tensor; letI := action; letI := monoid; ModObj M X
abbrev JFMAQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFMAQBundle C
open Classical in
noncomputable abbrev JFMAQActionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAQDiagramOf C) : letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; S.M ⊙ₗ S.X ⟶ S.X := letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; ModObj.smul (M := S.M) (X := S.X)
open Classical in
noncomputable abbrev JFMAQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAQDiagramOf C) : letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (𝟙_ S.D) ⊙ₗ S.X ⟶ S.X := letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (η ⊵ₗ S.X) ≫ ModObj.smul (M := S.M) (X := S.X)
open Classical in
noncomputable abbrev JFMAQUnitorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAQDiagramOf C) : letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (𝟙_ S.D) ⊙ₗ S.X ⟶ S.X := letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (λₗ S.X).hom
structure JFMAQAddBundle (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  tensor : MonoidalCategory D
  action : letI := tensor; MonoidalCategory.MonoidalLeftAction D C
  M : D
  monoid : letI := tensor; AddMonObj M
  X : C
  moduleObj : letI := tensor; letI := action; letI := monoid; AddModObj M X
abbrev JFMAQAddDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFMAQAddBundle C
open Classical in
noncomputable abbrev JFMAQAddActionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAQAddDiagramOf C) : letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; S.M ⊙ₗ S.X ⟶ S.X := letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; AddModObj.vadd (M := S.M) (X := S.X)
open Classical in
noncomputable abbrev JFMAQAddCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAQAddDiagramOf C) : letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (𝟙_ S.D) ⊙ₗ S.X ⟶ S.X := letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (ζ ⊵ₗ S.X) ≫ AddModObj.vadd (M := S.M) (X := S.X)
open Classical in
noncomputable abbrev JFMAQAddUnitorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMAQAddDiagramOf C) : letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (𝟙_ S.D) ⊙ₗ S.X ⟶ S.X := letI := S.tensor; letI := S.action; letI := S.monoid; letI := S.moduleObj; (λₗ S.X).hom
end MonoidalModules
section BimonoidInterchange
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFBIQBimonOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] := Bimon C
abbrev JFBIQMonComonOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] := Mon (Comon C)
open Classical in
noncomputable abbrev JFBIQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] (S : JFBIQBimonOf C) : JFBIQMonComonOf C := (Bimon.toMonComon C).obj S
open Classical in
noncomputable abbrev JFBIQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] (S : JFBIQMonComonOf C) : JFBIQBimonOf C := (Bimon.ofMonComon C).obj S
open Classical in
noncomputable abbrev JFBIQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] (S : JFBIQBimonOf C) : C := S.X.X
open Classical in
noncomputable abbrev JFBIQBaseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] (S : JFBIQMonComonOf C) : C := S.X.X
end BimonoidInterchange
section FamilyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFPCFamily (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  D : I → JFCatSmallOf
  F : ∀ i, C ⥤ D i
structure JFFPCPair (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  D : I → JFCatSmallOf
  F : C ⥤ ∀ i, D i
  G : C ⥤ ∀ i, D i
structure JFFPCArrows (C : Type) [Leanify.Types.SmallCategory C] extends JFFPCPair C where
  t : ∀ i, F ⋙ CategoryTheory.Pi.eval (fun j => (D j : Type)) i ⟶ G ⋙ CategoryTheory.Pi.eval (fun j => (D j : Type)) i
structure JFFPCIsos (C : Type) [Leanify.Types.SmallCategory C] extends JFFPCPair C where
  t : ∀ i, F ⋙ CategoryTheory.Pi.eval (fun j => (D j : Type)) i ≅ G ⋙ CategoryTheory.Pi.eval (fun j => (D j : Type)) i
abbrev JFFPCFamilyDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFFPCFamily C
open Classical in
noncomputable abbrev JFFPCObjectsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := ∀ (X : C) (i : S.I), (Functor.pi' (C := fun j => (S.D j : Type)) S.F).obj X i = (S.F i).obj X
abbrev JFFPCArrowsDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFFPCArrows C
open Classical in
noncomputable abbrev JFFPCArrowsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCArrowsDataOf C) : Prop := ∀ (X : C) (i : S.I), (NatTrans.pi' (C := fun j => (S.D j : Type)) (F := S.F) (G := S.G) S.t).app X i = (S.t i).app X
abbrev JFFPCIsosDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFFPCIsos C
open Classical in
noncomputable abbrev JFFPCIsosOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCIsosDataOf C) : Prop := ∀ (X : C) (i : S.I), (NatIso.pi' (C := fun j => (S.D j : Type)) (F := S.F) (G := S.G) S.t).hom.app X i = (S.t i).hom.app X ∧ (NatIso.pi' (C := fun j => (S.D j : Type)) (F := S.F) (G := S.G) S.t).inv.app X i = (S.t i).inv.app X
end FamilyComponents
section SetIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSIQSetIsoOf (X Y : Type) := X ≅ Y
open Classical in
noncomputable abbrev JFSIQIsoOf {C D : Type} (S : ChoiceOfBijection D C) : JFSIQSetIsoOf D C := Equiv.toIso S
open Classical in
noncomputable abbrev JFSIQEquivOf {C D : Type} (S : JFSIQSetIsoOf D C) : ChoiceOfBijection D C := CategoryTheory.Iso.toEquiv S
end SetIsomorphisms
section SymmetricSpans
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSYQSpanOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X Y B : C) (f : B ⟶ X) (g : B ⟶ Y), PLift (HasPushout f g)
open Classical in
noncomputable abbrev JFSYQPullOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvPChangeOf C) : let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPullback_symmetry f g; pullback f g ⟶ pullback g f := let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPullback_symmetry f g; (pullbackSymmetry f g).hom
open Classical in
noncomputable abbrev JFSYQPullInvOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvPChangeOf C) : let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPullback_symmetry f g; pullback g f ⟶ pullback f g := let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPullback_symmetry f g; (pullbackSymmetry f g).inv
open Classical in
noncomputable abbrev JFSYQPullLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvPChangeOf C) : Prop := let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPullback_symmetry f g; let i := (pullbackSymmetry f g); i.hom ≫ pullback.fst g f = pullback.snd f g ∧ i.hom ≫ pullback.snd g f = pullback.fst f g
open Classical in
noncomputable abbrev JFSYQPushOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSYQSpanOf C) : let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPushout_symmetry f g; pushout f g ⟶ pushout g f := let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPushout_symmetry f g; (pushoutSymmetry f g).hom
open Classical in
noncomputable abbrev JFSYQPushInvOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSYQSpanOf C) : let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPushout_symmetry f g; pushout g f ⟶ pushout f g := let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPushout_symmetry f g; (pushoutSymmetry f g).inv
open Classical in
noncomputable abbrev JFSYQPushLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSYQSpanOf C) : Prop := let _ := S.2.2.2.2.2.down; let f := S.2.2.2.1; let g := S.2.2.2.2.1; let _sym := hasPushout_symmetry f g; let i := (pushoutSymmetry f g); pushout.inl f g ≫ i.hom = pushout.inr g f ∧ pushout.inr f g ≫ i.hom = pushout.inl g f
end SymmetricSpans
section IdentityComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFIDQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : C) : S ⟶ S := (CategoryTheory.Equivalence.refl (C := C)).unit.app S
open Classical in
noncomputable abbrev JFIDQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : C) : S ⟶ S := (opOpEquivalence C).counit.app S
open Classical in
noncomputable abbrev JFIDQOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : C) : S ⟶ S := ((Functor.opId C).hom.app (op S)).unop
open Classical in
noncomputable abbrev JFIDQUnopOf {C : Type} [Leanify.Types.SmallCategory C] (S : C) : S ⟶ S := (Functor.unopId C).hom.app S
end IdentityComparisons
section WeightedDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFWDQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf), (J ⥤ Type) × (J ⥤ C)
abbrev JFWDQLimitOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (W : J ⥤ Type) (F : J ⥤ C), PLift (Functor.hasWeightedLimit F W)
open Classical in
noncomputable abbrev JFWDQAllWeightsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWDQDiagramOf C) : Prop := Functor.HasWeightedLimFlipObj.{0} S.2.2
open Classical in
noncomputable abbrev JFWDQAllDiagramsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWDQDiagramOf C) : Prop := Functor.HasWeightedLimObj S.2.1 C
open Classical in
noncomputable abbrev JFWDQExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWDQDiagramOf C) : Prop := HasWeightedLimit S.2.1 S.2.2
open Classical in
noncomputable abbrev JFWDQPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSCWeightOf C) : C := S.2.2.2.pt
open Classical in
noncomputable abbrev JFWDQVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWDQLimitOf C) : C := let _ := S.2.2.2.down; Functor.weightedLimObjObj S.2.1 S.2.2.1
open Classical in
noncomputable abbrev JFWDQConeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWDQLimitOf C) : JFSCWeightOf C := let _ := S.2.2.2.down; ⟨S.1, S.2.1, S.2.2.1, Functor.weightedLimCone S.2.1 S.2.2.1⟩
end WeightedDiagrams
section ReflectionTriangles
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFRTQInclusionOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (i : D ⥤ C), Reflective i × D
open Classical in
noncomputable abbrev JFRTQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRTQInclusionOf C) : let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; (i.obj Y) ⟶ (i.obj ((reflector i).obj (i.obj Y))) := let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; ((reflectorAdjunction i).unit.app (i.obj Y))
open Classical in
noncomputable abbrev JFRTQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRTQInclusionOf C) : let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; (i.obj ((reflector i).obj (i.obj Y))) ⟶ (i.obj Y) := let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; (i.map ((reflectorAdjunction i).counit.app Y))
open Classical in
noncomputable abbrev JFRTQTriangleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRTQInclusionOf C) : Prop := let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; ((reflectorAdjunction i).unit.app (i.obj Y)) ≫ (i.map ((reflectorAdjunction i).counit.app Y)) = 𝟙 (i.obj Y)
abbrev JFRTQCoInclusionOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (i : D ⥤ C), Coreflective i × D
open Classical in
noncomputable abbrev JFRTQCoUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRTQCoInclusionOf C) : let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; (i.obj Y) ⟶ (i.obj ((coreflector i).obj (i.obj Y))) := let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; (i.map ((coreflectorAdjunction i).unit.app Y))
open Classical in
noncomputable abbrev JFRTQCoCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRTQCoInclusionOf C) : let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; (i.obj ((coreflector i).obj (i.obj Y))) ⟶ (i.obj Y) := let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; ((coreflectorAdjunction i).counit.app (i.obj Y))
open Classical in
noncomputable abbrev JFRTQCoTriangleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRTQCoInclusionOf C) : Prop := let _ := S.2.2.1; let i := S.2.1; let Y := S.2.2.2; (i.map ((coreflectorAdjunction i).unit.app Y)) ≫ ((coreflectorAdjunction i).counit.app (i.obj Y)) = 𝟙 (i.obj Y)
end ReflectionTriangles
section RegularEqualizers
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFREQComparisonOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : Cᵒᵖ ⥤ D), F ≅ G
open Classical in
noncomputable abbrev JFREQRegularOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFREPzRepSetOf C) : Prop := regularTopology.EqualizerCondition S
open Classical in
noncomputable abbrev JFREQBijectiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFREPzRepSetOf C) : Prop := ∀ (X B : C) (f : X ⟶ B) [EffectiveEpi f] (c : PullbackCone f f), IsLimit c → Function.Bijective (regularTopology.mapToEqualizer S f c.fst c.snd c.condition)
open Classical in
noncomputable abbrev JFREQIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFREQComparisonOf C) : Prop := regularTopology.EqualizerCondition S.2.1 → regularTopology.EqualizerCondition S.2.2.1
end RegularEqualizers
section ConvolutionUnits
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFDCQUnit (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  mon : MonoidalCategory D
  F : D ⥤ C
  unit : letI := mon; DayConvolutionUnit F
abbrev JFDCQUnitOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFDCQUnit C
open Classical in
noncomputable abbrev JFDCQArrowOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCQUnitOf C) : let _ := S.mon; let _ : DayConvolutionUnit S.F := S.unit; 𝟙_ C ⟶ S.F.obj (𝟙_ S.D) := let _ := S.mon; let _ : DayConvolutionUnit S.F := S.unit; S.unit.can
open Classical in
noncomputable abbrev JFDCQComponentOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCQUnitOf C) : let _ := S.mon; let _ : DayConvolutionUnit S.F := S.unit; 𝟙_ C ⟶ S.F.obj (𝟙_ S.D) := let _ := S.mon; let _ : DayConvolutionUnit S.F := S.unit; (DayConvolutionUnit.φ S.F).app ⟨⟨⟩⟩
open Classical in
noncomputable abbrev JFDCQPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCQUnitOf C) : Prop := let _ := S.mon; let _ : DayConvolutionUnit S.F := S.unit; Nonempty ((Functor.LeftExtension.mk S.F (DayConvolutionUnit.φ S.F)).IsPointwiseLeftKanExtension)
end ConvolutionUnits
section CommutingAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSHQBase (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  I : Type
  add : AddMonoid I
  sc : let _ := add; HasShift C I
  sd : let _ := add; HasShift D I
structure JFSHQPair (C : Type) [Leanify.Types.SmallCategory C] extends JFSHQBase C where
  F : C ⥤ D
  G : D ⥤ C
  adj : F ⊣ G
structure JFSHQAdj (C : Type) [Leanify.Types.SmallCategory C] extends JFSHQPair C where
  left : let _ := add; let _ := sc; let _ := sd; F.CommShift I
  right : let _ := add; let _ := sc; let _ := sd; G.CommShift I
structure JFSHQEquiv (C : Type) [Leanify.Types.SmallCategory C] extends JFSHQBase C where
  adj : C ≌ D
  left : let _ := add; let _ := sc; let _ := sd; adj.functor.CommShift I
  right : let _ := add; let _ := sc; let _ := sd; adj.inverse.CommShift I
structure JFSHQSingle (C : Type) [Leanify.Types.SmallCategory C] extends JFSHQPair C where
  i : I
  l : let _ := add; let _ := sc; let _ := sd; shiftFunctor C i ⋙ F ≅ F ⋙ shiftFunctor D i
  r : let _ := add; let _ := sc; let _ := sd; shiftFunctor D i ⋙ G ≅ G ⋙ shiftFunctor C i
abbrev JFSHQAdjOf (C : Type) [Leanify.Types.SmallCategory C] := JFSHQAdj C
open Classical in
noncomputable abbrev JFSHQAdjUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHQAdjOf C) : Prop := let _ := S.add; let _ := S.sc; let _ := S.sd; let _ := S.left; let _ := S.right; NatTrans.CommShift S.adj.unit S.I
open Classical in
noncomputable abbrev JFSHQAdjBothOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHQAdjOf C) : Prop := let _ := S.add; let _ := S.sc; let _ := S.sd; let _ := S.left; let _ := S.right; S.adj.CommShift S.I
abbrev JFSHQEquivOf (C : Type) [Leanify.Types.SmallCategory C] := JFSHQEquiv C
open Classical in
noncomputable abbrev JFSHQEquivUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHQEquivOf C) : Prop := let _ := S.add; let _ := S.sc; let _ := S.sd; let _ := S.left; let _ := S.right; NatTrans.CommShift S.adj.unitIso.hom S.I
open Classical in
noncomputable abbrev JFSHQEquivBothOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHQEquivOf C) : Prop := let _ := S.add; let _ := S.sc; let _ := S.sd; let _ := S.left; let _ := S.right; S.adj.CommShift S.I
abbrev JFSHQSingleOf (C : Type) [Leanify.Types.SmallCategory C] := JFSHQSingle C
open Classical in
noncomputable abbrev JFSHQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHQSingleOf C) : Prop := let _ := S.add; let _ := S.sc; let _ := S.sd; Adjunction.CommShift.CompatibilityUnit S.adj S.l S.r
open Classical in
noncomputable abbrev JFSHQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSHQSingleOf C) : Prop := let _ := S.add; let _ := S.sc; let _ := S.sd; Adjunction.CommShift.CompatibilityCounit S.adj S.l S.r
end CommutingAdjunctions
section PointwisePairs
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPPQPairOf (C : Type) [Leanify.Types.SmallCategory C] := (C ⥤ Type) × (C ⥤ Type)
open CategoryTheory.FunctorToTypes
open Classical in
noncomputable abbrev JFPPQProductOf {C : Type} [Leanify.Types.SmallCategory C] (F : JFREPzCorepSetOf C) (G : JFREPzCorepSetOf C) : JFREPzCorepSetOf C := FunctorToTypes.prod F G
open Classical in
noncomputable abbrev JFPPQProductVertexOf {C : Type} [Leanify.Types.SmallCategory C] (F : JFREPzCorepSetOf C) (G : JFREPzCorepSetOf C) : JFREPzCorepSetOf C := (FunctorToTypes.binaryProductLimitCone F G).cone.pt
open Classical in
noncomputable abbrev JFPPQProductUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPPQPairOf C) : Prop := Nonempty (IsLimit (FunctorToTypes.binaryProductCone S.1 S.2))
open Classical in
noncomputable abbrev JFPPQProductIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPPQPairOf C) : Prop := let i := (FunctorToTypes.binaryProductIso S.1 S.2).hom; i ≫ FunctorToTypes.prod.fst = Limits.prod.fst ∧ i ≫ FunctorToTypes.prod.snd = Limits.prod.snd
open Classical in
noncomputable abbrev JFPPQCoproductOf {C : Type} [Leanify.Types.SmallCategory C] (F : JFREPzCorepSetOf C) (G : JFREPzCorepSetOf C) : JFREPzCorepSetOf C := FunctorToTypes.coprod F G
open Classical in
noncomputable abbrev JFPPQCoproductVertexOf {C : Type} [Leanify.Types.SmallCategory C] (F : JFREPzCorepSetOf C) (G : JFREPzCorepSetOf C) : JFREPzCorepSetOf C := (FunctorToTypes.binaryCoproductColimitCocone F G).cocone.pt
open Classical in
noncomputable abbrev JFPPQCoproductUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPPQPairOf C) : Prop := Nonempty (IsColimit (FunctorToTypes.binaryCoproductCocone S.1 S.2))
open Classical in
noncomputable abbrev JFPPQCoproductIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPPQPairOf C) : Prop := let i := (FunctorToTypes.binaryCoproductIso S.1 S.2).inv; FunctorToTypes.coprod.inl ≫ i = Limits.coprod.inl ∧ FunctorToTypes.coprod.inr ≫ i = Limits.coprod.inr
end PointwisePairs
section SetTransformationPairs
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFTPQArrowOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G : C ⥤ Type, F ⟶ G
abbrev JFTPQProdDataOf (C : Type) [Leanify.Types.SmallCategory C] := Σ H F G : C ⥤ Type, (H ⟶ F) × (H ⟶ G)
open Classical in
noncomputable abbrev JFTPQPairOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQProdDataOf C) : JFTPQArrowOf C := ⟨_, _, FunctorToTypes.prod.lift S.2.2.2.1 S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFTPQProdFirstLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQProdDataOf C) : JFTPQArrowOf C := ⟨_, _, S.2.2.2.1⟩
open Classical in
noncomputable abbrev JFTPQProdFirstCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQProdDataOf C) : JFTPQArrowOf C := ⟨_, _, FunctorToTypes.prod.lift S.2.2.2.1 S.2.2.2.2 ≫ FunctorToTypes.prod.fst⟩
open Classical in
noncomputable abbrev JFTPQProdSecondLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQProdDataOf C) : JFTPQArrowOf C := ⟨_, _, S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFTPQProdSecondCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQProdDataOf C) : JFTPQArrowOf C := ⟨_, _, FunctorToTypes.prod.lift S.2.2.2.1 S.2.2.2.2 ≫ FunctorToTypes.prod.snd⟩
abbrev JFTPQCoprodDataOf (C : Type) [Leanify.Types.SmallCategory C] := Σ H F G : C ⥤ Type, (F ⟶ H) × (G ⟶ H)
open Classical in
noncomputable abbrev JFTPQCopairOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQCoprodDataOf C) : JFTPQArrowOf C := ⟨_, _, FunctorToTypes.coprod.desc S.2.2.2.1 S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFTPQCoprodFirstLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQCoprodDataOf C) : JFTPQArrowOf C := ⟨_, _, S.2.2.2.1⟩
open Classical in
noncomputable abbrev JFTPQCoprodFirstCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQCoprodDataOf C) : JFTPQArrowOf C := ⟨_, _, FunctorToTypes.coprod.inl ≫ FunctorToTypes.coprod.desc S.2.2.2.1 S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFTPQCoprodSecondLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQCoprodDataOf C) : JFTPQArrowOf C := ⟨_, _, S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFTPQCoprodSecondCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTPQCoprodDataOf C) : JFTPQArrowOf C := ⟨_, _, FunctorToTypes.coprod.inr ≫ FunctorToTypes.coprod.desc S.2.2.2.1 S.2.2.2.2⟩
end SetTransformationPairs
section CartesianSlices
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
open Classical in
noncomputable abbrev JFCSQBaseOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (X : C) (Y : C) : X ⊗ Y ⟶ Y := ((toOver Y).obj X).hom
open Classical in
noncomputable abbrev JFCSQCounitOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (X : C) (Y : C) : X ⊗ Y ⟶ X := (forgetAdjToOver Y).counit.app X
open Classical in
noncomputable abbrev JFCSQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (X : C) (Y : C) : X ⊗ Y ⟶ X ⊗ Y := ((toOverUnitPullback Y).hom.app X).left
open Classical in
noncomputable abbrev JFCSQTerminalOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (X : C) : X ⟶ 𝟙_ C := ((toOverUnit C).obj X).hom
open Classical in
noncomputable abbrev JFCSQUnitCounitOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (X : C) : X ⟶ X := (equivToOverUnit C).counit.app X
end CartesianSlices
section AdjoinedVertices
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFAVQTerminalDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ J : JFCatSmallOf, WithTerminal J ⥤ C
abbrev JFAVQTerminalCommaOf (C : Type) [Leanify.Types.SmallCategory C] := Σ J : JFCatSmallOf, Comma (𝟭 (J ⥤ C)) (Functor.const J)
open Classical in
noncomputable abbrev JFAVQTerminalPackageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQTerminalDiagramOf C) : JFAVQTerminalCommaOf C := ⟨S.1, WithTerminal.mkCommaObject S.2⟩
open Classical in
noncomputable abbrev JFAVQTerminalRecoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQTerminalCommaOf C) : JFAVQTerminalDiagramOf C := ⟨S.1, WithTerminal.ofCommaObject S.2⟩
open Classical in
noncomputable abbrev JFAVQTerminalApexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQTerminalCommaOf C) : C := S.2.right
open Classical in
noncomputable abbrev JFAVQTerminalValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQTerminalDiagramOf C) : C := S.2.obj .star
open Classical in
noncomputable abbrev JFAVQTerminalUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQTerminalDiagramOf C) : S.2.obj .star ⟶ S.2.obj .star := (WithTerminal.equivComma.unitIso.hom.app S.2).app .star
abbrev JFAVQInitialDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ J : JFCatSmallOf, WithInitial J ⥤ C
abbrev JFAVQInitialCommaOf (C : Type) [Leanify.Types.SmallCategory C] := Σ J : JFCatSmallOf, Comma (Functor.const J) (𝟭 (J ⥤ C))
open Classical in
noncomputable abbrev JFAVQInitialPackageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQInitialDiagramOf C) : JFAVQInitialCommaOf C := ⟨S.1, WithInitial.mkCommaObject S.2⟩
open Classical in
noncomputable abbrev JFAVQInitialRecoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQInitialCommaOf C) : JFAVQInitialDiagramOf C := ⟨S.1, WithInitial.ofCommaObject S.2⟩
open Classical in
noncomputable abbrev JFAVQInitialApexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQInitialCommaOf C) : C := S.2.left
open Classical in
noncomputable abbrev JFAVQInitialValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQInitialDiagramOf C) : C := S.2.obj .star
open Classical in
noncomputable abbrev JFAVQInitialUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAVQInitialDiagramOf C) : S.2.obj .star ⟶ S.2.obj .star := (WithInitial.equivComma.unitIso.hom.app S.2).app .star
end AdjoinedVertices
section LiftedSliceCones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFLSQOverDataOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (X : C) (K : J ⥤ Over X), Cone K
open Classical in
noncomputable abbrev JFLSQOverBaseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQOverDataOf C) : C := S.2.1
open Classical in
noncomputable abbrev JFLSQOverValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQOverDataOf C) : C := (WithTerminal.liftFromOver.obj S.2.2.1).obj .star
open Classical in
noncomputable abbrev JFLSQOverMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQOverDataOf C) : S.2.2.2.pt.left ⟶ S.2.1 := S.2.2.2.pt.hom
open Classical in
noncomputable abbrev JFLSQOverLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQOverDataOf C) : S.2.2.2.pt.left ⟶ S.2.1 := (WithTerminal.coneEquiv.functor.obj S.2.2.2).π.app .star
open Classical in
noncomputable abbrev JFLSQOverUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQOverDataOf C) : Prop := Nonempty (IsLimit S.2.2.2)
open Classical in
noncomputable abbrev JFLSQOverExtendedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQOverDataOf C) : Prop := Nonempty (IsLimit (WithTerminal.coneEquiv.functor.obj S.2.2.2))
abbrev JFLSQUnderDataOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (X : C) (K : J ⥤ Under X), Cocone K
open Classical in
noncomputable abbrev JFLSQUnderBaseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQUnderDataOf C) : C := S.2.1
open Classical in
noncomputable abbrev JFLSQUnderValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQUnderDataOf C) : C := (WithInitial.liftFromUnder.obj S.2.2.1).obj .star
open Classical in
noncomputable abbrev JFLSQUnderMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQUnderDataOf C) : S.2.1 ⟶ S.2.2.2.pt.right := S.2.2.2.pt.hom
open Classical in
noncomputable abbrev JFLSQUnderLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQUnderDataOf C) : S.2.1 ⟶ S.2.2.2.pt.right := (WithInitial.coconeEquiv.functor.obj S.2.2.2).ι.app .star
open Classical in
noncomputable abbrev JFLSQUnderUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQUnderDataOf C) : Prop := Nonempty (IsColimit S.2.2.2)
open Classical in
noncomputable abbrev JFLSQUnderExtendedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLSQUnderDataOf C) : Prop := Nonempty (IsColimit (WithInitial.coconeEquiv.functor.obj S.2.2.2))
end LiftedSliceCones
section DiscreteAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDAZFamilyOf (C : Type) [Leanify.Types.SmallCategory C] := Σ I : Type, I ⟶ Cat.objects.obj (Cat.of C)
abbrev JFDAZSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ I : Type, typeToCat.obj I ⟶ Cat.of C
abbrev JFDAZComponentsOf (C : Type) [Leanify.Types.SmallCategory C] := Σ I : Type, Cat.connectedComponents.obj (Cat.of C) ⟶ I
abbrev JFDAZTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ I : Type, Cat.of C ⟶ typeToCat.obj I
open Classical in
noncomputable abbrev JFDAZDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDAZFamilyOf C) : JFDAZSourceOf C := ⟨S.1, (Cat.typeToCatObjectsAdj.homEquiv S.1 (Cat.of C)).symm S.2⟩
open Classical in
noncomputable abbrev JFDAZIndexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDAZSourceOf C) : JFDAZFamilyOf C := ⟨S.1, (Cat.typeToCatObjectsAdj.homEquiv S.1 (Cat.of C)) S.2⟩
open Classical in
noncomputable abbrev JFDAZFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDAZComponentsOf C) : JFDAZTargetOf C := ⟨S.1, (Cat.connectedComponentsTypeToCatAdj.homEquiv (Cat.of C) S.1) S.2⟩
open Classical in
noncomputable abbrev JFDAZLabelsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDAZTargetOf C) : JFDAZComponentsOf C := ⟨S.1, (Cat.connectedComponentsTypeToCatAdj.homEquiv (Cat.of C) S.1).symm S.2⟩
end DiscreteAdjunctions
section FilteredPresheaves
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFFPBUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrIndOf C) : JBSetPresheafOf C := (Ind.inclusion C).obj S
open Classical in
noncomputable abbrev JFFPBIndOf {C : Type} [Leanify.Types.SmallCategory C] (S : JBSetPresheafOf C) : Prop := Limits.IsIndObject S
open Classical in
noncomputable abbrev JFFPBEmbedOf {C : Type} [Leanify.Types.SmallCategory C] (X : C) : JFPrIndOf C := Ind.yoneda.obj X
open Classical in
noncomputable abbrev JFFPBPresentationOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrIndOf C) : JFPrFilteredOf C := ⟨S, Ind.presentation S⟩
open Classical in
noncomputable abbrev JFFPBVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFilteredOf C) : JBSetPresheafOf C := S.2.cocone.pt
open Classical in
noncomputable abbrev JFFPBUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFilteredOf C) : Prop := Nonempty (IsColimit S.2.cocone)
end FilteredPresheaves
section SieveInclusions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSVQMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (P : Cᵒᵖ ⥤ Type), P ⟶ yoneda.obj X
open Classical in
noncomputable abbrev JFSVQPresheafOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSieveOf C) : JBSetPresheafOf C := Sieve.functor S.2
open Classical in
noncomputable abbrev JFSVQInclusionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSieveOf C) : JFSVQMapOf C := ⟨S.1, _, Sieve.functorInclusion S.2⟩
open Classical in
noncomputable abbrev JFSVQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSVQMapOf C) : JFSieveOf C := ⟨S.1, Sieve.sieveOfSubfunctor S.2.2⟩
open Classical in
noncomputable abbrev JFSVQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSVQMapOf C) : JBSetPresheafOf C := S.2.1
end SieveInclusions
section RepresentableArrows
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFRAQMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G : Cᵒᵖ ⥤ Type, F ⟶ G
abbrev JFRAQTestOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (_ : C ⥤ D) (X Y : D), X ⟶ Y
open Classical in
noncomputable abbrev JFRAQPresheafOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFRAQMapOf C) : Prop := (UMorphismPropertyOf W).presheaf S.2.2
open Classical in
noncomputable abbrev JFRAQPresheafRepOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRAQMapOf C) : Prop := (yoneda).relativelyRepresentable S.2.2
open Classical in
noncomputable abbrev JFRAQRelativeOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFRAQTestOf C) : Prop := (UMorphismPropertyOf W).relative S.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFRAQRelativeRepOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRAQTestOf C) : Prop := (S.2.1).relativelyRepresentable S.2.2.2.2
end RepresentableArrows
section RestrictedBiproducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRBQFamily (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  I : Type
  f : I → C
  p : I → Prop
  total : HasBiproduct f
  part : HasBiproduct (Subtype.restrict p f)
abbrev JFRBQFamilyOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFRBQFamily C
open Classical in
noncomputable abbrev JFRBQInclusionOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFRBQFamilyOf C) : let _ := S.total; let _ := S.part; biproduct (Subtype.restrict S.p S.f) ⟶ biproduct S.f := let _ := S.total; let _ := S.part; biproduct.fromSubtype S.f S.p
open Classical in
noncomputable abbrev JFRBQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFRBQFamilyOf C) : let _ := S.total; let _ := S.part; biproduct S.f ⟶ biproduct (Subtype.restrict S.p S.f) := let _ := S.total; let _ := S.part; biproduct.toSubtype S.f S.p
open Classical in
noncomputable abbrev JFRBQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFRBQFamilyOf C) : let _ := S.total; let _ := S.part; biproduct (Subtype.restrict S.p S.f) ⟶ biproduct (Subtype.restrict S.p S.f) := let _ := S.total; let _ := S.part; biproduct.fromSubtype S.f S.p ≫ biproduct.toSubtype S.f S.p
open Classical in
noncomputable abbrev JFRBQPartialOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFRBQFamilyOf C) : C := let _ := S.total; let _ := S.part; biproduct (Subtype.restrict S.p S.f)
end RestrictedBiproducts
section BiproductMatrices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBMQFrame (C : Type) where
  I : Type
  J : Type
  fi : Finite I
  fj : Finite J
  f : I → C
  g : J → C
abbrev JFBMQMatrixOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] := Σ B : JFBMQFrame C, ∀ i j, B.f i ⟶ B.g j
abbrev JFBMQMapOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] := Σ B : JFBMQFrame C, let _ := B.fi; let _ := B.fj; biproduct B.f ⟶ biproduct B.g
open Classical in
noncomputable abbrev JFBMQAssembleOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBMQMatrixOf C) : JFBMQMapOf C := let _ := S.1.fi; let _ := S.1.fj; ⟨S.1, biproduct.matrix S.2⟩
open Classical in
noncomputable abbrev JFBMQEntriesOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBMQMapOf C) : JFBMQMatrixOf C := let _ := S.1.fi; let _ := S.1.fj; ⟨S.1, biproduct.components S.2⟩
open Classical in
noncomputable abbrev JFBMQUniqueOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBMQMatrixOf C) : Prop := let _ := S.1.fi; let _ := S.1.fj; ∃! f, biproduct.matrixEquiv (f := S.1.f) (g := S.1.g) f = S.2
end BiproductMatrices
section BiproductComplements
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFBCQFamilyOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] := Σ (I : Type) (_ : PLift (Finite I)), (I → C) × (I → Prop)
open Classical in
noncomputable abbrev JFBCQComplementOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBCQFamilyOf C) : C := let _ := S.2.1.down; let f := S.2.2.1; let p := S.2.2.2; biproduct (Subtype.restrict pᶜ f)
open Classical in
noncomputable abbrev JFBCQKernelVertexOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBCQFamilyOf C) : C := let _ := S.2.1.down; let f := S.2.2.1; let p := S.2.2.2; (kernelForkBiproductToSubtype f p).cone.pt
open Classical in
noncomputable abbrev JFBCQKernelIsoOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBCQFamilyOf C) : let _ := S.2.1.down; let f := S.2.2.1; let p := S.2.2.2; kernel (biproduct.toSubtype f p) ⟶ biproduct (Subtype.restrict pᶜ f) := let _ := S.2.1.down; let f := S.2.2.1; let p := S.2.2.2; (kernelBiproductToSubtypeIso f p).hom
open Classical in
noncomputable abbrev JFBCQCokernelVertexOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBCQFamilyOf C) : C := let _ := S.2.1.down; let f := S.2.2.1; let p := S.2.2.2; (cokernelCoforkBiproductFromSubtype f p).cocone.pt
open Classical in
noncomputable abbrev JFBCQCokernelIsoOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasFiniteBiproducts C] (S : JFBCQFamilyOf C) : let _ := S.2.1.down; let f := S.2.2.1; let p := S.2.2.2; cokernel (biproduct.fromSubtype f p) ⟶ biproduct (Subtype.restrict pᶜ f) := let _ := S.2.1.down; let f := S.2.2.1; let p := S.2.2.2; (cokernelBiproductFromSubtypeIso f p).hom
end BiproductComplements
section ReindexedProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRPQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  F : I → C
  G : J → C
  r : J → I
  u : ∀ i, F (r i) ⟶ G i
  src : HasProduct F
  tgt : HasProduct G
abbrev JFRPQProductOf (C : Type) [Leanify.Types.SmallCategory C] := JFRPQProductData C
open Classical in
noncomputable abbrev JFRPQProductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPQProductOf C) : let _ := S.src; let _ := S.tgt; (∏ᶜ S.F) ⟶ (∏ᶜ S.G) := let _ := S.src; let _ := S.tgt; Limits.Pi.map' S.r S.u
open Classical in
noncomputable abbrev JFRPQProductLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPQProductOf C) : Prop := let _ := S.src; let _ := S.tgt; ∀ i, Limits.Pi.map' S.r S.u ≫ Limits.Pi.π S.G i = Limits.Pi.π S.F (S.r i) ≫ S.u i
structure JFRPQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  F : I → C
  G : J → C
  r : I → J
  u : ∀ i, F i ⟶ G (r i)
  src : HasCoproduct F
  tgt : HasCoproduct G
abbrev JFRPQCoproductOf (C : Type) [Leanify.Types.SmallCategory C] := JFRPQCoproductData C
open Classical in
noncomputable abbrev JFRPQCoproductMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPQCoproductOf C) : let _ := S.src; let _ := S.tgt; (∐ S.F) ⟶ (∐ S.G) := let _ := S.src; let _ := S.tgt; Limits.Sigma.map' S.r S.u
open Classical in
noncomputable abbrev JFRPQCoproductLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRPQCoproductOf C) : Prop := let _ := S.src; let _ := S.tgt; ∀ i, Limits.Sigma.ι S.F i ≫ Limits.Sigma.map' S.r S.u = S.u i ≫ Limits.Sigma.ι S.G (S.r i)
end ReindexedProducts
section CategoricalPowers
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPCQPowerDataOf (C : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] := Σ (I : Type) (X Y : C), I → (Y ⟶ X)
open Classical in
noncomputable abbrev JFPCQPowerOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] (S : JFPCQPowerDataOf C) : C := (Limits.piConst.obj S.2.1).obj (op S.1)
open Classical in
noncomputable abbrev JFPCQPowerPairOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] (S : JFPCQPowerDataOf C) : S.2.2.1 ⟶ (Limits.piConst.obj S.2.1).obj (op S.1) := Limits.Pi.lift S.2.2.2
open Classical in
noncomputable abbrev JFPCQPowerTransposeOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] (S : JFPCQPowerDataOf C) : S.2.2.1 ⟶ (Limits.piConst.obj S.2.1).obj (op S.1) := (((Limits.piConstAdj S.2.1).homEquiv S.1 (op S.2.2.1)).symm (TypeCat.ofHom S.2.2.2)).unop
abbrev JFPCQCopowerDataOf (C : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] := Σ (I : Type) (X Y : C), I → (X ⟶ Y)
open Classical in
noncomputable abbrev JFPCQCopowerOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] (S : JFPCQCopowerDataOf C) : C := (Limits.sigmaConst.obj S.2.1).obj (S.1)
open Classical in
noncomputable abbrev JFPCQCopowerPairOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] (S : JFPCQCopowerDataOf C) : (Limits.sigmaConst.obj S.2.1).obj (S.1) ⟶ S.2.2.1 := Limits.Sigma.desc S.2.2.2
open Classical in
noncomputable abbrev JFPCQCopowerTransposeOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] (S : JFPCQCopowerDataOf C) : (Limits.sigmaConst.obj S.2.1).obj (S.1) ⟶ S.2.2.1 := ((Limits.sigmaConstAdj S.2.1).homEquiv S.1 (S.2.2.1)).symm (TypeCat.ofHom S.2.2.2)
end CategoricalPowers
section ProductIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPIQFamilyOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (I : Type) (F G : I → C), ∀ i, F i ≅ G i
open Classical in
noncomputable abbrev JFPIQProductHomOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] (S : JFPIQFamilyOf C) : (∏ᶜ S.2.1) ⟶ (∏ᶜ S.2.2.1) := (Limits.Pi.mapIso S.2.2.2).hom
open Classical in
noncomputable abbrev JFPIQProductInvOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasProductsOf C] (S : JFPIQFamilyOf C) : (∏ᶜ S.2.2.1) ⟶ (∏ᶜ S.2.1) := (Limits.Pi.mapIso S.2.2.2).inv
open Classical in
noncomputable abbrev JFPIQCoproductHomOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] (S : JFPIQFamilyOf C) : (∐ S.2.1) ⟶ (∐ S.2.2.1) := (Limits.Sigma.mapIso S.2.2.2).hom
open Classical in
noncomputable abbrev JFPIQCoproductInvOf {C : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.HasCoproductsOf C] (S : JFPIQFamilyOf C) : (∐ S.2.2.1) ⟶ (∐ S.2.1) := (Limits.Sigma.mapIso S.2.2.2).inv
end ProductIsomorphisms
section ConservativeFamilies
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFCFQConservativeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := JointlyReflectIsomorphisms (D := fun i => (S.D i : Type)) S.F
open Classical in
noncomputable abbrev JFCFQMonoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := JointlyReflectMonomorphisms (D := fun i => (S.D i : Type)) S.F
open Classical in
noncomputable abbrev JFCFQEpiOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := JointlyReflectEpimorphisms (D := fun i => (S.D i : Type)) S.F
open Classical in
noncomputable abbrev JFCFQFaithfulOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := JointlyFaithful (D := fun i => (S.D i : Type)) S.F
open Classical in
noncomputable abbrev JFCFQPreservesPullbacksOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := ∀ i, PreservesLimitsOfShape WalkingCospan (S.F i)
open Classical in
noncomputable abbrev JFCFQPreservesPushoutsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := ∀ i, PreservesColimitsOfShape WalkingSpan (S.F i)
open Classical in
noncomputable abbrev JFCFQPreservesEqualizersOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFPCFamilyDataOf C) : Prop := ∀ i, PreservesLimitsOfShape WalkingParallelPair (S.F i)
end ConservativeFamilies
section TriangleClosure
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFTCQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Prop := ObjectProperty.IsTriangulatedClosed₁ (VZObjProp S)
open Classical in
noncomputable abbrev JFTCQSecondOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Prop := ObjectProperty.IsTriangulatedClosed₂ (VZObjProp S)
open Classical in
noncomputable abbrev JFTCQThirdOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Prop := ObjectProperty.IsTriangulatedClosed₃ (VZObjProp S)
open Classical in
noncomputable abbrev JFTCQProductOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) (T : Set C) : Set C := {X | ObjectProperty.extensionProduct (VZObjProp S) (VZObjProp T) X}
open Classical in
noncomputable abbrev JFTCQIterOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Set C := {X | ∃ n : ℕ, ObjectProperty.extensionProductIter (VZObjProp S) n X}
end TriangleClosure
section TriangulatedGeneration
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFTGQBoundOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := Set C × ℕ
open Classical in
noncomputable abbrev JFTGQStrongOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Prop := ObjectProperty.IsStrongTriangulatedGenerator (VZObjProp S)
open Classical in
noncomputable abbrev JFTGQClassicalOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Prop := ObjectProperty.IsClassicalTriangulatedGenerator (VZObjProp S)
open Classical in
noncomputable abbrev JFTGQEnvelopeOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Set C := {X | (VZObjProp S).triangEnvelope X}
open Classical in
noncomputable abbrev JFTGQClosureOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Set C := {X | (VZObjProp S).shiftClosure ℤ X}
open Classical in
noncomputable abbrev JFTGQSuspensionOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set C) : Set C := {X | (VZObjProp S).shift (1 : ℤ) X}
open Classical in
noncomputable abbrev JFTGQInitialOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTGQBoundOf C) : Set C := S.1
open Classical in
noncomputable abbrev JFTGQStageOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTGQBoundOf C) : Set C := {X | (VZObjProp S.1).triangEnvelopeIter S.2 X}
end TriangulatedGeneration
section VerdierFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFVFQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (B : Set C) (A : Set C) : Prop := ObjectProperty.IsVerdierLeftLocalizing (VZObjProp A) (VZObjProp B)
open Classical in
noncomputable abbrev JFVFQRightOf {C : Type} [Leanify.Types.SmallCategory C] (B : Set C) (A : Set C) : Prop := ObjectProperty.IsVerdierRightLocalizing (VZObjProp A) (VZObjProp B)
end VerdierFactorizations
section DiagramVertices
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFDVQLimitsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) (J : JFCatSmallOf) : Set C := fun X => (VZObjProp A).limitsOfShape J X
open Classical in
noncomputable abbrev JFDVQColimitsOf {C : Type} [Leanify.Types.SmallCategory C] (A : Set C) (J : JFCatSmallOf) : Set C := fun X => (VZObjProp A).colimitsOfShape J X
end DiagramVertices
section BicategoryCompositions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFBCVPairOf (C : Type) [Leanify.Types.SmallBicategory C] := Σ (X Y Z : C), (X ⟶ Y) × (Y ⟶ Z)
open Classical in
noncomputable abbrev JFBCVPreOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBCVPairOf C) : JFBKCellOf C := ⟨_, _, ((Bicategory.precomposingCat S.1 S.2.1 S.2.2.1).obj S.2.2.2.1).toFunctor.obj S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFBCVPostOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBCVPairOf C) : JFBKCellOf C := ⟨_, _, ((Bicategory.postcomposingCat S.1 S.2.1 S.2.2.1).obj S.2.2.2.2).toFunctor.obj S.2.2.2.1⟩
open Classical in
noncomputable abbrev JFBCVLeftYonedaOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKCellOf C) : JFBiZCellOf C := ⟨_,_,_,_,(Bicategory.leftUnitorNatIsoCat S.1 S.2.1).hom.toNatTrans.app S.2.2⟩
open Classical in
noncomputable abbrev JFBCVLeftCellOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKCellOf C) : JFBiZCellOf C := ⟨_,_,_,_,(Bicategory.leftUnitor S.2.2).hom⟩
open Classical in
noncomputable abbrev JFBCVRightYonedaOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKCellOf C) : JFBiZCellOf C := ⟨_,_,_,_,(Bicategory.rightUnitorNatIsoCat S.1 S.2.1).hom.toNatTrans.app S.2.2⟩
open Classical in
noncomputable abbrev JFBCVRightCellOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKCellOf C) : JFBiZCellOf C := ⟨_,_,_,_,(Bicategory.rightUnitor S.2.2).hom⟩
end BicategoryCompositions
section OverlapPullbacks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDSQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  sq : ∀ i j, ChosenPullback (f i) (f j)
  L : ∀ i, F.obj (.mk (op (X i)))
  R : ∀ i, F.obj (.mk (op (X i)))
  h : ∀ i j, (F.map (sq i j).p₁.op.toLoc).toFunctor.obj (L i) ⟶ (F.map (sq i j).p₂.op.toLoc).toFunctor.obj (R j)
  i : I
  j : I
  Y : C
  q : Y ⟶ B
  u : Y ⟶ X i
  v : Y ⟶ X j
  hu : u ≫ f i = q
  hv : v ≫ f j = q
  p : Y ⟶ (sq i j).pullback
  hp : p ≫ (sq i j).p₁ = u
  hk : p ≫ (sq i j).p₂ = v
abbrev JFDSQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFDSQData C
abbrev JFDSQArrowOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}) (Y : C) (A B : F.obj (.mk (op Y))), A ⟶ B
open Classical in
noncomputable abbrev JFDSQPullOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQDiagramOf C) : JFDSQArrowOf C := ⟨S.F, S.Y, _, _, Pseudofunctor.DescentData'.pullHom' (F := S.F) (sq := S.sq) (obj := S.L) (obj' := S.R) (i₁ := S.i) (i₂ := S.j) S.h S.q S.u S.v S.hu S.hv⟩
open Classical in
noncomputable abbrev JFDSQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQDiagramOf C) : JFDSQArrowOf C := ⟨S.F, S.Y, _, _, Pseudofunctor.LocallyDiscreteOpToCat.pullHom (F := S.F) (M₁ := S.L S.i) (M₂ := S.R S.j) (f₁ := (S.sq S.i S.j).p₁) (f₂ := (S.sq S.i S.j).p₂) (S.h S.i S.j) S.p S.u S.v S.hp S.hk⟩
end OverlapPullbacks
section ModuleFunctorStructures
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFMLQLeftData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  V : JFCatSmallOf
  tensor : MonoidalCategory V
  src : let _ := tensor; MonoidalLeftAction V C
  tgt : let _ := tensor; MonoidalLeftAction V D
  F : C ⥤ D
abbrev JFMLQLeftProblemOf (C : Type) [Leanify.Types.SmallCategory C] := JFMLQLeftData C
open Classical in
noncomputable abbrev JFMLQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMLQLeftProblemOf C) : Prop := let _ := S.tensor; let _ := S.src; let _ := S.tgt; Nonempty (Functor.LeftLinear S.F S.V)
open Classical in
noncomputable abbrev JFMLQLaxLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMLQLeftProblemOf C) : Prop := let _ := S.tensor; let _ := S.src; let _ := S.tgt; Nonempty (Functor.LaxLeftLinear S.F S.V)
open Classical in
noncomputable abbrev JFMLQOplaxLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMLQLeftProblemOf C) : Prop := let _ := S.tensor; let _ := S.src; let _ := S.tgt; Nonempty (Functor.OplaxLeftLinear S.F S.V)
structure JFMLQRightData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  V : JFCatSmallOf
  tensor : MonoidalCategory V
  src : let _ := tensor; MonoidalRightAction V C
  tgt : let _ := tensor; MonoidalRightAction V D
  F : C ⥤ D
abbrev JFMLQRightProblemOf (C : Type) [Leanify.Types.SmallCategory C] := JFMLQRightData C
open Classical in
noncomputable abbrev JFMLQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMLQRightProblemOf C) : Prop := let _ := S.tensor; let _ := S.src; let _ := S.tgt; Nonempty (Functor.RightLinear S.F S.V)
open Classical in
noncomputable abbrev JFMLQLaxRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMLQRightProblemOf C) : Prop := let _ := S.tensor; let _ := S.src; let _ := S.tgt; Nonempty (Functor.LaxRightLinear S.F S.V)
open Classical in
noncomputable abbrev JFMLQOplaxRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMLQRightProblemOf C) : Prop := let _ := S.tensor; let _ := S.src; let _ := S.tgt; Nonempty (Functor.OplaxRightLinear S.F S.V)
end ModuleFunctorStructures
section LinearActionComponents
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
open scoped MonoidalLeftAction MonoidalRightAction
structure JFLCQLeftData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  V : JFCatSmallOf
  tensor : MonoidalCategory V
  src : let _ := tensor; MonoidalLeftAction V D
  tgt : let _ := tensor; MonoidalLeftAction V C
  F : D ⥤ C
  v : V
  d : D
structure JFLCQLeftValue (C : Type) [Leanify.Types.SmallCategory C] extends JFLCQLeftData C where
  lin : let _ := tensor; let _ := src; let _ := tgt; F.LeftLinear V
abbrev JFLCQLeftArgOf (C : Type) [Leanify.Types.SmallCategory C] := JFLCQLeftValue C
structure JFLCQLaxLeftValue (C : Type) [Leanify.Types.SmallCategory C] extends JFLCQLeftData C where
  lin : let _ := tensor; let _ := src; let _ := tgt; F.LaxLeftLinear V
abbrev JFLCQLaxLeftArgOf (C : Type) [Leanify.Types.SmallCategory C] := JFLCQLaxLeftValue C
structure JFLCQOplaxLeftValue (C : Type) [Leanify.Types.SmallCategory C] extends JFLCQLeftData C where
  lin : let _ := tensor; let _ := src; let _ := tgt; F.OplaxLeftLinear V
abbrev JFLCQOplaxLeftArgOf (C : Type) [Leanify.Types.SmallCategory C] := JFLCQOplaxLeftValue C
open Classical in
noncomputable abbrev JFLCQLeftLaxMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQLaxLeftArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.v ⊙ₗ S.F.obj S.d ⟶ S.F.obj (S.v ⊙ₗ S.d) := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; Functor.LaxLeftLinear.μₗ S.F S.v S.d
open Classical in
noncomputable abbrev JFLCQLeftOplaxMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQOplaxLeftArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.F.obj (S.v ⊙ₗ S.d) ⟶ S.v ⊙ₗ S.F.obj S.d := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; Functor.OplaxLeftLinear.δₗ S.F S.v S.d
open Classical in
noncomputable abbrev JFLCQLeftLaxEvalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQLeftArgOf C) : JFLCQLaxLeftArgOf C := ⟨S.toJFLCQLeftData, S.lin.toLaxLeftLinear⟩
open Classical in
noncomputable abbrev JFLCQLeftOplaxEvalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQLeftArgOf C) : JFLCQOplaxLeftArgOf C := ⟨S.toJFLCQLeftData, S.lin.toOplaxLeftLinear⟩
open Classical in
noncomputable abbrev JFLCQLeftHomOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQLeftArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.v ⊙ₗ S.F.obj S.d ⟶ S.F.obj (S.v ⊙ₗ S.d) := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; (Functor.LeftLinear.μₗIso S.F S.v S.d).hom
open Classical in
noncomputable abbrev JFLCQLeftInvOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQLeftArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.F.obj (S.v ⊙ₗ S.d) ⟶ S.v ⊙ₗ S.F.obj S.d := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; (Functor.LeftLinear.μₗIso S.F S.v S.d).inv
structure JFLCQRightData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  V : JFCatSmallOf
  tensor : MonoidalCategory V
  src : let _ := tensor; MonoidalRightAction V D
  tgt : let _ := tensor; MonoidalRightAction V C
  F : D ⥤ C
  v : V
  d : D
structure JFLCQRightValue (C : Type) [Leanify.Types.SmallCategory C] extends JFLCQRightData C where
  lin : let _ := tensor; let _ := src; let _ := tgt; F.RightLinear V
abbrev JFLCQRightArgOf (C : Type) [Leanify.Types.SmallCategory C] := JFLCQRightValue C
structure JFLCQLaxRightValue (C : Type) [Leanify.Types.SmallCategory C] extends JFLCQRightData C where
  lin : let _ := tensor; let _ := src; let _ := tgt; F.LaxRightLinear V
abbrev JFLCQLaxRightArgOf (C : Type) [Leanify.Types.SmallCategory C] := JFLCQLaxRightValue C
structure JFLCQOplaxRightValue (C : Type) [Leanify.Types.SmallCategory C] extends JFLCQRightData C where
  lin : let _ := tensor; let _ := src; let _ := tgt; F.OplaxRightLinear V
abbrev JFLCQOplaxRightArgOf (C : Type) [Leanify.Types.SmallCategory C] := JFLCQOplaxRightValue C
open Classical in
noncomputable abbrev JFLCQRightLaxMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQLaxRightArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.F.obj S.d ⊙ᵣ S.v ⟶ S.F.obj (S.d ⊙ᵣ S.v) := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; Functor.LaxRightLinear.μᵣ S.F S.d S.v
open Classical in
noncomputable abbrev JFLCQRightOplaxMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQOplaxRightArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.F.obj (S.d ⊙ᵣ S.v) ⟶ S.F.obj S.d ⊙ᵣ S.v := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; Functor.OplaxRightLinear.δᵣ S.F S.d S.v
open Classical in
noncomputable abbrev JFLCQRightLaxEvalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQRightArgOf C) : JFLCQLaxRightArgOf C := ⟨S.toJFLCQRightData, S.lin.toLaxRightLinear⟩
open Classical in
noncomputable abbrev JFLCQRightOplaxEvalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQRightArgOf C) : JFLCQOplaxRightArgOf C := ⟨S.toJFLCQRightData, S.lin.toOplaxRightLinear⟩
open Classical in
noncomputable abbrev JFLCQRightHomOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQRightArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.F.obj S.d ⊙ᵣ S.v ⟶ S.F.obj (S.d ⊙ᵣ S.v) := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; (Functor.RightLinear.μᵣIso S.F S.d S.v).hom
open Classical in
noncomputable abbrev JFLCQRightInvOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLCQRightArgOf C) : let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; S.F.obj (S.d ⊙ᵣ S.v) ⟶ S.F.obj S.d ⊙ᵣ S.v := let _ := S.tensor; let _ := S.src; let _ := S.tgt; let _ := S.lin; (Functor.RightLinear.μᵣIso S.F S.d S.v).inv
end LinearActionComponents
section CanonicalKanExtensions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPKQLeftProblemOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A D : JFCatSmallOf) (L : A ⥤ D) (F : A ⥤ C), PLift (Functor.HasPointwiseLeftKanExtension L F)
abbrev JFPKQLeftDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A D : JFCatSmallOf) (L : A ⥤ D) (F : A ⥤ C), Functor.LeftExtension L F
open Classical in
noncomputable abbrev JFPKQLeftBuildOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPKQLeftProblemOf C) : JFPKQLeftDiagramOf C := let _ := S.2.2.2.2.down; let L := S.2.2.1; let F := S.2.2.2.1; ⟨S.1,S.2.1,L,F,Functor.LeftExtension.mk (Functor.pointwiseLeftKanExtension L F) (Functor.pointwiseLeftKanExtensionUnit L F)⟩
open Classical in
noncomputable abbrev JFPKQLeftPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPKQLeftDiagramOf C) : Prop := Nonempty (S.2.2.2.2.IsPointwiseLeftKanExtension)
open Classical in
noncomputable abbrev JFPKQLeftUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPKQLeftDiagramOf C) : Prop := Nonempty (S.2.2.2.2.IsUniversal)
abbrev JFPKQRightProblemOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A D : JFCatSmallOf) (L : A ⥤ D) (F : A ⥤ C), PLift (Functor.HasPointwiseRightKanExtension L F)
abbrev JFPKQRightDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (A D : JFCatSmallOf) (L : A ⥤ D) (F : A ⥤ C), Functor.RightExtension L F
open Classical in
noncomputable abbrev JFPKQRightBuildOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPKQRightProblemOf C) : JFPKQRightDiagramOf C := let _ := S.2.2.2.2.down; let L := S.2.2.1; let F := S.2.2.2.1; ⟨S.1,S.2.1,L,F,Functor.RightExtension.mk (Functor.pointwiseRightKanExtension L F) (Functor.pointwiseRightKanExtensionCounit L F)⟩
open Classical in
noncomputable abbrev JFPKQRightPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPKQRightDiagramOf C) : Prop := Nonempty (S.2.2.2.2.IsPointwiseRightKanExtension)
open Classical in
noncomputable abbrev JFPKQRightUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPKQRightDiagramOf C) : Prop := Nonempty (S.2.2.2.2.IsUniversal)
end CanonicalKanExtensions
section KanPreservation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKPQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : JFCatSmallOf
  B : JFCatSmallOf
  D : JFCatSmallOf
  G : C ⥤ D
  F : A ⥤ C
  L : A ⥤ B
abbrev JFKPQProblemOf (C : Type) [Leanify.Types.SmallCategory C] := JFKPQData C
abbrev JFKPQPointedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ S : JFKPQData C, S.B
open Classical in
noncomputable abbrev JFKPQForgetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQPointedOf C) : JFKPQProblemOf C := S.1
open Classical in
noncomputable abbrev JFKPQLeftExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQProblemOf C) : Prop := Functor.HasPointwiseLeftKanExtension S.L S.F
open Classical in
noncomputable abbrev JFKPQLeftPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQProblemOf C) : Prop := Functor.PreservesPointwiseLeftKanExtension S.G S.F S.L
open Classical in
noncomputable abbrev JFKPQLeftGlobalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQProblemOf C) : Prop := Functor.PreservesLeftKanExtension S.G S.F S.L
open Classical in
noncomputable abbrev JFKPQLeftAtOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQPointedOf C) : Prop := Functor.PreservesPointwiseLeftKanExtensionAt S.1.G S.1.F S.1.L S.2
open Classical in
noncomputable abbrev JFKPQRightExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQProblemOf C) : Prop := Functor.HasPointwiseRightKanExtension S.L S.F
open Classical in
noncomputable abbrev JFKPQRightPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQProblemOf C) : Prop := Functor.PreservesPointwiseRightKanExtension S.G S.F S.L
open Classical in
noncomputable abbrev JFKPQRightGlobalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQProblemOf C) : Prop := Functor.PreservesRightKanExtension S.G S.F S.L
open Classical in
noncomputable abbrev JFKPQRightAtOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKPQPointedOf C) : Prop := Functor.PreservesPointwiseRightKanExtensionAt S.1.G S.1.F S.1.L S.2
end KanPreservation
section GradedTensorTests
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal
structure JFGTQLeftData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  I : Type
  add : AddMonoid I
  X : GradedObject I C
  Y : GradedObject I C
  Z : GradedObject I C
  inner : let _ := add; HasTensor X Y
  outer : let _ := add; let _ := inner; HasTensor (tensorObj X Y) Z
abbrev JFGTQLeftTripleOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFGTQLeftData C
open Classical in
noncomputable abbrev JFGTQLeftGoodOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFGTQLeftTripleOf C) : Prop := let _ := S.add; GradedObject.HasGoodTensor₁₂Tensor S.X S.Y S.Z
open Classical in
noncomputable abbrev JFGTQLeftExtOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFGTQLeftTripleOf C) : Prop := let _ := S.add; let _ := S.inner; let _ := S.outer; ∀ (l : S.I) (B : C) (f g : tensorObj (tensorObj S.X S.Y) S.Z l ⟶ B), (∀ (i j k : S.I) (h : i + j + k = l), ιTensorObj₃' S.X S.Y S.Z i j k l h ≫ f = ιTensorObj₃' S.X S.Y S.Z i j k l h ≫ g) → f = g
structure JFGTQRightData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  I : Type
  add : AddMonoid I
  X : GradedObject I C
  Y : GradedObject I C
  Z : GradedObject I C
  inner : let _ := add; HasTensor Y Z
  outer : let _ := add; let _ := inner; HasTensor X (tensorObj Y Z)
abbrev JFGTQRightTripleOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFGTQRightData C
open Classical in
noncomputable abbrev JFGTQRightGoodOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFGTQRightTripleOf C) : Prop := let _ := S.add; GradedObject.HasGoodTensorTensor₂₃ S.X S.Y S.Z
open Classical in
noncomputable abbrev JFGTQRightExtOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFGTQRightTripleOf C) : Prop := let _ := S.add; let _ := S.inner; let _ := S.outer; ∀ (l : S.I) (B : C) (f g : tensorObj S.X (tensorObj S.Y S.Z) l ⟶ B), (∀ (i j k : S.I) (h : i + j + k = l), ιTensorObj₃ S.X S.Y S.Z i j k l h ≫ f = ιTensorObj₃ S.X S.Y S.Z i j k l h ≫ g) → f = g
end GradedTensorTests
section TransfiniteShapes
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local instance] JFCellShape.lin JFCellShape.bot JFCellShape.succ JFCellShape.wf
abbrev JFTFQShapeOf := JFCellShape
open Classical in
noncomputable abbrev JFTFQStableOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) : Prop := MorphismProperty.IsStableUnderTransfiniteComposition.{0} (UMorphismPropertyOf W)
open Classical in
noncomputable abbrev JFTFQStableShapeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTFQShapeOf) (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderTransfiniteCompositionOfShape S.carrier
open Classical in
noncomputable abbrev JFTFQMapsOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFTFQShapeOf) : Set (ArrowsOf C) := USetOfMorphisms ((UMorphismPropertyOf W).transfiniteCompositionsOfShape S.carrier)
end TransfiniteShapes
section AccessibleFunctors
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFACQAccessibleOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := CategoryTheory.Functor.IsAccessible.{0} F
end AccessibleFunctors
section ChosenEndMaps
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCEQEndArrowOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf), ChosenEndsOfShape J C × (Σ F G : Jᵒᵖ ⥤ J ⥤ C, F ⟶ G)
open Classical in
noncomputable abbrev JFCEQEndSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQEndArrowOf C) : C := let _ := S.2.1; chosenEnd S.2.2.1
open Classical in
noncomputable abbrev JFCEQEndTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQEndArrowOf C) : C := let _ := S.2.1; chosenEnd S.2.2.2.1
open Classical in
noncomputable abbrev JFCEQEndIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQEndArrowOf C) : Prop := IsIso S.2.2.2.2
open Classical in
noncomputable abbrev JFCEQEndMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQEndArrowOf C) : JFCEQEndSourceOf S ⟶ JFCEQEndTargetOf S := let _ := S.2.1; chosenEnd.map S.2.2.2.2
abbrev JFCEQCoendArrowOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf), ChosenCoendsOfShape J C × (Σ F G : Jᵒᵖ ⥤ J ⥤ C, F ⟶ G)
open Classical in
noncomputable abbrev JFCEQCoendSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQCoendArrowOf C) : C := let _ := S.2.1; chosenCoend S.2.2.1
open Classical in
noncomputable abbrev JFCEQCoendTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQCoendArrowOf C) : C := let _ := S.2.1; chosenCoend S.2.2.2.1
open Classical in
noncomputable abbrev JFCEQCoendIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQCoendArrowOf C) : Prop := IsIso S.2.2.2.2
open Classical in
noncomputable abbrev JFCEQCoendMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCEQCoendArrowOf C) : JFCEQCoendSourceOf S ⟶ JFCEQCoendTargetOf S := let _ := S.2.1; chosenCoend.map S.2.2.2.2
end ChosenEndMaps
section BinaryFactorFunctors
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFBFQProductOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryProducts C] (X : C) : UFunctorOf C C := Limits.prod.functor.obj X
open Classical in
noncomputable abbrev JFBFQCoproductOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryCoproducts C] (X : C) : UFunctorOf C C := Limits.coprod.functor.obj X
end BinaryFactorFunctors
section InternalHomActions
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFIHQPreOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalClosed C] {X Y : C} (f : X ⟶ Y) (Z : C) : (ihom Y).obj Z ⟶ (ihom X).obj Z := (MonoidalClosed.internalHom.map f.op).app Z
open Classical in
noncomputable abbrev JFIHQPostOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [MonoidalClosed C] {X Y : C} (f : X ⟶ Y) (Z : C) : (ihom Z).obj X ⟶ (ihom Z).obj Y := (MonoidalClosed.internalHom.obj (Opposite.op Z)).map f
end InternalHomActions
section EndProjections
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFEPQBifunctorOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf), Jᵒᵖ ⥤ J ⥤ C
open Classical in
noncomputable abbrev JFEPQEndExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEPQBifunctorOf C) : Prop := HasEnd S.2
open Classical in
noncomputable abbrev JFEPQEndExtOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEPQBifunctorOf C) : Prop := ∃ h : HasEnd S.2, let _ := h; ∀ (X : C) (f g : X ⟶ end_ S.2), (∀ j, f ≫ end_.π S.2 j = g ≫ end_.π S.2 j) → f = g
open Classical in
noncomputable abbrev JFEPQCoendExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEPQBifunctorOf C) : Prop := HasCoend S.2
open Classical in
noncomputable abbrev JFEPQCoendExtOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEPQBifunctorOf C) : Prop := ∃ h : HasCoend S.2, let _ := h; ∀ (X : C) (f g : coend S.2 ⟶ X), (∀ j, coend.ι S.2 j ≫ f = coend.ι S.2 j ≫ g) → f = g
end EndProjections
section PairedDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPDQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : JFCatSmallOf
  J : JFCatSmallOf
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : I ⥤ D
  G : J ⥤ E
  T : D ⥤ E ⥤ C
abbrev JFPDQPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFPDQData C
open Classical in
noncomputable abbrev JFPDQLimitSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDQPairOf C) : Prop := HasLimit S.F ∧ HasLimit S.G
open Classical in
noncomputable abbrev JFPDQLimitPreservedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDQPairOf C) : Prop := PreservesLimit₂ S.F S.G S.T
open Classical in
noncomputable abbrev JFPDQLimitExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDQPairOf C) : Prop := HasLimit (Functor.uncurry.obj (Functor.whiskeringLeft₂ C |>.obj S.F |>.obj S.G |>.obj S.T))
open Classical in
noncomputable abbrev JFPDQColimitSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDQPairOf C) : Prop := HasColimit S.F ∧ HasColimit S.G
open Classical in
noncomputable abbrev JFPDQColimitPreservedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDQPairOf C) : Prop := PreservesColimit₂ S.F S.G S.T
open Classical in
noncomputable abbrev JFPDQColimitExistsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPDQPairOf C) : Prop := HasColimit (Functor.uncurry.obj (Functor.whiskeringLeft₂ C |>.obj S.F |>.obj S.G |>.obj S.T))
end PairedDiagrams
section SliceSieves
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSSQSieveOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (Y : Over X), Sieve Y
open Classical in
noncomputable abbrev JFSSQSieveUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSSQSieveOf C) : JFSieveOf C := ⟨S.2.1.left, Sieve.overEquiv S.2.1 S.2.2⟩
open Classical in
noncomputable abbrev JFSSQSieveTopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSSQSieveOf C) : Prop := S.2.2 = ⊤
open Classical in
noncomputable abbrev JFSSQSieveFullOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSieveOf C) : Prop := S.2 = ⊤
abbrev JFSSQPresieveOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (Y : Over X), Presieve Y
open Classical in
noncomputable abbrev JFSSQPresieveUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSSQPresieveOf C) : JFPresieveOf C := ⟨S.2.1.left, Presieve.overEquiv S.2.1 S.2.2⟩
open Classical in
noncomputable abbrev JFSSQPresieveTopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSSQPresieveOf C) : Prop := S.2.2 = ⊤
open Classical in
noncomputable abbrev JFSSQPresieveFullOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPresieveOf C) : Prop := S.2 = ⊤
end SliceSieves
section IteratedSlices
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFISQIteratedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (f : Over X), Over f
abbrev JFISQDomainOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (f : Over X), Over f.left
open Classical in
noncomputable abbrev JFISQFlattenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFISQIteratedOf C) : JFISQDomainOf C := ⟨S.1, S.2.1, (Over.iteratedSliceForward S.2.1).obj S.2.2⟩
open Classical in
noncomputable abbrev JFISQExpandOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFISQDomainOf C) : JFISQIteratedOf C := ⟨S.1, S.2.1, (Over.iteratedSliceBackward S.2.1).obj S.2.2⟩
open Classical in
noncomputable abbrev JFISQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFISQIteratedOf C) : Prop := Nonempty (S.2.2 ≅ (JFISQExpandOf (JFISQFlattenOf S)).2.2)
open Classical in
noncomputable abbrev JFISQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFISQDomainOf C) : Prop := Nonempty ((JFISQFlattenOf (JFISQExpandOf S)).2.2 ≅ S.2.2)
end IteratedSlices
section DisjointFunctorFamilies
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDFQComparisonOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (I : Type) (D : I → JFCatSmallOf), (∀ i, D i ⥤ C) × ((Σ i, D i) ⥤ C)
open Classical in
noncomputable abbrev JFDFQLocalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDFQComparisonOf C) : Prop := ∀ i, Nonempty (CategoryTheory.Sigma.incl i ⋙ S.2.2.2 ≅ S.2.2.1 i)
open Classical in
noncomputable abbrev JFDFQGlobalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDFQComparisonOf C) : Prop := Nonempty (S.2.2.2 ≅ CategoryTheory.Sigma.desc S.2.2.1)
end DisjointFunctorFamilies
section ClosedSieveSheaves
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCSQSubOf (C : Type) [Leanify.Types.SmallCategory C] := Subfunctor (Functor.sieves C)
open Classical in
noncomputable abbrev JFCSQClosedOf {C : Type} [Leanify.Types.SmallCategory C] (J : LZGrothendieckTopologyOf C) : JFCSQSubOf C := Functor.closedSieves J
open Classical in
noncomputable abbrev JFCSQSheafOf {C : Type} [Leanify.Types.SmallCategory C] (J : LZGrothendieckTopologyOf C) (S : JFCSQSubOf C) : Prop := Presieve.IsSheaf J S.toFunctor
end ClosedSieveSheaves
section UnderlyingQuiverMaps
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFUQQQuiverOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (G : UFunctorOf C D) (F : UFunctorOf C D) : Prop := F.toPrefunctor = G.toPrefunctor
open Classical in
noncomputable abbrev JFUQQReflexiveOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (G : UFunctorOf C D) (F : UFunctorOf C D) : Prop := F.toReflPrefunctor = G.toReflPrefunctor
end UnderlyingQuiverMaps
section OppositeDiagramMaps
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFODQCovOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : C ⥤ D), F ⟶ G
abbrev JFODQDualOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : Cᵒᵖ ⥤ Dᵒᵖ), F ⟶ G
abbrev JFODQContraOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : Cᵒᵖ ⥤ D), F ⟶ G
abbrev JFODQTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : C ⥤ Dᵒᵖ), F ⟶ G
open Classical in
noncomputable abbrev JFODQOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFODQCovOf C) : JFODQDualOf C := ⟨S.1, S.2.2.1.op, S.2.1.op, NatTrans.op S.2.2.2⟩
open Classical in
noncomputable abbrev JFODQUnopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFODQDualOf C) : JFODQCovOf C := ⟨S.1, S.2.2.1.unop, S.2.1.unop, NatTrans.unop S.2.2.2⟩
open Classical in
noncomputable abbrev JFODQLeftOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFODQTargetOf C) : JFODQContraOf C := ⟨S.1, S.2.2.1.leftOp, S.2.1.leftOp, NatTrans.leftOp S.2.2.2⟩
open Classical in
noncomputable abbrev JFODQRightOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFODQContraOf C) : JFODQTargetOf C := ⟨S.1, S.2.2.1.rightOp, S.2.1.rightOp, NatTrans.rightOp S.2.2.2⟩
end OppositeDiagramMaps
section FunctorEvaluationComparisons
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFFEQLimitOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J K : JFCatSmallOf), PLift (HasLimitsOfShape J C) × (J ⥤ K ⥤ C) × K
open Classical in
noncomputable abbrev JFFEQLimitObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFEQLimitOf C) : C := let _ := S.2.2.1.down; (limit S.2.2.2.1).obj S.2.2.2.2
open Classical in
noncomputable abbrev JFFEQLimitPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFEQLimitOf C) : C := let _ := S.2.2.1.down; limit (S.2.2.2.1 ⋙ (evaluation S.2.1 C).obj S.2.2.2.2)
open Classical in
noncomputable abbrev JFFEQLimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFEQLimitOf C) : JFFEQLimitObjectOf S ⟶ JFFEQLimitPointOf S := let _ := S.2.2.1.down; (limitObjIsoLimitCompEvaluation S.2.2.2.1 S.2.2.2.2).hom
abbrev JFFEQColimitOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J K : JFCatSmallOf), PLift (HasColimitsOfShape J C) × (J ⥤ K ⥤ C) × K
open Classical in
noncomputable abbrev JFFEQColimitObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFEQColimitOf C) : C := let _ := S.2.2.1.down; (colimit S.2.2.2.1).obj S.2.2.2.2
open Classical in
noncomputable abbrev JFFEQColimitPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFEQColimitOf C) : C := let _ := S.2.2.1.down; colimit (S.2.2.2.1 ⋙ (evaluation S.2.1 C).obj S.2.2.2.2)
open Classical in
noncomputable abbrev JFFEQColimitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFEQColimitOf C) : JFFEQColimitObjectOf S ⟶ JFFEQColimitPointOf S := let _ := S.2.2.1.down; (colimitObjIsoColimitCompEvaluation S.2.2.2.1 S.2.2.2.2).hom
end FunctorEvaluationComparisons
section TransposedCones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFTCQSourceConeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ C), Cone F
abbrev JFTCQSourceCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ C), Cocone F
abbrev JFTCQTargetConeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ Cᵒᵖ), Cone F
abbrev JFTCQTargetCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ Cᵒᵖ), Cocone F
open Classical in
noncomputable abbrev JFTCQSourceConeUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQSourceConeOf C) : Prop := Nonempty (IsLimit S.2.2)
open Classical in
noncomputable abbrev JFTCQSourceConeTransposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQSourceConeOf C) : JFTCQTargetCoconeOf C := ⟨S.1, S.2.1.rightOp, coconeRightOpOfCone S.2.2⟩
open Classical in
noncomputable abbrev JFTCQSourceCoconeUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQSourceCoconeOf C) : Prop := Nonempty (IsColimit S.2.2)
open Classical in
noncomputable abbrev JFTCQSourceCoconeTransposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQSourceCoconeOf C) : JFTCQTargetConeOf C := ⟨S.1, S.2.1.rightOp, coneRightOpOfCocone S.2.2⟩
open Classical in
noncomputable abbrev JFTCQTargetConeUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQTargetConeOf C) : Prop := Nonempty (IsLimit S.2.2)
open Classical in
noncomputable abbrev JFTCQTargetConeTransposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQTargetConeOf C) : JFTCQSourceCoconeOf C := ⟨S.1, S.2.1.leftOp, coconeLeftOpOfCone S.2.2⟩
open Classical in
noncomputable abbrev JFTCQTargetCoconeUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQTargetCoconeOf C) : Prop := Nonempty (IsColimit S.2.2)
open Classical in
noncomputable abbrev JFTCQTargetCoconeTransposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTCQTargetCoconeOf C) : JFTCQSourceConeOf C := ⟨S.1, S.2.1.leftOp, coneLeftOpOfCocone S.2.2⟩
end TransposedCones
section DayConvolutionSquares
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFDCQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  mono : MonoidalCategory D
  F : D ⥤ C
  G : D ⥤ C
  H : D ⥤ C
  K : D ⥤ C
  src : let _ := mono; DayConvolution F G
  tgt : let _ := mono; DayConvolution H K
  f : F ⟶ H
  g : G ⟶ K
  x : D
  y : D
abbrev JFDCQSquareOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFDCQData C
open Classical in
noncomputable abbrev JFDCQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCQSquareOf C) : (let _ := S.mono; S.src.convolution.obj (S.x ⊗ S.y)) ⟶ (let _ := S.mono; S.tgt.convolution.obj (S.x ⊗ S.y)) := let _ := S.mono; let _ := S.src; let _ := S.tgt; (DayConvolution.map S.f S.g).app (S.x ⊗ S.y)
open Classical in
noncomputable abbrev JFDCQUpperOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCQSquareOf C) : (S.F.obj S.x ⊗ S.G.obj S.y) ⟶ (let _ := S.mono; S.tgt.convolution.obj (S.x ⊗ S.y)) := let _ := S.mono; let _ := S.src; let _ := S.tgt; (DayConvolution.unit S.F S.G).app (S.x,S.y) ≫ JFDCQComparisonOf S
open Classical in
noncomputable abbrev JFDCQLowerOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCQSquareOf C) : (S.F.obj S.x ⊗ S.G.obj S.y) ⟶ (let _ := S.mono; S.tgt.convolution.obj (S.x ⊗ S.y)) := let _ := S.mono; let _ := S.src; let _ := S.tgt; (S.f.app S.x ⊗ₘ S.g.app S.y) ≫ (DayConvolution.unit S.H S.K).app (S.x,S.y)
end DayConvolutionSquares
section ProductsOfColimits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPCQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : I → JFCatSmallOf
  F : ∀ i, J i ⥤ C
  prods : HasProductsOfShape I C
  lims : ∀ i, HasColimit (F i)
  joint : let _ := prods; HasColimit (pointwiseProduct F)
  k : ∀ i, J i
  s : I
abbrev JFPCQProblemOf (C : Type) [Leanify.Types.SmallCategory C] := JFPCQData C
open Classical in
noncomputable abbrev JFPCQPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPCQProblemOf C) : C := let _ := S.prods; (pointwiseProduct S.F).obj S.k
open Classical in
noncomputable abbrev JFPCQSelectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPCQProblemOf C) : C := let _ := S.lims; colimit (S.F S.s)
open Classical in
noncomputable abbrev JFPCQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPCQProblemOf C) : JFPCQPointOf S ⟶ JFPCQSelectedOf S := let _ := S.prods; let _ := S.lims; let _ := S.joint; colimit.ι (pointwiseProduct S.F) S.k ≫ colimitPointwiseProductToProductColimit S.F ≫ Limits.Pi.π _ S.s
open Classical in
noncomputable abbrev JFPCQFactorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPCQProblemOf C) : JFPCQPointOf S ⟶ JFPCQSelectedOf S := let _ := S.prods; let _ := S.lims; Limits.Pi.π (fun i => (S.F i).obj (S.k i)) S.s ≫ colimit.ι (S.F S.s) (S.k S.s)
end ProductsOfColimits
section BicategoricalKanComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
structure JFBKQExtensionData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  d : C
  f : a ⟶ b
  g : a ⟶ c
  h : c ⟶ d
  given : HasLeftKanExtension f g
abbrev JFBKQExtensionOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBKQExtensionData C
open Classical in
noncomputable abbrev JFBKQExtensionCommutesOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKQExtensionOf C) : Prop := let _ := S.given; Lan.CommuteWith S.f S.g S.h
open Classical in
noncomputable abbrev JFBKQExtensionIsoOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKQExtensionOf C) : Prop := let _ := S.given; ∃ e : HasLeftKanExtension S.f (S.g ≫ S.h), let _ := e; Nonempty (lan S.f (S.g ≫ S.h) ≅ lan S.f S.g ≫ S.h)
structure JFBKQLiftData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  d : C
  f : b ⟶ a
  g : c ⟶ a
  h : d ⟶ c
  given : HasLeftKanLift f g
abbrev JFBKQLiftOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBKQLiftData C
open Classical in
noncomputable abbrev JFBKQLiftCommutesOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKQLiftOf C) : Prop := let _ := S.given; LanLift.CommuteWith S.f S.g S.h
open Classical in
noncomputable abbrev JFBKQLiftIsoOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKQLiftOf C) : Prop := let _ := S.given; ∃ e : HasLeftKanLift S.f (S.h ≫ S.g), let _ := e; Nonempty (lanLift S.f (S.h ≫ S.g) ≅ S.h ≫ lanLift S.f S.g)
end BicategoricalKanComparisons
section StructureArrowSlices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSAQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : C
  X : C
  Y : C
  sx : OverClass X B
  sy : OverClass Y B
  f : X ⟶ Y
  compat : let _ := sx; let _ := sy; HomIsOver f B
abbrev JFSAQOverOf (C : Type) [Leanify.Types.SmallCategory C] := JFSAQData C
open Classical in
noncomputable abbrev JFSAQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSAQOverOf C) : Prop := IsIso S.f
open Classical in
noncomputable abbrev JFSAQSliceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSAQOverOf C) : JFUAzOverOf C := let _ := S.sx; let _ := S.sy; have := S.compat; ⟨S.B, OverClass.asOver S.X S.B, OverClass.asOver S.Y S.B, OverClass.asOverHom S.B S.f⟩
open Classical in
noncomputable abbrev JFSAQIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUAzOverOf C) : Prop := @IsIso (Over S.1) _ S.2.1 S.2.2.1 S.2.2.2
end StructureArrowSlices
section SplitFunctorPairs
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSPQSplitOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {X Y : C} (g : X ⟶ Y) (F : UFunctorOf C D) (f : X ⟶ Y) : Prop := CategoryTheory.Functor.IsSplitPair F f g
open Classical in
noncomputable abbrev JFSPQCosplitOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] {X Y : C} (g : X ⟶ Y) (F : UFunctorOf C D) (f : X ⟶ Y) : Prop := CategoryTheory.Functor.IsCosplitPair F f g
end SplitFunctorPairs
section VertexExtensions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFVEQConeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cone F
abbrev JFVEQInitialOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf), WithInitial J ⥤ C
open Classical in
noncomputable abbrev JFVEQConeLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVEQConeOf C) : JFVEQInitialOf C := ⟨S.1, WithInitial.lift S.2.1 S.2.2.π.app (fun _ _ f => S.2.2.w f)⟩
open Classical in
noncomputable abbrev JFVEQConeRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVEQConeOf C) : Prop := Nonempty (WithInitial.incl ⋙ (JFVEQConeLiftOf S).2 ≅ S.2.1)
abbrev JFVEQCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cocone F
abbrev JFVEQTerminalOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf), WithTerminal J ⥤ C
open Classical in
noncomputable abbrev JFVEQCoconeLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVEQCoconeOf C) : JFVEQTerminalOf C := ⟨S.1, WithTerminal.lift S.2.1 S.2.2.ι.app (fun _ _ f => S.2.2.w f)⟩
open Classical in
noncomputable abbrev JFVEQCoconeRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVEQCoconeOf C) : Prop := Nonempty (WithTerminal.incl ⋙ (JFVEQCoconeLiftOf S).2 ≅ S.2.1)
end VertexExtensions
section OppositeConeObjects
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOCQInitialOf (C : Type) [Leanify.Types.SmallCategory C] := WithInitial C
abbrev JFOCQInitialDualObjectOf (C : Type) [Leanify.Types.SmallCategory C] := WithTerminal Cᵒᵖ
open Classical in
noncomputable abbrev JFOCQInitialDualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOCQInitialOf C) : JFOCQInitialDualObjectOf C := (WithInitial.opEquiv (C := C)).functor.obj (op S)
open Classical in
noncomputable abbrev JFOCQInitialRecoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOCQInitialDualObjectOf C) : JFOCQInitialOf C := ((WithInitial.opEquiv (C := C)).inverse.obj S).unop
abbrev JFOCQTerminalOf (C : Type) [Leanify.Types.SmallCategory C] := WithTerminal C
abbrev JFOCQTerminalDualObjectOf (C : Type) [Leanify.Types.SmallCategory C] := WithInitial Cᵒᵖ
open Classical in
noncomputable abbrev JFOCQTerminalDualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOCQTerminalOf C) : JFOCQTerminalDualObjectOf C := (WithTerminal.opEquiv (C := C)).functor.obj (op S)
open Classical in
noncomputable abbrev JFOCQTerminalRecoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOCQTerminalDualObjectOf C) : JFOCQTerminalOf C := ((WithTerminal.opEquiv (C := C)).inverse.obj S).unop
end OppositeConeObjects
section ProductValuedFunctors
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPVQFunctorsOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf), (C ⥤ D) × (C ⥤ E)
abbrev JFPVQFunctorOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf), C ⥤ D × E
open Classical in
noncomputable abbrev JFPVQPairOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPVQFunctorsOf C) : JFPVQFunctorOf C := ⟨S.1, S.2.1, (prodFunctorToFunctorProd C S.1 S.2.1).obj S.2.2⟩
open Classical in
noncomputable abbrev JFPVQProjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPVQFunctorOf C) : JFPVQFunctorsOf C := ⟨S.1, S.2.1, (functorProdToProdFunctor C S.1 S.2.1).obj S.2.2⟩
open Classical in
noncomputable abbrev JFPVQUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPVQFunctorsOf C) : Prop := Nonempty (S.2.2 ≅ (JFPVQProjectOf (JFPVQPairOf S)).2.2)
open Classical in
noncomputable abbrev JFPVQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPVQFunctorOf C) : Prop := Nonempty ((JFPVQPairOf (JFPVQProjectOf S)).2.2 ≅ S.2.2)
end ProductValuedFunctors
section RepresentingCones
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFRCQConesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := ∃ X : D, Nonempty (F.cones.RepresentableBy X)
open Classical in
noncomputable abbrev JFRCQCoconesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := ∃ X : D, Nonempty (F.cocones.CorepresentableBy X)
end RepresentingCones
section DualDiagramSquares
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDSQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] := CategoryTheory.Square C
abbrev JFDSQOppositeOf (C : Type) [Leanify.Types.SmallCategory C] := CategoryTheory.Square Cᵒᵖ
open Classical in
noncomputable abbrev JFDSQForwardDualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQOriginalOf C) : JFDSQOppositeOf C := CategoryTheory.Square.op S
open Classical in
noncomputable abbrev JFDSQForwardPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQOriginalOf C) : Prop := CategoryTheory.Square.IsPullback S
open Classical in
noncomputable abbrev JFDSQForwardPushoutOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQOriginalOf C) : Prop := CategoryTheory.Square.IsPushout S
open Classical in
noncomputable abbrev JFDSQBackwardDualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQOppositeOf C) : JFDSQOriginalOf C := CategoryTheory.Square.unop S
open Classical in
noncomputable abbrev JFDSQBackwardPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQOppositeOf C) : Prop := CategoryTheory.Square.IsPullback S
open Classical in
noncomputable abbrev JFDSQBackwardPushoutOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDSQOppositeOf C) : Prop := CategoryTheory.Square.IsPushout S
end DualDiagramSquares
section DoubleReversal
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
abbrev JFDRQObjectOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := MonoidalOpposite (MonoidalOpposite C)
open Classical in
noncomputable abbrev JFDRQReverseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (X : C) : JFDRQObjectOf C := (MonoidalOpposite.mopMopEquivalence C).inverse.obj X
open Classical in
noncomputable abbrev JFDRQRestoreOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDRQObjectOf C) : C := (MonoidalOpposite.mopMopEquivalence C).functor.obj S
open Classical in
noncomputable abbrev JFDRQTensorOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDRQObjectOf C) (T : JFDRQObjectOf C) : JFDRQObjectOf C := S ⊗ T
end DoubleReversal
section FunctorCurrying
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
abbrev JFFCQBinaryOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G H : C ⥤ Type, F ⊗ G ⟶ H
abbrev JFFCQCurriedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G H : C ⥤ Type, G ⟶ F.functorHom H
open Classical in
noncomputable abbrev JFFCQCurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCQBinaryOf C) : JFFCQCurriedOf C := ⟨S.1, S.2.1, S.2.2.1, (FunctorToTypes.functorHomEquiv S.1 S.2.1 S.2.2.1).symm S.2.2.2⟩
open Classical in
noncomputable abbrev JFFCQUncurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFCQCurriedOf C) : JFFCQBinaryOf C := ⟨S.1, S.2.1, S.2.2.1, (FunctorToTypes.functorHomEquiv S.1 S.2.1 S.2.2.1) S.2.2.2⟩
end FunctorCurrying
section ParametrizedCurrying
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPXQArrowOf (C D : Type) [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] := Σ (F G : UFunctorOf C D) (A : C ⥤ Type), A ⟶ F.functorHom G
open Classical in
noncomputable abbrev JFPXQArrowFromOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (X : UFunctorOf C D) (S : JFPXQArrowOf C D) : Prop := S.1 = X
open Classical in
noncomputable abbrev JFPXQArrowToOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (X : UFunctorOf C D) (S : JFPXQArrowOf C D) : Prop := S.2.1 = X
open Classical in
noncomputable abbrev JFPXQEncodeOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFEnParamOf C D) : JFPXQArrowOf C D := ⟨S.1, S.2.1, S.2.2.1, (Functor.functorHomEquiv S.1 S.2.1 S.2.2.1).symm S.2.2.2⟩
open Classical in
noncomputable abbrev JFPXQDecodeOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPXQArrowOf C D) : JFEnParamOf C D := ⟨S.1, S.2.1, S.2.2.1, (Functor.functorHomEquiv S.1 S.2.1 S.2.2.1) S.2.2.2⟩
end ParametrizedCurrying
section SpectralEndpoints
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSEQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : Type
  ord : Preorder I
  X : let _ := ord; Abelian.SpectralObject C I
abbrev JFSEQSpectralOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSEQData C
open Classical in
noncomputable abbrev JFSEQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSEQSpectralOf C) : Prop := let _ := S.ord; ∀ (a b d e f g : S.I) (i : a ≤ b) (j : b ≤ d) (k : d ≤ e) (l : e ≤ f) (m : f ≤ g) (u v w : ℤ) (r : u + 1 = v) (s : v + 1 = w), S.X.mapFourδ₁Toδ₀' a b e f g i (j.trans k) l m u v w r s ≫ S.X.mapFourδ₁Toδ₀' b d e f g j k l m u v w r s = S.X.mapFourδ₁Toδ₀' a d e f g (i.trans j) k l m u v w r s
open Classical in
noncomputable abbrev JFSEQLastOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSEQSpectralOf C) : Prop := let _ := S.ord; ∀ (a b d e f g : S.I) (i : a ≤ b) (j : b ≤ d) (k : d ≤ e) (l : e ≤ f) (m : f ≤ g) (u v w : ℤ) (r : u + 1 = v) (s : v + 1 = w), S.X.mapFourδ₄Toδ₃' a b d e f i j k l u v w r s ≫ S.X.mapFourδ₄Toδ₃' a b d f g i j (k.trans l) m u v w r s = S.X.mapFourδ₄Toδ₃' a b d e g i j k (l.trans m) u v w r s
open Classical in
noncomputable abbrev JFSEQCommuteOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSEQSpectralOf C) : Prop := let _ := S.ord; ∀ (a b d e f g : S.I) (i : a ≤ b) (j : b ≤ d) (k : d ≤ e) (l : e ≤ f) (m : f ≤ g) (u v w : ℤ) (r : u + 1 = v) (s : v + 1 = w), S.X.mapFourδ₁Toδ₀' a b d e f i j k l u v w r s ≫ S.X.mapFourδ₄Toδ₃' b d e f g j k l m u v w r s = S.X.mapFourδ₄Toδ₃' a d e f g (i.trans j) k l m u v w r s ≫ S.X.mapFourδ₁Toδ₀' a b d e g i j k (l.trans m) u v w r s
end SpectralEndpoints
section CompositeSinks
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSKQNestedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (E : PreZeroHypercover.{0} X), ∀ i, PreZeroHypercover.{0} (E.X i)
open Classical in
noncomputable abbrev JFSKQOuterOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSKQNestedOf C) : JFMorFamilyOf C := ⟨S.1, S.2.1⟩
open Classical in
noncomputable abbrev JFSKQComposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSKQNestedOf C) : JFMorFamilyOf C := ⟨S.1, S.2.1.bind S.2.2⟩
open Classical in
noncomputable abbrev JFSKQRefineOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSKQNestedOf C) : JBRefinementOf C := ⟨S.1, S.2.1.bind S.2.2, S.2.1, ⟨fun i => i.1, fun i => (S.2.2 i.1).f i.2, fun _ => rfl⟩⟩
end CompositeSinks
section KaroubiComplexes
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
abbrev JFKCQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := Σ (I : Type) (c : ComplexShape I), Karoubi (HomologicalComplex C c)
abbrev JFKCQDerivedOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := Σ (I : Type) (c : ComplexShape I), HomologicalComplex (Karoubi C) c
open Classical in
noncomputable abbrev JFKCQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKCQOriginalOf C) : JFKCQDerivedOf C := ⟨S.1, S.2.1, KaroubiHomologicalComplexEquivalence.functor.obj S.2.2⟩
open Classical in
noncomputable abbrev JFKCQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKCQDerivedOf C) : JFKCQOriginalOf C := ⟨S.1, S.2.1, KaroubiHomologicalComplexEquivalence.inverse.obj S.2.2⟩
open Classical in
noncomputable abbrev JFKCQUnitOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKCQOriginalOf C) : Prop := Nonempty (S.2.2 ≅ (JFKCQBackwardOf (JFKCQForwardOf S)).2.2)
open Classical in
noncomputable abbrev JFKCQCounitOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKCQDerivedOf C) : Prop := Nonempty ((JFKCQForwardOf (JFKCQBackwardOf S)).2.2 ≅ S.2.2)
end KaroubiComplexes
section HomologyBoundaryMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHBQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : Type
  c : ComplexShape I
  T : ShortComplex (HomologicalComplex C c)
  ex : T.ShortExact
  i : I
  j : I
  rel : c.Rel i j
abbrev JFHBQProblemOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFHBQData C
open Classical in
noncomputable abbrev JFHBQSourceOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHBQProblemOf C) : Prop := IsZero (S.T.X₂.homology S.i)
open Classical in
noncomputable abbrev JFHBQTargetOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHBQProblemOf C) : Prop := IsZero (S.T.X₂.homology S.j)
open Classical in
noncomputable abbrev JFHBQBoundaryOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFHBQProblemOf C) : S.T.X₃.homology S.i ⟶ S.T.X₁.homology S.j := S.ex.δ S.i S.j S.rel
end HomologyBoundaryMaps
section ConcreteForgetfulness
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFCFXCompatibleOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallConcreteCategory C] [Leanify.Types.SmallCategory D] [Leanify.Types.SmallConcreteCategory D] (F : UFunctorOf C D) : Prop := ∃ t : HasForget₂ C D, let _ := t; HasForget₂.forget₂ = F
end ConcreteForgetfulness
section SmallCategoryCopies
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFCCQCopyOf (A : JFCatSmallOf) : JFCatSmallOf := Cat.asSmallFunctor.{0,0,0}.obj A
open Classical in
noncomputable abbrev JFCCQEquivalentOf (A : JFCatSmallOf) (B : JFCatSmallOf) : Prop := Nonempty (B ≌ A)
end SmallCategoryCopies
section PathFunctorComposition
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPFQSmallOf := Σ (A B D : JFCatSmallOf), (A ⟶ B) × (B ⟶ D)
abbrev JFPFQQuiverOf := Σ (A B D : Quiv.{0,0}), _root_.Prefunctor A B × _root_.Prefunctor B D
open Classical in
noncomputable abbrev JFPFQUnderlyingOf (S : JFPFQSmallOf) : JFPFQQuiverOf := let F := ReflQuiv.forget ⋙ ReflQuiv.forgetToQuiv; ⟨F.obj S.1, F.obj S.2.1, F.obj S.2.2.1, CategoryTheory.Prefunctor.ofQuivHom (F.map S.2.2.2.1), CategoryTheory.Prefunctor.ofQuivHom (F.map S.2.2.2.2)⟩
open Classical in
noncomputable abbrev JFPFQCompositeOf (S : JFPFQQuiverOf) : Prop := let f := S.2.2.2.1; let g := S.2.2.2.2; Cat.freeMap (f.comp g) = Cat.freeMap f ⋙ Cat.freeMap g
end PathFunctorComposition
section EquivalenceCancellation
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFEZQcUnitOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf) (_ : D ≌ E) (_ : D ⥤ C), D
open Classical in
noncomputable abbrev JFEZQcUnitCancelOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEZQcUnitOf C) : S.2.2.2.1.obj (S.2.2.1.inverse.obj (S.2.2.1.functor.obj S.2.2.2.2)) ⟶ S.2.2.2.1.obj S.2.2.2.2 := (S.2.2.1.funInvIdAssoc S.2.2.2.1).hom.app S.2.2.2.2
open Classical in
noncomputable abbrev JFEZQcUnitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEZQcUnitOf C) : S.2.2.2.1.obj (S.2.2.1.inverse.obj (S.2.2.1.functor.obj S.2.2.2.2)) ⟶ S.2.2.2.1.obj S.2.2.2.2 := S.2.2.2.1.map (S.2.2.1.unitInv.app S.2.2.2.2)
abbrev JFEZQcCounitOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D E : JFCatSmallOf) (_ : D ≌ E) (_ : E ⥤ C), E
open Classical in
noncomputable abbrev JFEZQcCounitCancelOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEZQcCounitOf C) : S.2.2.2.1.obj (S.2.2.1.functor.obj (S.2.2.1.inverse.obj S.2.2.2.2)) ⟶ S.2.2.2.1.obj S.2.2.2.2 := (S.2.2.1.invFunIdAssoc S.2.2.2.1).hom.app S.2.2.2.2
open Classical in
noncomputable abbrev JFEZQcCounitMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEZQcCounitOf C) : S.2.2.2.1.obj (S.2.2.1.functor.obj (S.2.2.1.inverse.obj S.2.2.2.2)) ⟶ S.2.2.2.1.obj S.2.2.2.2 := S.2.2.2.1.map (S.2.2.1.counit.app S.2.2.2.2)
end EquivalenceCancellation
section IsomorphismsInProducts
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIPQPairOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (X Y : C) (A B : D), (X ≅ Y) × (A ≅ B)
abbrev JFIPQCombinedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (X Y : C) (A B : D), ((X,A) ≅ (Y,B))
open Classical in
noncomputable abbrev JFIPQProductOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIPQPairOf C) : JFIPQCombinedOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, Iso.prod S.2.2.2.2.2.1 S.2.2.2.2.2.2⟩
open Classical in
noncomputable abbrev JFIPQProjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIPQCombinedOf C) : JFIPQPairOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, (CategoryTheory.Prod.fst C S.1).mapIso S.2.2.2.2.2, (CategoryTheory.Prod.snd C S.1).mapIso S.2.2.2.2.2⟩
end IsomorphismsInProducts
section AdjointUniqueness
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFAUQLeftOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : D ⥤ C) (H : C ⥤ D), (F ⊣ H) × (G ⊣ H)
open Classical in
noncomputable abbrev JFAUQLeftUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAUQLeftOf C) : Prop := let a := S.2.2.2.2.1; let b := S.2.2.2.2.2; let e := (Adjunction.leftAdjointUniq a b).hom; a.unit ≫ Functor.whiskerRight e S.2.2.2.1 = b.unit
open Classical in
noncomputable abbrev JFAUQLeftCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAUQLeftOf C) : Prop := let a := S.2.2.2.2.1; let b := S.2.2.2.2.2; let e := (Adjunction.leftAdjointUniq a b).hom; Functor.whiskerLeft S.2.2.2.1 e ≫ b.counit = a.counit
abbrev JFAUQRightOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : D ⥤ C) (H : C ⥤ D), (H ⊣ F) × (H ⊣ G)
open Classical in
noncomputable abbrev JFAUQRightUnitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAUQRightOf C) : Prop := let a := S.2.2.2.2.1; let b := S.2.2.2.2.2; let e := (Adjunction.rightAdjointUniq a b).hom; a.unit ≫ Functor.whiskerLeft S.2.2.2.1 e = b.unit
open Classical in
noncomputable abbrev JFAUQRightCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAUQRightOf C) : Prop := let a := S.2.2.2.2.1; let b := S.2.2.2.2.2; let e := (Adjunction.rightAdjointUniq a b).hom; Functor.whiskerRight e S.2.2.2.1 ≫ b.counit = a.counit
end AdjointUniqueness
section ProductStability
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPSQProductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : I → C
  f : ∀ i, X i ⟶ Y i
  sh : HasProductsOfShape I C
abbrev JFPSQProductOf (C : Type) [Leanify.Types.SmallCategory C] := JFPSQProductData C
open Classical in
noncomputable abbrev JFPSQProductStableOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSQProductOf C) (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderProductsOfShape S.I
open Classical in
noncomputable abbrev JFPSQProductComponentOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFPSQProductOf C) : Prop := ∀ i, UMorphismPropertyOf W (S.f i)
open Classical in
noncomputable abbrev JFPSQProductArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSQProductOf C) : (let _ := S.sh; (Limits.Pi.functor S.I).obj S.X) ⟶ (let _ := S.sh; (Limits.Pi.functor S.I).obj S.Y) := let _ := S.sh; (Limits.Pi.functor S.I).map (X := S.X) (Y := S.Y) S.f
structure JFPSQCoproductData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : I → C
  f : ∀ i, X i ⟶ Y i
  sh : HasCoproductsOfShape I C
abbrev JFPSQCoproductOf (C : Type) [Leanify.Types.SmallCategory C] := JFPSQCoproductData C
open Classical in
noncomputable abbrev JFPSQCoproductStableOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSQCoproductOf C) (W : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf W).IsStableUnderCoproductsOfShape S.I
open Classical in
noncomputable abbrev JFPSQCoproductComponentOf {C : Type} [Leanify.Types.SmallCategory C] (W : Set (ArrowsOf C)) (S : JFPSQCoproductOf C) : Prop := ∀ i, UMorphismPropertyOf W (S.f i)
open Classical in
noncomputable abbrev JFPSQCoproductArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSQCoproductOf C) : (let _ := S.sh; (Limits.Sigma.functor S.I).obj S.X) ⟶ (let _ := S.sh; (Limits.Sigma.functor S.I).obj S.Y) := let _ := S.sh; (Limits.Sigma.functor S.I).map (X := S.X) (Y := S.Y) S.f
end ProductStability
section InitialSegmentColimits
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFICQPreservesOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (J : JCLinOrdOf) (F : UFunctorOf C D) : Prop := PreservesWellOrderContinuousOfShape J F
end InitialSegmentColimits
section FullFunctorLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFLQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : C ⥤ D
  full : F.Full
  X : C
  Y : C
  f : F.obj X ⟶ F.obj Y
abbrev JFFLQProblemOf (C : Type) [Leanify.Types.SmallCategory C] := JFFLQData C
open Classical in
noncomputable abbrev JFFLQArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFLQProblemOf C) : S.X ⟶ S.Y := let _ := S.full; S.F.preimage S.f
open Classical in
noncomputable abbrev JFFLQSolvedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFLQProblemOf C) : Prop := S.F.map (JFFLQArrowOf S) = S.f
open Classical in
noncomputable abbrev JFFLQFaithfulOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFLQProblemOf C) : Prop := S.F.Faithful
open Classical in
noncomputable abbrev JFFLQUniqueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFLQProblemOf C) : Prop := ∃! g : S.X ⟶ S.Y, S.F.map g = S.f
end FullFunctorLifts
section PreorderFunctors
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPOQDiagramOf := Σ X Y : Preord.{0}, X ⥤ Y
open Classical in
noncomputable abbrev JFPOQFunctorOf (S : JFOArPreordOf) : JFPOQDiagramOf := ⟨S.1, S.2.1, OrderHom.toFunctor S.2.2.hom'⟩
open Classical in
noncomputable abbrev JFPOQOrderOf (S : JFPOQDiagramOf) : JFOArPreordOf := ⟨S.1, S.2.1, Preord.ofHom S.2.2.toOrderHom⟩
end PreorderFunctors
section ConeReindexing
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCRQConeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J K : JFCatSmallOf) (F : J ⥤ C) (_ : K ⥤ J), Cone F
open Classical in
noncomputable abbrev JFCRQConeShapeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRQConeOf C) : Prop := Functor.Initial S.2.2.2.1
open Classical in
noncomputable abbrev JFCRQConeBeforeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRQConeOf C) : Prop := Nonempty (IsLimit S.2.2.2.2)
open Classical in
noncomputable abbrev JFCRQConeAfterOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRQConeOf C) : Prop := Nonempty (IsLimit ((Cone.whiskering S.2.2.2.1).obj S.2.2.2.2))
abbrev JFCRQCoconeOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J K : JFCatSmallOf) (F : J ⥤ C) (_ : K ⥤ J), Cocone F
open Classical in
noncomputable abbrev JFCRQCoconeShapeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRQCoconeOf C) : Prop := Functor.Final S.2.2.2.1
open Classical in
noncomputable abbrev JFCRQCoconeBeforeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRQCoconeOf C) : Prop := Nonempty (IsColimit S.2.2.2.2)
open Classical in
noncomputable abbrev JFCRQCoconeAfterOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCRQCoconeOf C) : Prop := Nonempty (IsColimit ((Cocone.whiskering S.2.2.2.1).obj S.2.2.2.2))
end ConeReindexing
section DualProductMaps
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFDPQProductOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasBinaryProducts C] (X : C) (Y : C) : Limits.prod X Y ⟶ (Limits.coprod (op X) (op Y)).unop := (Limits.opProdIsoCoprod X Y).inv.unop
open Classical in
noncomputable abbrev JFDPQBiproductOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] [Limits.HasBinaryBiproducts C] (X : C) (Y : C) : Limits.biprod X Y ⟶ (Limits.biprod (op X) (op Y)).unop := (Limits.biprod.opIso X Y).inv.unop
end DualProductMaps
section SingleDegreeMaps
open CategoryTheory CategoryTheory.Limits Opposite
open Classical
abbrev JFSDQPointOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasInitial C] := Σ I : Type, I × C
open Classical in
noncomputable abbrev JFSDQEvaluationOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasInitial C] (S : JFSDQPointOf C) : JDSingleOf S.2.1 S.2.2 S.2.1 ⟶ S.2.2 := (GradedObject.singleObjApplyIso S.2.1 S.2.2).hom
open Classical in
noncomputable abbrev JFSDQEmbeddingOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasInitial C] (S : JFSDQPointOf C) : S.2.2 ⟶ JDSingleOf S.2.1 S.2.2 S.2.1 := (GradedObject.singleObjApplyIso S.2.1 S.2.2).inv
end SingleDegreeMaps
section GradedBifunctorMaps
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GradedObject
structure JFGBQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ E ⥤ C
  I : Type
  J : Type
  K : Type
  p : I × J → K
  X : GradedObject I D
  Y : GradedObject I D
  U : GradedObject J E
  V : GradedObject J E
  f : X ⟶ Y
  g : U ⟶ V
  src : HasMap (((mapBifunctor F I J).obj X).obj U) p
  tgt : HasMap (((mapBifunctor F I J).obj Y).obj V) p
  k : K
abbrev JFGBQComparisonOf (C : Type) [Leanify.Types.SmallCategory C] := JFGBQData C
open Classical in
noncomputable abbrev JFGBQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGBQComparisonOf C) : C := let _ := S.src; mapBifunctorMapObj S.F S.p S.X S.U S.k
open Classical in
noncomputable abbrev JFGBQTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGBQComparisonOf C) : C := let _ := S.tgt; mapBifunctorMapObj S.F S.p S.Y S.V S.k
open Classical in
noncomputable abbrev JFGBQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGBQComparisonOf C) : JFGBQSourceOf S ⟶ JFGBQTargetOf S := let _ := S.src; let _ := S.tgt; mapBifunctorMapMap S.F S.p S.f S.g S.k
open Classical in
noncomputable abbrev JFGBQCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGBQComparisonOf C) : Prop := let _ := S.src; let _ := S.tgt; ∀ (i : S.I) (j : S.J) (h : S.p (i,j) = S.k), ιMapBifunctorMapObj S.F S.p S.X S.U i j S.k h ≫ JFGBQMapOf S = (S.F.map (S.f i)).app (S.U j) ≫ (S.F.obj (S.Y i)).map (S.g j) ≫ ιMapBifunctorMapObj S.F S.p S.Y S.V i j S.k h
end GradedBifunctorMaps
section RestrictedStageMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRSQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JCLinOrdOf
  i : J
  j : J
  F : Set.Iic j ⥤ C
  bound : i ≤ j
  x : Set.Iio i
  y : Set.Iio i
  xy : x ≤ y
abbrev JFRSQProblemOf (C : Type) [Leanify.Types.SmallCategory C] := JFRSQData C
open Classical in
noncomputable abbrev JFRSQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRSQProblemOf C) : S.F.obj ⟨S.x.1, S.x.2.le.trans S.bound⟩ ⟶ S.F.obj ⟨S.y.1, S.y.2.le.trans S.bound⟩ := (SmallObject.SuccStruct.arrowMap S.F S.x.1 S.y.1 S.xy (S.y.2.le.trans S.bound)).hom
open Classical in
noncomputable abbrev JFRSQOpenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRSQProblemOf C) : S.F.obj ⟨S.x.1, S.x.2.le.trans S.bound⟩ ⟶ S.F.obj ⟨S.y.1, S.y.2.le.trans S.bound⟩ := (SmallObject.restrictionLT S.F S.bound).map (homOfLE S.xy)
open Classical in
noncomputable abbrev JFRSQClosedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRSQProblemOf C) : S.F.obj ⟨S.x.1, S.x.2.le.trans S.bound⟩ ⟶ S.F.obj ⟨S.y.1, S.y.2.le.trans S.bound⟩ := (SmallObject.SuccStruct.arrowMap (SmallObject.restrictionLE S.F S.bound) S.x.1 S.y.1 S.xy S.y.2.le).hom
end RestrictedStageMaps
section WhiskeredIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
structure JFWIQLeftData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  h : a ⟶ b
  f : b ⟶ c
  g : b ⟶ c
  iso : f ≅ g
abbrev JFWIQLeftDataIndexOf (C : Type) [Leanify.Types.SmallBicategory C] := JFWIQLeftData C
open Classical in
noncomputable abbrev JFWIQLeftOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFWIQLeftDataIndexOf C) : Prop := Bicategory.whiskerLeftIso S.h S.iso = ((Bicategory.precomposing S.a S.b S.c).obj S.h).mapIso S.iso
structure JFWIQRightData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  h : b ⟶ c
  f : a ⟶ b
  g : a ⟶ b
  iso : f ≅ g
abbrev JFWIQRightDataIndexOf (C : Type) [Leanify.Types.SmallBicategory C] := JFWIQRightData C
open Classical in
noncomputable abbrev JFWIQRightOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFWIQRightDataIndexOf C) : Prop := Bicategory.whiskerRightIso S.iso S.h = ((Bicategory.postcomposing S.a S.b S.c).obj S.h).mapIso S.iso
open Classical in
noncomputable abbrev JFWIQTriangleOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKAdjOf C) : Prop := Bicategory.rightZigzag S.2.2.adj.unit S.2.2.adj.counit = (ρ_ S.2.2.r).hom ≫ (λ_ S.2.2.r).inv
end WhiskeredIsomorphisms
section ColimitIdentifications
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCIQPairOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (F : C ⥤ Type), (Σ j, F.obj j) × (Σ j, F.obj j)
open Classical in
noncomputable abbrev JFCIQStepOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCIQPairOf C) : Prop := S.1.ColimitTypeRel S.2.1 S.2.2
open Classical in
noncomputable abbrev JFCIQZigzagOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCIQPairOf C) : Prop := Relation.EqvGen S.1.ColimitTypeRel S.2.1 S.2.2
open Classical in
noncomputable abbrev JFCIQIdentifyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCIQPairOf C) : Prop := S.1.ιColimitType S.2.1.1 S.2.1.2 = S.1.ιColimitType S.2.2.1 S.2.2.2
end ColimitIdentifications
section OppositeDiagramIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDIQbCovOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : C ⥤ D), F ≅ G
abbrev JFDIQbDualOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : Cᵒᵖ ⥤ Dᵒᵖ), F ≅ G
abbrev JFDIQbContraOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : Cᵒᵖ ⥤ D), F ≅ G
abbrev JFDIQbTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F G : C ⥤ Dᵒᵖ), F ≅ G
open Classical in
noncomputable abbrev JFDIQbOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDIQbCovOf C) : JFDIQbDualOf C := ⟨S.1, S.2.2.1.op, S.2.1.op, NatIso.op S.2.2.2⟩
open Classical in
noncomputable abbrev JFDIQbUnopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDIQbDualOf C) : JFDIQbCovOf C := ⟨S.1, S.2.2.1.unop, S.2.1.unop, NatIso.unop S.2.2.2⟩
open Classical in
noncomputable abbrev JFDIQbLeftOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDIQbTargetOf C) : JFDIQbContraOf C := ⟨S.1, S.2.2.1.leftOp, S.2.1.leftOp, ((Functor.leftOpRightOpEquiv C S.1).inverse.mapIso S.2.2.2).unop⟩
open Classical in
noncomputable abbrev JFDIQbRightOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDIQbContraOf C) : JFDIQbTargetOf C := ⟨S.1, S.2.2.1.rightOp, S.2.1.rightOp, (Functor.leftOpRightOpEquiv C S.1).functor.mapIso S.2.2.2.op⟩
end OppositeDiagramIsomorphisms
section PosetEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPosQIsoOf := Σ X Y : PartOrd.{0}, X ≃o Y
abbrev JFPosQEquivOf := Σ X Y : PartOrd.{0}, X ≌ Y
open Classical in
noncomputable abbrev JFPosQEquivalenceOf (S : JFPosQIsoOf) : JFPosQEquivOf := ⟨S.1, S.2.1, OrderIso.equivalence S.2.2⟩
open Classical in
noncomputable abbrev JFPosQOrderOf (S : JFPosQEquivOf) : JFPosQIsoOf := ⟨S.1, S.2.1, S.2.2.toOrderIso⟩
open Classical in
noncomputable abbrev JFPosQReverseOf (S : JFPosQIsoOf) : JFPosQIsoOf := ⟨S.2.1, S.1, S.2.2.symm⟩
end PosetEquivalences
section DoubleArrowSquares
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSqDBSquareOf (C : Type) [Leanify.Types.SmallCategory C] := Square C
abbrev JFSqDBDoubleOf (C : Type) [Leanify.Types.SmallCategory C] := Arrow (Arrow C)
open Classical in
noncomputable abbrev JFSqDBAcrossOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqDBSquareOf C) : JFSqDBDoubleOf C := Square.toArrowArrowFunctor.obj S
open Classical in
noncomputable abbrev JFSqDBHorizontalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqDBDoubleOf C) : JFSqDBSquareOf C := Square.fromArrowArrowFunctor.obj S
open Classical in
noncomputable abbrev JFSqDBDownOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqDBSquareOf C) : JFSqDBDoubleOf C := Square.toArrowArrowFunctor'.obj S
open Classical in
noncomputable abbrev JFSqDBVerticalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqDBDoubleOf C) : JFSqDBSquareOf C := Square.fromArrowArrowFunctor'.obj S
end DoubleArrowSquares
section MultivariablePostcomposition
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFMFpQBiOf (C : Type) [Leanify.Types.SmallCategory C] := Σ E : JFCatSmallOf, (E ⥤ C) × (Σ (A B : JFCatSmallOf), A ⥤ B ⥤ E)
open Classical in
noncomputable abbrev JFMFpQBiIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFBCBiOf C) : JFMFpQBiOf C := ⟨Cat.of C, 𝟭 C, S⟩
open Classical in
noncomputable abbrev JFMFpQBiPostOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMFpQBiOf C) : JFFBCBiOf C := ⟨S.2.2.1, S.2.2.2.1, (Functor.postcompose₂.obj S.2.1).obj S.2.2.2.2⟩
abbrev JFMFpQTriOf (C : Type) [Leanify.Types.SmallCategory C] := Σ E : JFCatSmallOf, (E ⥤ C) × (Σ (A B D : JFCatSmallOf), A ⥤ B ⥤ D ⥤ E)
open Classical in
noncomputable abbrev JFMFpQTriIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFBCTriOf C) : JFMFpQTriOf C := ⟨Cat.of C, 𝟭 C, S⟩
open Classical in
noncomputable abbrev JFMFpQTriPostOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMFpQTriOf C) : JFFBCTriOf C := ⟨S.2.2.1, S.2.2.2.1, S.2.2.2.2.1, (Functor.postcompose₃.obj S.2.1).obj S.2.2.2.2.2⟩
end MultivariablePostcomposition
section RestrictedYonedaCocones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFYoCQPresentationOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : C ⥤ D) (P : Cᵒᵖ ⥤ Type) (Y : D), (CostructuredArrow.proj uliftYoneda.{0} P ⋙ F ⟶ (Functor.const (CostructuredArrow uliftYoneda.{0} P)).obj Y)
abbrev JFYoCQMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : C ⥤ D) (P : Cᵒᵖ ⥤ Type) (Y : D), (P ⟶ (Presheaf.restrictedULiftYoneda.{0} F).obj Y)
open Classical in
noncomputable abbrev JFYoCQTransposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCQPresentationOf C) : JFYoCQMapOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, (Presheaf.restrictedULiftYonedaHomEquiv'.{0} S.2.1 S.2.2.1 S.2.2.2.1) S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFYoCQCoconeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCQMapOf C) : JFYoCQPresentationOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, (Presheaf.restrictedULiftYonedaHomEquiv'.{0} S.2.1 S.2.2.1 S.2.2.2.1).symm S.2.2.2.2⟩
end RestrictedYonedaCocones
section SmallLocalizers
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFLzSMMarkedOf := Σ C : JFCatSmallOf, MorphismProperty C
abbrev JFLzSMMapOf := Σ X Y : JFLzSMMarkedOf, LocalizerMorphism X.2 Y.2
open Classical in
noncomputable abbrev JFLzSMSourceOf (S : JFLzSMMapOf) : JFLzSMMarkedOf := S.1
open Classical in
noncomputable abbrev JFLzSMTargetOf (S : JFLzSMMapOf) : JFLzSMMarkedOf := S.2.1
open Classical in
noncomputable abbrev JFLzSMIdOf (S : JFLzSMMarkedOf) : JFLzSMMapOf := ⟨S, S, LocalizerMorphism.id S.2⟩
open Classical in
noncomputable abbrev JFLzSMOpOf (S : JFLzSMMarkedOf) : JFLzSMMarkedOf := ⟨Cat.of S.1ᵒᵖ, S.2.op⟩
open Classical in
noncomputable abbrev JFLzSMOpMapOf (S : JFLzSMMapOf) : JFLzSMMapOf := ⟨JFLzSMOpOf S.1, JFLzSMOpOf S.2.1, S.2.2.op⟩
open Classical in
noncomputable abbrev JFLzSMArrowOf (S : JFLzSMMarkedOf) : JFLzSMMarkedOf := ⟨Cat.of (Arrow S.1), S.2.arrow⟩
open Classical in
noncomputable abbrev JFLzSMArrowMapOf (S : JFLzSMMapOf) : JFLzSMMapOf := ⟨JFLzSMArrowOf S.1, JFLzSMArrowOf S.2.1, S.2.2.arrow⟩
end SmallLocalizers
section CoverageSaturations
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCvTrSieveOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (_ : CategoryTheory.Coverage C) (X : C), Sieve X
open Classical in
noncomputable abbrev JFCvTrCoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvTrSieveOf C) : Prop := S.1.Saturate S.2.1 S.2.2
open Classical in
noncomputable abbrev JFCvTrPrecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvTrSieveOf C) : Prop := S.1.toPrecoverage.Saturate S.2.1 S.2.2
open Classical in
noncomputable abbrev JFCvTrTopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvTrSieveOf C) : JFCvTrSieveOf C := ⟨S.1, S.2.1, ⊤⟩
end CoverageSaturations
section OppositeBicells
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFBcoQOppositeOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiZCellOf C) : JFCTzOppositeOf C := ⟨op S.2.1, op S.1, S.2.2.1.op, S.2.2.2.1.op, Bicategory.Opposite.op2 S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFBcoQRecoverOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFCTzOppositeOf C) : JFBiZCellOf C := ⟨S.2.1.unop, S.1.unop, S.2.2.1.unop, S.2.2.2.1.unop, S.2.2.2.2.unop2⟩
end OppositeBicells
section SmallAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSmAjPlainOf := Σ (C D : JFCatSmallOf) (F : C ⥤ D) (G : D ⥤ C), F ⊣ G
abbrev JFSmAjDualOf := Σ (C D : JFCatSmallOf) (F : Dᵒᵖ ⥤ Cᵒᵖ) (G : Cᵒᵖ ⥤ Dᵒᵖ), F ⊣ G
open Classical in
noncomputable abbrev JFSmAjSourceOf (S : JFSmAjPlainOf) : JFCatSmallOf := S.1
open Classical in
noncomputable abbrev JFSmAjTargetOf (S : JFSmAjPlainOf) : JFCatSmallOf := S.2.1
open Classical in
noncomputable abbrev JFSmAjIdOf (S : JFCatSmallOf) : JFSmAjPlainOf := ⟨S, S, 𝟭 S, 𝟭 S, Adjunction.id⟩
open Classical in
noncomputable abbrev JFSmAjOpOf (S : JFSmAjPlainOf) : JFSmAjDualOf := ⟨S.1, S.2.1, S.2.2.2.1.op, S.2.2.1.op, S.2.2.2.2.op⟩
open Classical in
noncomputable abbrev JFSmAjUnopOf (S : JFSmAjDualOf) : JFSmAjPlainOf := ⟨S.1, S.2.1, S.2.2.2.1.unop, S.2.2.1.unop, S.2.2.2.2.unop⟩
end SmallAdjunctions
section SheafificationLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShLUContext (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  J : GrothendieckTopology C
  h : HasWeakSheafify J D
  P : Cᵒᵖ ⥤ D
  Q : Sheaf J D
abbrev JFShLUOriginalOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : JFShLUContext C, A.P ⟶ A.Q.obj
abbrev JFShLUExtensionOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : JFShLUContext C, letI := A.h; sheafify A.J A.P ⟶ A.Q.obj
open Classical in
noncomputable abbrev JFShLULiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLUOriginalOf C) : JFShLUExtensionOf C := letI := S.1.h; ⟨S.1, sheafifyLift S.1.J S.2 S.1.Q.property⟩
open Classical in
noncomputable abbrev JFShLURestrictOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLUExtensionOf C) : JFShLUOriginalOf C := letI := S.1.h; ⟨S.1, toSheafify S.1.J S.1.P ≫ S.2⟩
end SheafificationLifts
section KanFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKanQLeftProblem (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  L : D ⥤ E
  F : D ⥤ C
  H : E ⥤ C
  G : E ⥤ C
  a : F ⟶ L ⋙ H
  h : H.IsLeftKanExtension a
  b : F ⟶ L ⋙ G
abbrev JFKanQLeftDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFKanQLeftProblem C
abbrev JFKanQLeftFactorOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : JFKanQLeftProblem C, A.H ⟶ A.G
open Classical in
noncomputable abbrev JFKanQLeftInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKanQLeftDataOf C) : JFKanQLeftFactorOf C := letI := S.h; ⟨S, S.H.descOfIsLeftKanExtension S.a S.G S.b⟩
open Classical in
noncomputable abbrev JFKanQLeftCommutesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKanQLeftFactorOf C) : Prop := S.1.a ≫ Functor.whiskerLeft S.1.L S.2 = S.1.b
structure JFKanQRightProblem (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  L : D ⥤ E
  F : D ⥤ C
  H : E ⥤ C
  G : E ⥤ C
  a : L ⋙ H ⟶ F
  h : H.IsRightKanExtension a
  b : L ⋙ G ⟶ F
abbrev JFKanQRightDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFKanQRightProblem C
abbrev JFKanQRightFactorOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : JFKanQRightProblem C, A.G ⟶ A.H
open Classical in
noncomputable abbrev JFKanQRightInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKanQRightDataOf C) : JFKanQRightFactorOf C := letI := S.h; ⟨S, S.H.liftOfIsRightKanExtension S.a S.G S.b⟩
open Classical in
noncomputable abbrev JFKanQRightCommutesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKanQRightFactorOf C) : Prop := Functor.whiskerLeft S.1.L S.2 ≫ S.1.a = S.1.b
end KanFactorizations
section SkyscraperTransposes
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSkyQFiberOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : GrothendieckTopology C) (p : GrothendieckTopology.Point.{0} J) (P : Cᵒᵖ ⥤ Type) (M : Type), (p.presheafFiber.obj P ⟶ M)
abbrev JFSkyQSkyOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : GrothendieckTopology C) (p : GrothendieckTopology.Point.{0} J) (P : Cᵒᵖ ⥤ Type) (M : Type), (P ⟶ p.skyscraperPresheaf M)
open Classical in
noncomputable abbrev JFSkyQTransposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkyQFiberOf C) : JFSkyQSkyOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, (S.2.1.skyscraperPresheafHomEquiv (P := S.2.2.1) (M := S.2.2.2.1)) S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFSkyQRecoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkyQSkyOf C) : JFSkyQFiberOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, (S.2.1.skyscraperPresheafHomEquiv (P := S.2.2.1) (M := S.2.2.2.1)).symm S.2.2.2.2⟩
end SkyscraperTransposes
section PullbackDiagonalMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPbDQPair (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
abbrev JFPbDQPairDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFPbDQPair C
open Classical in
noncomputable abbrev JFPbDQDiagonalOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFPbDQPairDataOf C) : pullback.diagonalObj (pullback.fst S.f S.g) ⟶ pullback (pullback.snd S.g S.g ≫ S.g) S.f := (Limits.diagonalObjPullbackFstIso S.f S.g).hom
open Classical in
noncomputable abbrev JFPbDQSymmetryOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFPbDQPairDataOf C) : pullback S.f S.g ⟶ pullback S.g S.f := (Limits.pullbackSymmetry S.f S.g).hom
end PullbackDiagonalMaps
section ComplexTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHtQvData (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  D : JFCatSmallOf
  [z : Limits.HasZeroMorphisms D]
  F : D ⥤ C
  G : D ⥤ C
  fp : F.PreservesZeroMorphisms
  gp : G.PreservesZeroMorphisms
  a : F ⟶ G
  I : Type
  c : ComplexShape I
  K : HomologicalComplex D c
  i : I
abbrev JFHtQvProblemOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFHtQvData C
open Classical in
noncomputable abbrev JFHtQvSourceOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFHtQvProblemOf C) : C := let _ := S.z; S.F.obj (S.K.X S.i)
open Classical in
noncomputable abbrev JFHtQvTargetOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFHtQvProblemOf C) : C := let _ := S.z; S.G.obj (S.K.X S.i)
open Classical in
noncomputable abbrev JFHtQvComponentOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFHtQvProblemOf C) : JFHtQvSourceOf S ⟶ JFHtQvTargetOf S := let _ := S.z; let _ := S.fp; let _ := S.gp; ((NatTrans.mapHomologicalComplex S.a S.c).app S.K).f S.i
open Classical in
noncomputable abbrev JFHtQvDirectOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFHtQvProblemOf C) : JFHtQvSourceOf S ⟶ JFHtQvTargetOf S := let _ := S.z; S.a.app (S.K.X S.i)
end ComplexTransformationComponents
section MonoidDualities
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFMoDuMonOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := CategoryTheory.Mon C
abbrev JFMoDuTensorOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := CategoryTheory.Mon (MonoidalOpposite C)
abbrev JFMoDuComonOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := CategoryTheory.Comon C
abbrev JFMoDuDualOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := CategoryTheory.Mon Cᵒᵖ
open Classical in
noncomputable abbrev JFMoDuReverseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuMonOf C) : JFMoDuTensorOf C := (_root_.MonObj.mopEquiv C).functor.obj S
open Classical in
noncomputable abbrev JFMoDuRestoreOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuTensorOf C) : JFMoDuMonOf C := (_root_.MonObj.mopEquiv C).inverse.obj S
open Classical in
noncomputable abbrev JFMoDuMonoidOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuComonOf C) : JFMoDuDualOf C := (Comon.Comon_EquivMon_OpOp C).functor.obj S |>.unop
open Classical in
noncomputable abbrev JFMoDuComonoidOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuDualOf C) : JFMoDuComonOf C := (Comon.Comon_EquivMon_OpOp C).inverse.obj (op S)
end MonoidDualities
section RelativeEpimorphisms
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFLEpiLocalOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (A : Set C) (f : X ⟶ Y) : Prop := (VZObjProp A).localEpi f
end RelativeEpimorphisms
section PrefiberedFunctors
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFPFbQPrefiberedOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Prop := F.IsPreFibered
end PrefiberedFunctors
section DiagramUniverseReduction
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFUnRdOriginalOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F : C ⥤ Type 1, PLift (FunctorToTypes.Small.{0} F)
abbrev JFUnRdReducedOf (C : Type) [Leanify.Types.SmallCategory C] := C ⥤ Type
open Classical in
noncomputable abbrev JFUnRdReduceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnRdOriginalOf C) : JFUnRdReducedOf C := let _ := S.2.down; FunctorToTypes.shrink.{0} S.1
open Classical in
noncomputable abbrev JFUnRdCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnRdOriginalOf C) : Prop := let _ : FunctorToTypes.Small.{1} S.1 := fun X => (by infer_instance); Nonempty ((JFUnRdReduceOf S ⋙ uliftFunctor.{1,0}) ≅ FunctorToTypes.shrink.{1} S.1)
end DiagramUniverseReduction
section EnrichedElements
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
abbrev JFEnEQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ D : JFCatSmallOf, Σ _ : EnrichedOrdinaryCategory C D, Σ X Y : D, X ⟶ Y
abbrev JFEnEQPointOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ D : JFCatSmallOf, Σ e : EnrichedOrdinaryCategory C D, letI := e; Σ X Y : D, 𝟙_ C ⟶ (X ⟶[C] Y)
open Classical in
noncomputable abbrev JFEnEQElementOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnEQOriginalOf C) : JFEnEQPointOf C := letI := S.2.1; ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, (eHomEquiv C (X := S.2.2.1) (Y := S.2.2.2.1)) S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFEnEQArrowOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnEQPointOf C) : JFEnEQOriginalOf C := letI := S.2.1; ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, (eHomEquiv C (X := S.2.2.1) (Y := S.2.2.2.1)).symm S.2.2.2.2⟩
end EnrichedElements
section CoconeStageMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStCqData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JCLinOrdOf
  j : J
  F : Set.Iio j ⥤ C
  c : Cocone F
  i : Set.Iio j
abbrev JFStCqInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStCqData C
open Classical in
noncomputable abbrev JFStCqEarlierOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCqInputOf C) : (SmallObject.SuccStruct.ofCocone S.c).obj ⟨S.i.1, S.i.2.le⟩ ⟶ S.F.obj S.i := (SmallObject.SuccStruct.ofCoconeObjIso S.c S.i.1 S.i.2).hom
open Classical in
noncomputable abbrev JFStCqFinalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCqInputOf C) : (SmallObject.SuccStruct.ofCocone S.c).obj ⟨S.j, le_rfl⟩ ⟶ S.c.pt := (SmallObject.SuccStruct.ofCoconeObjIsoPt S.c).hom
open Classical in
noncomputable abbrev JFStCqTransitionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCqInputOf C) : (SmallObject.SuccStruct.ofCocone S.c).obj ⟨S.i.1, S.i.2.le⟩ ⟶ (SmallObject.SuccStruct.ofCocone S.c).obj ⟨S.j, le_rfl⟩ := (SmallObject.SuccStruct.ofCocone S.c).map (homOfLE S.i.2.le)
open Classical in
noncomputable abbrev JFStCqFactoredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCqInputOf C) : (SmallObject.SuccStruct.ofCocone S.c).obj ⟨S.i.1, S.i.2.le⟩ ⟶ (SmallObject.SuccStruct.ofCocone S.c).obj ⟨S.j, le_rfl⟩ := JFStCqEarlierOf S ≫ S.c.ι.app S.i ≫ (SmallObject.SuccStruct.ofCoconeObjIsoPt S.c).inv
end CoconeStageMaps
section ExtAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExtQContext where
  C : JFCatSmallOf
  D : JFCatSmallOf
  [ca : CategoryTheory.Abelian C]
  [da : CategoryTheory.Abelian D]
  F : C ⥤ D
  G : D ⥤ C
  adj : F ⊣ G
  fa : F.Additive
  ga : G.Additive
  fl : PreservesFiniteLimits F
  fc : PreservesFiniteColimits F
  gl : PreservesFiniteLimits G
  gc : PreservesFiniteColimits G
  X : C
  Y : D
  n : ℕ
abbrev JFExtQLeftOf := Σ A : JFExtQContext, letI := A.ca; letI := A.da; letI := HasExt.standard A.C; letI := HasExt.standard A.D; CategoryTheory.Abelian.Ext.{0} (A.F.obj A.X) A.Y A.n
abbrev JFExtQRightOf := Σ A : JFExtQContext, letI := A.ca; letI := A.da; letI := HasExt.standard A.C; letI := HasExt.standard A.D; CategoryTheory.Abelian.Ext.{0} A.X (A.G.obj A.Y) A.n
open Classical in
noncomputable abbrev JFExtQForwardOf (S : JFExtQLeftOf) : JFExtQRightOf := letI := S.1.ca; letI := S.1.da; letI := HasExt.standard S.1.C; letI := HasExt.standard S.1.D; letI := S.1.fa; letI := S.1.ga; letI := S.1.fl; letI := S.1.fc; letI := S.1.gl; letI := S.1.gc; ⟨S.1, (S.1.adj.extEquiv (X := S.1.X) (Y := S.1.Y) (n := S.1.n)) S.2⟩
open Classical in
noncomputable abbrev JFExtQReverseOf (S : JFExtQRightOf) : JFExtQLeftOf := letI := S.1.ca; letI := S.1.da; letI := HasExt.standard S.1.C; letI := HasExt.standard S.1.D; letI := S.1.fa; letI := S.1.ga; letI := S.1.fl; letI := S.1.fc; letI := S.1.gl; letI := S.1.gc; ⟨S.1, (S.1.adj.extEquiv (X := S.1.X) (Y := S.1.Y) (n := S.1.n)).symm S.2⟩
end ExtAdjunctions
section AdjoinedVertexMaps
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFVtxQInitialMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : WithInitial J ⥤ C), F ⟶ G
abbrev JFVtxQInitialSquareOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : Comma (Functor.const J) (𝟭 (J ⥤ C))), F ⟶ G
open Classical in
noncomputable abbrev JFVtxQInitialCommaOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVtxQInitialMapOf C) : JFVtxQInitialSquareOf C := ⟨S.1, WithInitial.mkCommaObject S.2.1, WithInitial.mkCommaObject S.2.2.1, WithInitial.mkCommaMorphism S.2.2.2⟩
open Classical in
noncomputable abbrev JFVtxQInitialDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVtxQInitialSquareOf C) : JFVtxQInitialMapOf C := ⟨S.1, WithInitial.ofCommaObject S.2.1, WithInitial.ofCommaObject S.2.2.1, WithInitial.ofCommaMorphism S.2.2.2⟩
abbrev JFVtxQTerminalMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : WithTerminal J ⥤ C), F ⟶ G
abbrev JFVtxQTerminalSquareOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : Comma (𝟭 (J ⥤ C)) (Functor.const J)), F ⟶ G
open Classical in
noncomputable abbrev JFVtxQTerminalCommaOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVtxQTerminalMapOf C) : JFVtxQTerminalSquareOf C := ⟨S.1, WithTerminal.mkCommaObject S.2.1, WithTerminal.mkCommaObject S.2.2.1, WithTerminal.mkCommaMorphism S.2.2.2⟩
open Classical in
noncomputable abbrev JFVtxQTerminalDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVtxQTerminalSquareOf C) : JFVtxQTerminalMapOf C := ⟨S.1, WithTerminal.ofCommaObject S.2.1, WithTerminal.ofCommaObject S.2.2.1, WithTerminal.ofCommaMorphism S.2.2.2⟩
end AdjoinedVertexMaps
section PreservedParallelPairs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaEQEqualizer (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  Y : D
  f : X ⟶ Y
  g : X ⟶ Y
  src : HasEqualizer f g
  tgt : HasEqualizer (F.map f) (F.map g)
  keep : PreservesLimit (parallelPair f g) F
abbrev JFPaEQEqualizerDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaEQEqualizer C
open Classical in
noncomputable abbrev JFPaEQEqualizerIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaEQEqualizerDataOf C) : (let _ := S.src; S.F.obj (equalizer S.f S.g)) ⟶ (let _ := S.tgt; equalizer (S.F.map S.f) (S.F.map S.g)) := let _ := S.src; let _ := S.tgt; let _ := S.keep; (Limits.PreservesEqualizer.iso S.F S.f S.g).hom
open Classical in
noncomputable abbrev JFPaEQEqualizerMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaEQEqualizerDataOf C) : (let _ := S.src; S.F.obj (equalizer S.f S.g)) ⟶ (let _ := S.tgt; equalizer (S.F.map S.f) (S.F.map S.g)) := let _ := S.src; let _ := S.tgt; Limits.equalizerComparison S.f S.g S.F
structure JFPaEQCoequalizer (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  Y : D
  f : X ⟶ Y
  g : X ⟶ Y
  src : HasCoequalizer f g
  tgt : HasCoequalizer (F.map f) (F.map g)
  keep : PreservesColimit (parallelPair f g) F
abbrev JFPaEQCoequalizerDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaEQCoequalizer C
open Classical in
noncomputable abbrev JFPaEQCoequalizerIsoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaEQCoequalizerDataOf C) : (let _ := S.tgt; coequalizer (S.F.map S.f) (S.F.map S.g)) ⟶ (let _ := S.src; S.F.obj (coequalizer S.f S.g)) := let _ := S.src; let _ := S.tgt; let _ := S.keep; (Limits.PreservesCoequalizer.iso S.F S.f S.g).hom
open Classical in
noncomputable abbrev JFPaEQCoequalizerMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaEQCoequalizerDataOf C) : (let _ := S.tgt; coequalizer (S.F.map S.f) (S.F.map S.g)) ⟶ (let _ := S.src; S.F.obj (coequalizer S.f S.g)) := let _ := S.src; let _ := S.tgt; Limits.coequalizerComparison S.f S.g S.F
end PreservedParallelPairs
section CommutativeMonoidDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCmdQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] := Σ J : JFCatSmallOf, CategoryTheory.CommMon (J ⥤ C)
abbrev JFCmdQValuesOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] := Σ J : JFCatSmallOf, J ⥤ CategoryTheory.CommMon C
open Classical in
noncomputable abbrev JFCmdQPointwiseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] (S : JFCmdQOriginalOf C) : JFCmdQValuesOf C := ⟨S.1, Monoidal.CommMonFunctorCategoryEquivalence.functor.obj S.2⟩
open Classical in
noncomputable abbrev JFCmdQAssembleOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] [BraidedCategory C] (S : JFCmdQValuesOf C) : JFCmdQOriginalOf C := ⟨S.1, Monoidal.CommMonFunctorCategoryEquivalence.inverse.obj S.2⟩
end CommutativeMonoidDiagrams
section MonoidPointPresheaves
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFMptQMonPresheafOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Cᵒᵖ ⥤ MonCat.{0}
abbrev JFMptQMonMapOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ F G : Cᵒᵖ ⥤ MonCat.{0}, F ⟶ G
open Classical in
noncomputable abbrev JFMptQMonSourceOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFTStMonHomOf C) : JFMptQMonPresheafOf C := yonedaMonObj S.1.X
open Classical in
noncomputable abbrev JFMptQMonInducedOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFTStMonHomOf C) : JFMptQMonMapOf C := ⟨yonedaMon.obj S.1, yonedaMon.obj S.2.1, yonedaMon.map S.2.2⟩
open Classical in
noncomputable abbrev JFMptQMonDomainOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFMptQMonMapOf C) : JFMptQMonPresheafOf C := S.1
abbrev JFMptQAddMonPresheafOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Cᵒᵖ ⥤ AddMonCat.{0}
abbrev JFMptQAddMonMapOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ F G : Cᵒᵖ ⥤ AddMonCat.{0}, F ⟶ G
open Classical in
noncomputable abbrev JFMptQAddMonSourceOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFACrMonHomOf C) : JFMptQAddMonPresheafOf C := yonedaAddMonObj S.1.X
open Classical in
noncomputable abbrev JFMptQAddMonInducedOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFACrMonHomOf C) : JFMptQAddMonMapOf C := ⟨yonedaAddMon.obj S.1, yonedaAddMon.obj S.2.1, yonedaAddMon.map S.2.2⟩
open Classical in
noncomputable abbrev JFMptQAddMonDomainOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFMptQAddMonMapOf C) : JFMptQAddMonPresheafOf C := S.1
end MonoidPointPresheaves
section BifunctorEvaluationMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBivQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ E ⥤ C
  X : D
  Y : E
abbrev JFBivQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBivQData C
open Classical in
noncomputable abbrev JFBivQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBivQInputOf C) : (S.F.obj S.X).obj S.Y ⟶ (S.F.obj S.X).obj S.Y := (compEvaluation S.F S.Y).hom.app S.X
open Classical in
noncomputable abbrev JFBivQReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBivQInputOf C) : (S.F.obj S.X).obj S.Y ⟶ (S.F.obj S.X).obj S.Y := (flipCompEvaluation S.F S.X).hom.app S.Y
open Classical in
noncomputable abbrev JFBivQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBivQInputOf C) : (S.F.obj S.X).obj S.Y ⟶ (S.F.obj S.X).obj S.Y := 𝟙 ((S.F.obj S.X).obj S.Y)
end BifunctorEvaluationMaps
section TensorDistributors
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFTdiQFamily (C : Type) where
  J : Type
  fin : Finite J
  F : J → C
  X : C
abbrev JFTdiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTdiQFamily C
open Classical in
noncomputable abbrev JFTdiQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [MonoidalCategory C] [Limits.HasFiniteBiproducts C] [MonoidalPreadditive C] (S : JFTdiQInputOf C) : (let _ := S.fin; S.X ⊗ ⨁ S.F) ⟶ (let _ := S.fin; ⨁ fun j => S.X ⊗ S.F j) := let _ := S.fin; (leftDistributor S.X S.F).hom
open Classical in
noncomputable abbrev JFTdiQRightOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [MonoidalCategory C] [Limits.HasFiniteBiproducts C] [MonoidalPreadditive C] (S : JFTdiQInputOf C) : (let _ := S.fin; (⨁ S.F) ⊗ S.X) ⟶ (let _ := S.fin; ⨁ fun j => S.F j ⊗ S.X) := let _ := S.fin; (rightDistributor S.F S.X).hom
end TensorDistributors
section BiproductShapeTests
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBpShData (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  D : JFCatSmallOf
  [z : Limits.HasZeroMorphisms D]
  F : D ⥤ C
  fp : F.PreservesZeroMorphisms
  J : Type
  f : J → D
abbrev JFBpShInputOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFBpShData C
open Classical in
noncomputable abbrev JFBpShShapeOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFBpShInputOf C) : Prop := let _ := S.z; let _ := S.fp; PreservesBiproductsOfShape S.J S.F
open Classical in
noncomputable abbrev JFBpShFamilyOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFBpShInputOf C) : Prop := let _ := S.z; let _ := S.fp; PreservesBiproduct S.f S.F
end BiproductShapeTests
section ExactFunctorImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExImData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  D : JFCatSmallOf
  [ab : Abelian D]
  F : D ⥤ C
  add : F.Additive
  left : PreservesFiniteLimits F
  right : PreservesFiniteColimits F
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFExImInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFExImData C
open Classical in
noncomputable abbrev JFExImImageOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFExImInputOf C) : (let _ := S.ab; S.F.obj (Abelian.image S.f)) ⟶ Abelian.image (S.F.map S.f) := let _ := S.ab; let _ := S.add; let _ := S.left; let _ := S.right; (Abelian.PreservesImage.iso S.F S.f).hom
open Classical in
noncomputable abbrev JFExImCoimageOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFExImInputOf C) : (let _ := S.ab; S.F.obj (Abelian.coimage S.f)) ⟶ Abelian.coimage (S.F.map S.f) := let _ := S.ab; let _ := S.add; let _ := S.left; let _ := S.right; (Abelian.PreservesCoimage.iso S.F S.f).hom
end ExactFunctorImages
section GaloisFullSubcategories
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFGalQStableOf {C : Type} [Leanify.Types.SmallCategory C] [GaloisCategory C] (S : Set C) : Prop := (VZObjProp S).IsGaloisSubcategory
end GaloisFullSubcategories
section TriangulatedMorphismClasses
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFTrWQTrianglesOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf S).IsCompatibleWithTriangulation
open Classical in
noncomputable abbrev JFTrWQShiftsOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : Set (ArrowsOf C)) : Prop := (UMorphismPropertyOf S).IsCompatibleWithShift ℤ
end TriangulatedMorphismClasses
section InducedTruncations
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFTiqZInputOf (C : Type) [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := Σ P : ObjectProperty C, PLift P.IsTriangulated × Triangulated.TStructure C
open Classical in
noncomputable abbrev JFTiqZStableOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTiqZInputOf C) : Prop := ∀ (X : C), S.1 X → ∀ n : ℤ, S.1 ((S.2.2.truncLE n).obj X) ∧ S.1 ((S.2.2.truncGE n).obj X)
open Classical in
noncomputable abbrev JFTiqZInducedOf {C : Type} [Leanify.Types.SmallCategory C] [CategoryTheory.Preadditive C] [CategoryTheory.Limits.HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTiqZInputOf C) : Prop := let _ := S.2.1.down; S.1.HasInducedTStructure S.2.2
end InducedTruncations
section DiagramFiberRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite
local instance JFFibQInitial (D : JFCatSmallOf) : InitiallySmall.{0} D := InitiallySmall.mk' (𝟭 D)
abbrev JFFibQElementOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : D ⥤ C) (X : C), (GrothendieckTopology.Point.ofIsCofiltered.fiber.{0} F).obj X
abbrev JFFibQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (F : D ⥤ C) (X : C), Σ U : D, F.obj U ⟶ X
open Classical in
noncomputable abbrev JFFibQRepresentedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFibQElementOf C) : Prop := ∃ (U : S.1) (f : S.2.1.obj U ⟶ S.2.2.1), GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{0} (p := S.2.1) f = S.2.2.2
open Classical in
noncomputable abbrev JFFibQClassOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFibQInputOf C) : JFFibQElementOf C := ⟨S.1, S.2.1, S.2.2.1, GrothendieckTopology.Point.ofIsCofiltered.fiberMk.{0} (p := S.2.1) S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFFibQDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFibQElementOf C) : JFUnRdReducedOf C := GrothendieckTopology.Point.ofIsCofiltered.fiber.{0} S.2.1
end DiagramFiberRepresentatives
section EquivalenceMorphisms
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFEqMrOriginalOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (e f : C ≌ D), e.functor ⟶ f.functor
abbrev JFEqMrHomOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (e f : C ≌ D), e ⟶ f
open Classical in
noncomputable abbrev JFEqMrBundleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqMrOriginalOf C) : JFEqMrHomOf C := ⟨S.1, S.2.1, S.2.2.1, Equivalence.mkHom S.2.2.2⟩
open Classical in
noncomputable abbrev JFEqMrForgetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqMrHomOf C) : JFEqMrOriginalOf C := ⟨S.1, S.2.1, S.2.2.1, Equivalence.asNatTrans S.2.2.2⟩
end EquivalenceMorphisms
section ZerothDerivedMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDrZQLeftProblem (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  D : JFCatSmallOf
  [ab : Abelian D]
  res : HasProjectiveResolutions D
  F : D ⥤ C
  add : F.Additive
  X : D
abbrev JFDrZQLeftDataOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFDrZQLeftProblem C
open Classical in
noncomputable abbrev JFDrZQLeftMapOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFDrZQLeftDataOf C) : (let _ := S.ab; let _ := S.res; let _ := S.add; (S.F.leftDerived 0).obj S.X) ⟶ S.F.obj S.X := let _ := S.ab; let _ := S.res; let _ := S.add; S.F.fromLeftDerivedZero.app S.X
open Classical in
noncomputable abbrev JFDrZQLeftExactOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFDrZQLeftDataOf C) : Prop := PreservesFiniteColimits S.F
structure JFDrZQRightProblem (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  D : JFCatSmallOf
  [ab : Abelian D]
  res : HasInjectiveResolutions D
  F : D ⥤ C
  add : F.Additive
  X : D
abbrev JFDrZQRightDataOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFDrZQRightProblem C
open Classical in
noncomputable abbrev JFDrZQRightMapOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFDrZQRightDataOf C) : S.F.obj S.X ⟶ (let _ := S.ab; let _ := S.res; let _ := S.add; (S.F.rightDerived 0).obj S.X) := let _ := S.ab; let _ := S.res; let _ := S.add; S.F.toRightDerivedZero.app S.X
open Classical in
noncomputable abbrev JFDrZQRightExactOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFDrZQRightDataOf C) : Prop := PreservesFiniteLimits S.F
end ZerothDerivedMaps
section TransportedConeVertices
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFTrCVConeInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : J ⥤ C) (_ : F ≅ G), Cone F
abbrev JFTrCVConeOutputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cone F
open Classical in
noncomputable abbrev JFTrCVConeTransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCVConeInputOf C) : JFTrCVConeOutputOf C := ⟨S.1, S.2.2.1, (Limits.Cone.postcomposeEquivalence S.2.2.2.1).functor.obj S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFTrCVConeInitialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCVConeInputOf C) : C := S.2.2.2.2.pt
open Classical in
noncomputable abbrev JFTrCVConeVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCVConeOutputOf C) : C := S.2.2.pt
abbrev JFTrCVCoconeInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F G : J ⥤ C) (_ : F ≅ G), Cocone F
abbrev JFTrCVCoconeOutputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cocone F
open Classical in
noncomputable abbrev JFTrCVCoconeTransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCVCoconeInputOf C) : JFTrCVCoconeOutputOf C := ⟨S.1, S.2.2.1, (Limits.Cocone.precomposeEquivalence S.2.2.2.1).functor.obj S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFTrCVCoconeInitialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCVCoconeInputOf C) : C := S.2.2.2.2.pt
open Classical in
noncomputable abbrev JFTrCVCoconeVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCVCoconeOutputOf C) : C := S.2.2.pt
end TransportedConeVertices
section KaroubiExtensions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
abbrev JFKrvQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] := Karoubi C
abbrev JFKrvQDoubleOf (C : Type) [Leanify.Types.SmallCategory C] := Karoubi (Karoubi C)
abbrev JFKrvQProblemOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : JFCatSmallOf) (_ : D ⥤ Karoubi C), Karoubi D
open Classical in
noncomputable abbrev JFKrvQEmbedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKrvQOriginalOf C) : JFKrvQDoubleOf C := (toKaroubi (Karoubi C)).obj S
open Classical in
noncomputable abbrev JFKrvQFlattenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKrvQDoubleOf C) : JFKrvQOriginalOf C := (KaroubiKaroubi.inverse C).obj S
open Classical in
noncomputable abbrev JFKrvQAmbientOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKrvQOriginalOf C) : C := S.X
open Classical in
noncomputable abbrev JFKrvQOriginalValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKrvQProblemOf C) : JFKrvQOriginalOf C := S.2.1.obj S.2.2.X
open Classical in
noncomputable abbrev JFKrvQExtendedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKrvQProblemOf C) : JFKrvQOriginalOf C := ((functorExtension₁ S.1 C).obj S.2.1).obj S.2.2
end KaroubiExtensions
section DegreewiseProjectors
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
structure JFDegPChainProblem (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  I : Type
  [a : AddRightCancelSemigroup I]
  [o : One I]
  P : Karoubi (ChainComplex C I)
  i : I
abbrev JFDegPChainDataOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFDegPChainProblem C
open Classical in
noncomputable abbrev JFDegPChainCompletedOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFDegPChainDataOf C) : (let _ := S.a; let _ := S.o; S.P.X.X S.i) ⟶ (let _ := S.a; let _ := S.o; S.P.X.X S.i) := let _ := S.a; let _ := S.o; (((Idempotents.karoubiChainComplexEquivalence C S.I).functor.obj S.P).X S.i).p
open Classical in
noncomputable abbrev JFDegPChainDirectOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFDegPChainDataOf C) : (let _ := S.a; let _ := S.o; S.P.X.X S.i) ⟶ (let _ := S.a; let _ := S.o; S.P.X.X S.i) := let _ := S.a; let _ := S.o; S.P.p.f S.i
structure JFDegPCochainProblem (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  I : Type
  [a : AddRightCancelSemigroup I]
  [o : One I]
  P : Karoubi (CochainComplex C I)
  i : I
abbrev JFDegPCochainDataOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFDegPCochainProblem C
open Classical in
noncomputable abbrev JFDegPCochainCompletedOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFDegPCochainDataOf C) : (let _ := S.a; let _ := S.o; S.P.X.X S.i) ⟶ (let _ := S.a; let _ := S.o; S.P.X.X S.i) := let _ := S.a; let _ := S.o; (((Idempotents.karoubiCochainComplexEquivalence C S.I).functor.obj S.P).X S.i).p
open Classical in
noncomputable abbrev JFDegPCochainDirectOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFDegPCochainDataOf C) : (let _ := S.a; let _ := S.o; S.P.X.X S.i) ⟶ (let _ := S.a; let _ := S.o; S.P.X.X S.i) := let _ := S.a; let _ := S.o; S.P.p.f S.i
end DegreewiseProjectors
section TransfiniteMorphismClasses
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFTfMcAdmissibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : Set (ArrowsOf C)) : Prop := MorphismProperty.HasSmallObjectArgument.{0} (UMorphismPropertyOf S)
open Classical in
noncomputable abbrev JFTfMcComposeOf {C : Type} [Leanify.Types.SmallCategory C] (S : Set (ArrowsOf C)) : Set (ArrowsOf C) := USetOfMorphisms (MorphismProperty.transfiniteCompositions.{0} (UMorphismPropertyOf S))
open Classical in
noncomputable abbrev JFTfMcRelativeOf {C : Type} [Leanify.Types.SmallCategory C] (S : Set (ArrowsOf C)) : Set (ArrowsOf C) := USetOfMorphisms (MorphismProperty.transfiniteCompositions.{0} (MorphismProperty.coproducts.{0} (UMorphismPropertyOf S)).pushouts)
end TransfiniteMorphismClasses
section FilteredColimitClasses
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFInDCObjectsOf {C : Type} [Leanify.Types.SmallCategory C] (S : Set C) : Set C := {X | ObjectProperty.ind.{0} (VZObjProp S) X}
open Classical in
noncomputable abbrev JFInDCMorphismsOf {C : Type} [Leanify.Types.SmallCategory C] (S : Set (ArrowsOf C)) : Set (ArrowsOf C) := USetOfMorphisms (MorphismProperty.ind.{0} (UMorphismPropertyOf S))
end FilteredColimitClasses
section SuccessorStageMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuClData (C : Type) [Leanify.Types.SmallCategory C] where
  J : JCLinOrdOf
  s : SuccOrder J
  j : J
  h : ¬ IsMax j
  F : Set.Iic j ⥤ C
  X : C
  t : F.obj ⟨j, le_rfl⟩ ⟶ X
abbrev JFSuClInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuClData C
open Classical in
noncomputable abbrev JFSuClOldOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuClInputOf C) : (let _ := S.s; (SmallObject.SuccStruct.extendToSucc S.h S.F S.t).obj ⟨S.j, Order.le_succ S.j⟩) ⟶ S.F.obj ⟨S.j, le_rfl⟩ := let _ := S.s; (SmallObject.SuccStruct.extendToSuccObjIso S.h S.F S.t S.j le_rfl).hom
open Classical in
noncomputable abbrev JFSuClNewOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuClInputOf C) : (let _ := S.s; (SmallObject.SuccStruct.extendToSucc S.h S.F S.t).obj ⟨Order.succ S.j, le_rfl⟩) ⟶ S.X := let _ := S.s; (SmallObject.SuccStruct.extendToSuccObjSuccIso S.h S.F S.t).hom
open Classical in
noncomputable abbrev JFSuClTransitionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuClInputOf C) : (let _ := S.s; (SmallObject.SuccStruct.extendToSucc S.h S.F S.t).obj ⟨S.j, Order.le_succ S.j⟩) ⟶ (let _ := S.s; (SmallObject.SuccStruct.extendToSucc S.h S.F S.t).obj ⟨Order.succ S.j, le_rfl⟩) := let _ := S.s; (SmallObject.SuccStruct.extendToSucc S.h S.F S.t).map (homOfLE (Order.le_succ S.j))
open Classical in
noncomputable abbrev JFSuClInsertedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuClInputOf C) : (let _ := S.s; (SmallObject.SuccStruct.extendToSucc S.h S.F S.t).obj ⟨S.j, Order.le_succ S.j⟩) ⟶ (let _ := S.s; (SmallObject.SuccStruct.extendToSucc S.h S.F S.t).obj ⟨Order.succ S.j, le_rfl⟩) := let _ := S.s; JFSuClOldOf S ≫ S.t ≫ (SmallObject.SuccStruct.extendToSuccObjSuccIso S.h S.F S.t).inv
end SuccessorStageMaps
section LocalizerDerivability
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFLdvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ A : JFLzSMMapOf, A.2.1.1 ⥤ C
open Classical in
noncomputable abbrev JFLdvQLeftTestOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdvQInputOf C) : Prop := S.1.2.2.IsLeftDerivabilityStructure ∧ S.1.2.2.Derives S.2
open Classical in
noncomputable abbrev JFLdvQLeftConclusionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdvQInputOf C) : Prop := S.2.HasPointwiseLeftDerivedFunctor S.1.2.1.2
open Classical in
noncomputable abbrev JFLdvQRightTestOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdvQInputOf C) : Prop := S.1.2.2.IsRightDerivabilityStructure ∧ S.1.2.2.Derives S.2
open Classical in
noncomputable abbrev JFLdvQRightConclusionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdvQInputOf C) : Prop := S.2.HasPointwiseRightDerivedFunctor S.1.2.1.2
end LocalizerDerivability
section PresheafHomComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPhcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : Dᵒᵖ ⥤ C
  G : Dᵒᵖ ⥤ C
  X : D
  Y : D
  Z : D
  f : Z ⟶ Y
  g : Y ⟶ X
  s : (presheafHom F G).obj (op X)
abbrev JFPhcQProblemOf (C : Type) [Leanify.Types.SmallCategory C] := JFPhcQData C
open Classical in
noncomputable abbrev JFPhcQRestrictedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPhcQProblemOf C) : S.F.obj (op S.Z) ⟶ S.G.obj (op S.Z) := ((presheafHom S.F S.G).map S.g.op S.s).app (op (Over.mk S.f))
open Classical in
noncomputable abbrev JFPhcQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPhcQProblemOf C) : S.F.obj (op S.Z) ⟶ S.G.obj (op S.Z) := S.s.app (op (Over.mk (S.f ≫ S.g)))
end PresheafHomComponents
section CurriedProjectionMaps
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.MonoidalClosed
open Classical in
noncomputable abbrev JFCurQUnitOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] [MonoidalClosed C] (X : C) : 𝟙_ C ⟶ ((@ihom C _ _ X _).obj X) := curryRightUnitorHom X
open Classical in
noncomputable abbrev JFCurQConstantOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] [MonoidalClosed C] (X : C) (Y : C) : Y ⟶ ((@ihom C _ _ X _).obj X) := CartesianMonoidalCategory.toUnit Y ≫ JFCurQUnitOf X
open Classical in
noncomputable abbrev JFCurQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] [MonoidalClosed C] (X : C) (Y : C) : Y ⟶ ((@ihom C _ _ X _).obj X) := MonoidalClosed.curry (CartesianMonoidalCategory.fst X Y)
end CurriedProjectionMaps
section BinaryBiproductBlocks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBpMqMatrix (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  U : C
  V : C
  a : X ⟶ U
  b : X ⟶ V
  c : Y ⟶ U
  d : Y ⟶ V
abbrev JFBpMqBlocksOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasBinaryBiproducts C] := JFBpMqMatrix C
abbrev JFBpMqMapOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasBinaryBiproducts C] := Σ X Y U V : C, (X ⊞ Y) ⟶ (U ⊞ V)
open Classical in
noncomputable abbrev JFBpMqAssembleOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasBinaryBiproducts C] (S : JFBpMqBlocksOf C) : JFBpMqMapOf C := ⟨S.X, S.Y, S.U, S.V, Biprod.ofComponents S.a S.b S.c S.d⟩
open Classical in
noncomputable abbrev JFBpMqReadOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasBinaryBiproducts C] (S : JFBpMqMapOf C) : JFBpMqBlocksOf C := ⟨S.1, S.2.1, S.2.2.1, S.2.2.2.1, biprod.inl ≫ S.2.2.2.2 ≫ biprod.fst, biprod.inl ≫ S.2.2.2.2 ≫ biprod.snd, biprod.inr ≫ S.2.2.2.2 ≫ biprod.fst, biprod.inr ≫ S.2.2.2.2 ≫ biprod.snd⟩
open Classical in
noncomputable abbrev JFBpMqArrowOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasBinaryBiproducts C] (S : JFBpMqMapOf C) : (S.1 ⊞ S.2.1) ⟶ (S.2.2.1 ⊞ S.2.2.2.1) := S.2.2.2.2
end BinaryBiproductBlocks
section ChosenPullbackComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChPQDiagram (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  U : C
  V : C
  W : C
  f : X ⟶ Z
  g : Y ⟶ Z
  u : U ⟶ W
  v : V ⟶ W
  a : U ⟶ X
  b : V ⟶ Y
  c : W ⟶ Z
  left : u ≫ c = a ≫ f
  right : v ≫ c = b ≫ g
  src : ChosenPullbacksAlong v
  tgt : ChosenPullbacksAlong g
abbrev JFChPQDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFChPQDiagram C
open Classical in
noncomputable abbrev JFChPQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPQDataOf C) : (let _ := S.src; ChosenPullbacksAlong.pullbackObj S.u S.v) ⟶ (let _ := S.tgt; ChosenPullbacksAlong.pullbackObj S.f S.g) := let _ := S.src; let _ := S.tgt; ChosenPullbacksAlong.pullbackMap S.f S.g S.u S.v S.a S.b S.c S.left S.right
open Classical in
noncomputable abbrev JFChPQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPQDataOf C) : Prop := let _ := S.src; let _ := S.tgt; JFChPQComparisonOf S ≫ ChosenPullbacksAlong.fst S.f S.g = ChosenPullbacksAlong.fst S.u S.v ≫ S.a
open Classical in
noncomputable abbrev JFChPQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPQDataOf C) : Prop := let _ := S.src; let _ := S.tgt; JFChPQComparisonOf S ≫ ChosenPullbacksAlong.snd S.f S.g = ChosenPullbacksAlong.snd S.u S.v ≫ S.b
end ChosenPullbackComparisons
section BifunctorReindexing
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFBiReQCurriedOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D E : JFCatSmallOf, Σ F G : D ⥤ E ⥤ C, F ⟶ G
abbrev JFBiReQProductOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D E : JFCatSmallOf, Σ F G : D × E ⥤ C, F ⟶ G
open Classical in
noncomputable abbrev JFBiReQUncurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiReQCurriedOf C) : JFBiReQProductOf C := ⟨S.1,S.2.1,_,_, Functor.currying.functor.map S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFBiReQCurryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiReQProductOf C) : JFBiReQCurriedOf C := ⟨S.1,S.2.1,_,_, Functor.currying.inverse.map S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFBiReQFlipOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiReQCurriedOf C) : JFBiReQCurriedOf C := ⟨S.2.1,S.1,_,_, Functor.flipping.functor.map S.2.2.2.2⟩
open Classical in
noncomputable abbrev JFBiReQUnflipOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiReQCurriedOf C) : JFBiReQCurriedOf C := ⟨S.2.1,S.1,_,_, Functor.flipping.inverse.map S.2.2.2.2⟩
end BifunctorReindexing
section InverseSequenceDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFISqQTowerOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : ℕ → C, ∀ n : ℕ, X (n+1) ⟶ X n
abbrev JFISqQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := ℕᵒᵖ ⥤ C
open Classical in
noncomputable abbrev JFISqQExtendOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFISqQTowerOf C) : JFISqQDiagramOf C := Functor.ofOpSequence S.2
open Classical in
noncomputable abbrev JFISqQStepsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFISqQDiagramOf C) : JFISqQTowerOf C := ⟨fun n => S.obj (op n),fun n => S.map (homOfLE (Nat.le_add_right n 1)).op⟩
end InverseSequenceDiagrams
section EquivalenceQuasiInverses
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFEqIQSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : JFCatSmallOf, { F : C ⥤ D // F.IsEquivalence }
abbrev JFEqIQTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : JFCatSmallOf, D ⥤ C
open Classical in
noncomputable abbrev JFEqIQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqIQSourceOf C) : JFEqIQTargetOf C := let _ := S.2.property; ⟨S.1,Functor.inv S.2.val⟩
open Classical in
noncomputable abbrev JFEqIQSurjectiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqIQTargetOf C) : Prop := S.2.EssSurj
open Classical in
noncomputable abbrev JFEqIQCounitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqIQSourceOf C) : Prop := let _ := S.2.property; IsIso (Functor.asEquivalence S.2.val).counit
end EquivalenceQuasiInverses
section OppositeFunctorTransformations
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOpFTQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : JFCatSmallOf, Σ F G : C ⥤ D, F ⟶ G
abbrev JFOpFTQDualOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : JFCatSmallOf, Σ F G : Cᵒᵖ ⥤ Dᵒᵖ, F ⟶ G
open Classical in
noncomputable abbrev JFOpFTQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpFTQOriginalOf C) : JFOpFTQDualOf C := ⟨S.1,_,_, (Functor.opHom C S.1).map S.2.2.2.op⟩
open Classical in
noncomputable abbrev JFOpFTQRecoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpFTQDualOf C) : JFOpFTQOriginalOf C := ⟨S.1,_,_, ((Functor.opInv C S.1).map S.2.2.2).unop⟩
end OppositeFunctorTransformations
section GradedTensorAssociators
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal
structure JFGrAsQInputs (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  I : Type
  [mon : AddMonoid I]
  i : I
  X : GradedObject I C
  Y : GradedObject I C
  Z : GradedObject I C
  [ab : HasTensor X Y]
  [bc : HasTensor Y Z]
  [abc : HasTensor (tensorObj X Y) Z]
  [bca : HasTensor X (tensorObj Y Z)]
  [l : HasGoodTensor₁₂Tensor X Y Z]
  [r : HasGoodTensorTensor₂₃ X Y Z]
abbrev JFGrAsQTripleOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFGrAsQInputs C
open Classical in
noncomputable abbrev JFGrAsQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFGrAsQTripleOf C) : (let _ := S.mon; let _ := S.ab; let _ := S.bc; let _ := S.abc; let _ := S.bca; let _ := S.l; let _ := S.r; tensorObj (tensorObj S.X S.Y) S.Z S.i) ⟶ (let _ := S.mon; let _ := S.ab; let _ := S.bc; let _ := S.abc; let _ := S.bca; let _ := S.l; let _ := S.r; tensorObj S.X (tensorObj S.Y S.Z) S.i) := let _ := S.mon; let _ := S.ab; let _ := S.bc; let _ := S.abc; let _ := S.bca; let _ := S.l; let _ := S.r; (GradedObject.Monoidal.associator S.X S.Y S.Z).hom S.i
open Classical in
noncomputable abbrev JFGrAsQBackwardOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFGrAsQTripleOf C) : (let _ := S.mon; let _ := S.ab; let _ := S.bc; let _ := S.abc; let _ := S.bca; let _ := S.l; let _ := S.r; tensorObj S.X (tensorObj S.Y S.Z) S.i) ⟶ (let _ := S.mon; let _ := S.ab; let _ := S.bc; let _ := S.abc; let _ := S.bca; let _ := S.l; let _ := S.r; tensorObj (tensorObj S.X S.Y) S.Z S.i) := let _ := S.mon; let _ := S.ab; let _ := S.bc; let _ := S.abc; let _ := S.bca; let _ := S.l; let _ := S.r; (GradedObject.Monoidal.associator S.X S.Y S.Z).inv S.i
end GradedTensorAssociators
section FilteredDiagramElements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFDiQPair (C : Type) [Leanify.Types.SmallCategory C] where
  filtered : IsFiltered C
  F : C ⥤ Type
  x : Σ i, F.obj i
  y : Σ i, F.obj i
abbrev JFFDiQPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFFDiQPair C
open Classical in
noncomputable abbrev JFFDiQCoincideOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFDiQPairOf C) : Prop := Limits.Types.FilteredColimit.Rel S.F S.x S.y
open Classical in
noncomputable abbrev JFFDiQIdentifiedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFDiQPairOf C) : Prop := Relation.EqvGen S.F.ColimitTypeRel S.x S.y
end FilteredDiagramElements
section TransportLocalizedMorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLhEQMap (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  W : MorphismProperty C
  L : C ⥤ D
  M : C ⥤ E
  src : L.IsLocalization W
  tgt : M.IsLocalization W
  X : C
  Y : C
  f : L.obj X ⟶ L.obj Y
abbrev JFLhEQArrowOf (C : Type) [Leanify.Types.SmallCategory C] := JFLhEQMap C
open Classical in
noncomputable abbrev JFLhEQTransferOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLhEQArrowOf C) : JFLhEQArrowOf C := let _ := S.src; let _ := S.tgt; ⟨S.E,S.D,S.W,S.M,S.L,S.tgt,S.src,S.X,S.Y, Localization.homEquiv S.W S.L S.M S.f⟩
end TransportLocalizedMorphisms
section CompositePresieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPSCoQInputs (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  P : Presieve X
  R : ∀ ⦃Y : C⦄ ⦃f : Y ⟶ X⦄, P f → Presieve Y
abbrev JFPSCoQSubstitutionOf (C : Type) [Leanify.Types.SmallCategory C] := JFPSCoQInputs C
open Classical in
noncomputable abbrev JFPSCoQBindOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSCoQSubstitutionOf C) : JFPresieveOf C := ⟨S.X,Presieve.bind S.P S.R⟩
open Classical in
noncomputable abbrev JFPSCoQClosedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPSCoQSubstitutionOf C) : Prop := ∀ (Y : C) (f : Y ⟶ S.X) (h : S.P f) (Z : C) (g : Z ⟶ Y), S.R h g → (JFPSCoQBindOf S).2 (g ≫ f)
end CompositePresieves
section FreeYonedaEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFYevQContext (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  col : HasCoproducts.{0} D
  X : C
  M : D
  F : Cᵒᵖ ⥤ D
abbrev JFFYevQTransformationOf (C : Type) [Leanify.Types.SmallCategory C] := Σ S : JFFYevQContext C, let _ := S.col; Presheaf.freeYoneda S.X S.M ⟶ S.F
abbrev JFFYevQMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ S : JFFYevQContext C, S.M ⟶ S.F.obj (op S.X)
open Classical in
noncomputable abbrev JFFYevQEvaluateOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFYevQTransformationOf C) : JFFYevQMapOf C := let _ := S.1.col; ⟨S.1,(Presheaf.freeYonedaHomEquiv (X := S.1.X) (M := S.1.M) (F := S.1.F)) S.2⟩
open Classical in
noncomputable abbrev JFFYevQExtendOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFYevQMapOf C) : JFFYevQTransformationOf C := let _ := S.1.col; ⟨S.1,(Presheaf.freeYonedaHomEquiv (X := S.1.X) (M := S.1.M) (F := S.1.F)).symm S.2⟩
end FreeYonedaEvaluation
section TensorDistributivityMaps
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFTDscQLeftInputs (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [sum : HasBinaryCoproducts C]
  [dist : IsMonoidalLeftDistrib C]
  X : C
  Y : C
  Z : C
abbrev JFTDscQLeftTripleOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFTDscQLeftInputs C
open Classical in
noncomputable abbrev JFTDscQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTDscQLeftTripleOf C) : (let _ := S.sum; let _ := S.dist; (S.X ⊗ S.Y) ⨿ (S.X ⊗ S.Z)) ⟶ (let _ := S.sum; let _ := S.dist; S.X ⊗ (S.Y ⨿ S.Z)) := let _ := S.sum; let _ := S.dist; (leftDistrib S.X S.Y S.Z).hom
open Classical in
noncomputable abbrev JFTDscQLeftInverseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTDscQLeftTripleOf C) : (let _ := S.sum; let _ := S.dist; S.X ⊗ (S.Y ⨿ S.Z)) ⟶ (let _ := S.sum; let _ := S.dist; (S.X ⊗ S.Y) ⨿ (S.X ⊗ S.Z)) := let _ := S.sum; let _ := S.dist; (leftDistrib S.X S.Y S.Z).inv
structure JFTDscQRightInputs (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [sum : HasBinaryCoproducts C]
  [dist : IsMonoidalRightDistrib C]
  X : C
  Y : C
  Z : C
abbrev JFTDscQRightTripleOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFTDscQRightInputs C
open Classical in
noncomputable abbrev JFTDscQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTDscQRightTripleOf C) : (let _ := S.sum; let _ := S.dist; (S.Y ⊗ S.X) ⨿ (S.Z ⊗ S.X)) ⟶ (let _ := S.sum; let _ := S.dist; (S.Y ⨿ S.Z) ⊗ S.X) := let _ := S.sum; let _ := S.dist; (rightDistrib S.X S.Y S.Z).hom
open Classical in
noncomputable abbrev JFTDscQRightInverseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTDscQRightTripleOf C) : (let _ := S.sum; let _ := S.dist; (S.Y ⨿ S.Z) ⊗ S.X) ⟶ (let _ := S.sum; let _ := S.dist; (S.Y ⊗ S.X) ⨿ (S.Z ⊗ S.X)) := let _ := S.sum; let _ := S.dist; (rightDistrib S.X S.Y S.Z).inv
end TensorDistributivityMaps
section NervesOfOppositeCategories
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFNvOpQOppositeOf (A : JFCatSmallOf) : JFCatSmallOf := Cat.opFunctor.obj A
open Classical in
noncomputable abbrev JFNvOpQNerveOf (A : JFCatSmallOf) : LZSSetOf := nerveFunctor.obj A
open Classical in
noncomputable abbrev JFNvOpQComparisonOf (A : JFCatSmallOf) : JFNvOpQNerveOf (JFNvOpQOppositeOf (JFNvOpQOppositeOf A)) ⟶ JFNvOpQNerveOf A := nerveFunctor.map (Cat.opFunctorInvolutive.hom.app A)
open Classical in
noncomputable abbrev JFNvOpQInvariantOf (A : JFCatSmallOf) : Prop := IsIso (JFNvOpQComparisonOf A)
end NervesOfOppositeCategories
section SpectralDifferentialSequences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpDSQInputs (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : JFCatSmallOf
  X : Abelian.SpectralObject C I
  U : I
  V : I
  W : I
  Y : I
  Z : I
  T : I
  a : U ⟶ V
  b : V ⟶ W
  c : W ⟶ Y
  d : Y ⟶ Z
  e : Z ⟶ T
  n : ℤ
abbrev JFSpDSQInputsOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpDSQInputs C
open Classical in
noncomputable abbrev JFSpDSQKernelOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpDSQInputsOf C) : JEShortComplexOf C := S.X.dKernelSequence S.a S.b S.c S.d S.e (S.b ≫ S.c) rfl S.n (S.n+1) (S.n+1+1) (S.n+1+1+1) rfl rfl rfl
open Classical in
noncomputable abbrev JFSpDSQCokernelOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpDSQInputsOf C) : JEShortComplexOf C := S.X.dCokernelSequence S.a S.b S.c S.d S.e (S.c ≫ S.d) rfl S.n (S.n+1) (S.n+1+1) (S.n+1+1+1) rfl rfl rfl
end SpectralDifferentialSequences
section EqualArrowKernels
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEAKQKernelInputs (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  h : f = g
  src : HasKernel f
  tgt : HasKernel g
abbrev JFEAKQKernelPairOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFEAKQKernelInputs C
open Classical in
noncomputable abbrev JFEAKQKernelOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFEAKQKernelPairOf C) : (let _ := S.src; kernel S.f) ⟶ (let _ := S.tgt; kernel S.g) := let _ := S.src; let _ := S.tgt; (Limits.kernelIsoOfEq S.h).hom
structure JFEAKQCokernelInputs (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  h : f = g
  src : HasCokernel f
  tgt : HasCokernel g
abbrev JFEAKQCokernelPairOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFEAKQCokernelInputs C
open Classical in
noncomputable abbrev JFEAKQCokernelOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFEAKQCokernelPairOf C) : (let _ := S.src; cokernel S.f) ⟶ (let _ := S.tgt; cokernel S.g) := let _ := S.src; let _ := S.tgt; (Limits.cokernelIsoOfEq S.h).hom
end EqualArrowKernels
section InternalMonoidDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFInMoQMonSourceOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ D : JFCatSmallOf, Mon (D ⥤ C)
abbrev JFInMoQMonTargetOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ D : JFCatSmallOf, D ⥤ Mon C
open Classical in
noncomputable abbrev JFInMoQMonEvaluateOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFInMoQMonSourceOf C) : JFInMoQMonTargetOf C := ⟨S.1,Monoidal.MonFunctorCategoryEquivalence.functor.obj S.2⟩
open Classical in
noncomputable abbrev JFInMoQMonAssembleOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFInMoQMonTargetOf C) : JFInMoQMonSourceOf C := ⟨S.1,Monoidal.MonFunctorCategoryEquivalence.inverse.obj S.2⟩
open Classical in
noncomputable abbrev JFInMoQMonRecoverOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFInMoQMonSourceOf C) : Prop := Nonempty (S.2 ≅ (Monoidal.monFunctorCategoryEquivalence S.1 C).inverse.obj (JFInMoQMonEvaluateOf S).2)
abbrev JFInMoQComonSourceOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ D : JFCatSmallOf, Comon (D ⥤ C)
abbrev JFInMoQComonTargetOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Σ D : JFCatSmallOf, D ⥤ Comon C
open Classical in
noncomputable abbrev JFInMoQComonEvaluateOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFInMoQComonSourceOf C) : JFInMoQComonTargetOf C := ⟨S.1,Monoidal.ComonFunctorCategoryEquivalence.functor.obj S.2⟩
open Classical in
noncomputable abbrev JFInMoQComonAssembleOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFInMoQComonTargetOf C) : JFInMoQComonSourceOf C := ⟨S.1,Monoidal.ComonFunctorCategoryEquivalence.inverseObj S.2⟩
open Classical in
noncomputable abbrev JFInMoQComonRecoverOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFInMoQComonSourceOf C) : Prop := Nonempty (S.2 ≅ (Monoidal.comonFunctorCategoryEquivalence S.1 C).inverse.obj (JFInMoQComonEvaluateOf S).2)
end InternalMonoidDiagrams
section DualInternalMonoids
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDiMoQOriginalDataOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Comon C
abbrev JFDiMoQDualDataOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Mon Cᵒᵖ
open Classical in
noncomputable abbrev JFDiMoQDualOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDiMoQOriginalDataOf C) : JFDiMoQDualDataOf C := Comon.ComonToMonOpOpObj S
open Classical in
noncomputable abbrev JFDiMoQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDiMoQDualDataOf C) : JFDiMoQOriginalDataOf C := Comon.MonOpOpToComonObj S
end DualInternalMonoids
section DiagramSectionImages
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFFSeQTransportOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G : C ⥤ Type, (F ⟶ G) × F.sections
abbrev JFFSeQSectionOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F : C ⥤ Type, F.sections
open Classical in
noncomputable abbrev JFFSeQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFSeQTransportOf C) : JFFSeQSectionOf C := ⟨S.2.1,(Functor.sectionsFunctor C).map S.2.2.1 S.2.2.2⟩
open Classical in
noncomputable abbrev JFFSeQInitialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFSeQTransportOf C) : JFFSeQSectionOf C := ⟨S.1,S.2.2.2⟩
open Classical in
noncomputable abbrev JFFSeQCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFSeQSectionOf C) : Prop := ∀ (X Y : C) (f : X ⟶ Y), S.1.map f (S.2.val X) = S.2.val Y
end DiagramSectionImages
section SliceArrowProperties
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFSlAPQOverOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (W : Set (ArrowsOf C)) (f : X ⟶ Y) : Prop := (UMorphismPropertyOf W).overObj (Over.mk f)
open Classical in
noncomputable abbrev JFSlAPQUnderOf {C : Type} [Leanify.Types.SmallCategory C] {X Y : C} (W : Set (ArrowsOf C)) (f : X ⟶ Y) : Prop := (UMorphismPropertyOf W).underObj (Under.mk f)
end SliceArrowProperties
section PreservedPresievePullbacks
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFPvPPQPreservesOf.{u₁, u₂} {C : Type u₁} {D : Type u₂} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFPresieveOf C) (F : UFunctorOf C D) : Prop := F.PreservesPairwisePullbacks S.2
end PreservedPresievePullbacks
section WeightedLimitTransforms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWLiQDiagram (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  W : D ⥤ Type
  h : W.HasWeightedLimObj C
  F : D ⥤ C
  G : D ⥤ C
  a : F ⟶ G
abbrev JFWLiQDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFWLiQDiagram C
open Classical in
noncomputable abbrev JFWLiQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWLiQDataOf C) : C := let _ := S.h; S.W.weightedLimObjObj S.F
open Classical in
noncomputable abbrev JFWLiQTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWLiQDataOf C) : C := let _ := S.h; S.W.weightedLimObjObj S.G
open Classical in
noncomputable abbrev JFWLiQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWLiQDataOf C) : JFWLiQSourceOf S ⟶ JFWLiQTargetOf S := let _ := S.h; (S.W.weightedLimObj (C := C)).map S.a
open Classical in
noncomputable abbrev JFWLiQInvertibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWLiQDataOf C) : Prop := IsIso S.a
end WeightedLimitTransforms
section OppositeSnakeDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSnOpQDualOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := ShortComplex.SnakeInput Cᵒᵖ
open Classical in
noncomputable abbrev JFSnOpQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JESnakeInputOf C) : JFSnOpQDualOf C := S.op
open Classical in
noncomputable abbrev JFSnOpQConnectingOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSnOpQDualOf C) : (unop S.L₃.X₁) ⟶ (unop S.L₀.X₃) := S.δ.unop
end OppositeSnakeDiagrams
section IndexedCategoryInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIcInQData where
  I : Type
  J : Type
  D : I → JFCatSmallOf
  g : J → I
  j : J
  X : D (g j)
abbrev JFIcInQInputsOf := JFIcInQData
abbrev JFIcInQOutputOf := Σ (I : Type) (D : I → JFCatSmallOf) (i : I), (D i : Type)
open Classical in
noncomputable abbrev JFIcInQImageOf (S : JFIcInQInputsOf) : JFIcInQOutputOf := ⟨S.I,S.D, (CategoryTheory.Sigma.map (fun i => (S.D i : Type)) S.g).obj ⟨S.j,S.X⟩⟩
open Classical in
noncomputable abbrev JFIcInQInclusionOf (S : JFIcInQInputsOf) : JFIcInQOutputOf := ⟨S.I,S.D,(CategoryTheory.Sigma.incl (C := fun i => (S.D i : Type)) (S.g S.j)).obj S.X⟩
end IndexedCategoryInclusions
section InternalGroupPresheaves
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFGpYsQGrpObjectOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Grp C
abbrev JFGpYsQGrpDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Cᵒᵖ ⥤ GrpCat.{0}
open Classical in
noncomputable abbrev JFGpYsQGrpPresheafOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGpYsQGrpObjectOf C) : JFGpYsQGrpDiagramOf C := yonedaGrpObj S.X
open Classical in
noncomputable abbrev JFGpYsQGrpRepresentableOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGpYsQGrpDiagramOf C) : Prop := ∃ X : C, Nonempty ((S ⋙ forget _).RepresentableBy X)
abbrev JFGpYsQAddGrpObjectOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := AddGrp C
abbrev JFGpYsQAddGrpDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Cᵒᵖ ⥤ AddGrpCat.{0}
open Classical in
noncomputable abbrev JFGpYsQAddGrpPresheafOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGpYsQAddGrpObjectOf C) : JFGpYsQAddGrpDiagramOf C := yonedaAddGrpObj S.X
open Classical in
noncomputable abbrev JFGpYsQAddGrpRepresentableOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGpYsQAddGrpDiagramOf C) : Prop := ∃ X : C, Nonempty ((S ⋙ forget _).RepresentableBy X)
end InternalGroupPresheaves
section OpposedDiagramCones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOpConeQLeftOpSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ Cᵒᵖ), Cone F
abbrev JFOpConeQLeftOpTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ Cᵒᵖ), Cocone F.leftOp
open Classical in
noncomputable abbrev JFOpConeQLeftOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpConeQLeftOpSourceOf C) : JFOpConeQLeftOpTargetOf C := ⟨S.1,S.2.1,Limits.coconeLeftOpOfCone (F := S.2.1) S.2.2⟩
open Classical in
noncomputable abbrev JFOpConeQLeftOpBackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpConeQLeftOpTargetOf C) : JFOpConeQLeftOpSourceOf C := ⟨S.1,S.2.1,Limits.coneOfCoconeLeftOp (F := S.2.1) S.2.2⟩
abbrev JFOpConeQRightOpSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ C), Cone F
abbrev JFOpConeQRightOpTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ C), Cocone F.rightOp
open Classical in
noncomputable abbrev JFOpConeQRightOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpConeQRightOpSourceOf C) : JFOpConeQRightOpTargetOf C := ⟨S.1,S.2.1,Limits.coconeRightOpOfCone (F := S.2.1) S.2.2⟩
open Classical in
noncomputable abbrev JFOpConeQRightOpBackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpConeQRightOpTargetOf C) : JFOpConeQRightOpSourceOf C := ⟨S.1,S.2.1,Limits.coneOfCoconeRightOp (F := S.2.1) S.2.2⟩
abbrev JFOpConeQUnopSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ Cᵒᵖ), Cone F
abbrev JFOpConeQUnopTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ Cᵒᵖ), Cocone F.unop
open Classical in
noncomputable abbrev JFOpConeQUnopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpConeQUnopSourceOf C) : JFOpConeQUnopTargetOf C := ⟨S.1,S.2.1,Limits.coconeUnopOfCone (F := S.2.1) S.2.2⟩
open Classical in
noncomputable abbrev JFOpConeQUnopBackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpConeQUnopTargetOf C) : JFOpConeQUnopSourceOf C := ⟨S.1,S.2.1,Limits.coneOfCoconeUnop (F := S.2.1) S.2.2⟩
end OpposedDiagramCones
section OpposedDiagramCocones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOpCoconeQLeftOpSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ Cᵒᵖ), Cocone F
abbrev JFOpCoconeQLeftOpTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ Cᵒᵖ), Cone F.leftOp
open Classical in
noncomputable abbrev JFOpCoconeQLeftOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoconeQLeftOpSourceOf C) : JFOpCoconeQLeftOpTargetOf C := ⟨S.1,S.2.1,Limits.coneLeftOpOfCocone (F := S.2.1) S.2.2⟩
open Classical in
noncomputable abbrev JFOpCoconeQLeftOpBackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoconeQLeftOpTargetOf C) : JFOpCoconeQLeftOpSourceOf C := ⟨S.1,S.2.1,Limits.coconeOfConeLeftOp (F := S.2.1) S.2.2⟩
abbrev JFOpCoconeQRightOpSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ C), Cocone F
abbrev JFOpCoconeQRightOpTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ C), Cone F.rightOp
open Classical in
noncomputable abbrev JFOpCoconeQRightOpOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoconeQRightOpSourceOf C) : JFOpCoconeQRightOpTargetOf C := ⟨S.1,S.2.1,Limits.coneRightOpOfCocone (F := S.2.1) S.2.2⟩
open Classical in
noncomputable abbrev JFOpCoconeQRightOpBackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoconeQRightOpTargetOf C) : JFOpCoconeQRightOpSourceOf C := ⟨S.1,S.2.1,Limits.coconeOfConeRightOp (F := S.2.1) S.2.2⟩
abbrev JFOpCoconeQUnopSourceOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ Cᵒᵖ), Cocone F
abbrev JFOpCoconeQUnopTargetOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : Jᵒᵖ ⥤ Cᵒᵖ), Cone F.unop
open Classical in
noncomputable abbrev JFOpCoconeQUnopOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoconeQUnopSourceOf C) : JFOpCoconeQUnopTargetOf C := ⟨S.1,S.2.1,Limits.coneUnopOfCocone (F := S.2.1) S.2.2⟩
open Classical in
noncomputable abbrev JFOpCoconeQUnopBackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpCoconeQUnopTargetOf C) : JFOpCoconeQUnopSourceOf C := ⟨S.1,S.2.1,Limits.coconeOfConeUnop (F := S.2.1) S.2.2⟩
end OpposedDiagramCocones
section VariableDiagramCones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFVarCoQConeDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cone F
abbrev JFVarCoQConePresentationOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Σ X, ((cones J C).obj F).obj X
open Classical in
noncomputable abbrev JFVarCoQConePackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVarCoQConeDiagramOf C) : JFVarCoQConePresentationOf C := ⟨S.1,S.2.1, (Limits.Cone.equiv S.2.1).hom S.2.2⟩
open Classical in
noncomputable abbrev JFVarCoQConeUnpackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVarCoQConePresentationOf C) : JFVarCoQConeDiagramOf C := ⟨S.1,S.2.1, (Limits.Cone.equiv S.2.1).inv S.2.2⟩
open Classical in
noncomputable abbrev JFVarCoQConeVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVarCoQConeDiagramOf C) : C := (Limits.Cone.forget S.2.1).obj S.2.2
abbrev JFVarCoQCoconeDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Cocone F
abbrev JFVarCoQCoconePresentationOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : JFCatSmallOf) (F : J ⥤ C), Σ X, ((cocones J C).obj (op F)).obj X
open Classical in
noncomputable abbrev JFVarCoQCoconePackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVarCoQCoconeDiagramOf C) : JFVarCoQCoconePresentationOf C := ⟨S.1,S.2.1, (Limits.Cocone.equiv S.2.1).hom S.2.2⟩
open Classical in
noncomputable abbrev JFVarCoQCoconeUnpackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVarCoQCoconePresentationOf C) : JFVarCoQCoconeDiagramOf C := ⟨S.1,S.2.1, (Limits.Cocone.equiv S.2.1).inv S.2.2⟩
open Classical in
noncomputable abbrev JFVarCoQCoconeVertexOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVarCoQCoconeDiagramOf C) : C := (Limits.Cocone.forget S.2.1).obj S.2.2
end VariableDiagramCones
section IsomorphicDiagramLimits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIsoDLQLimitInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : D ⥤ C
  u : F ≅ G
  A : Cone F
  B : Cone G
  p : IsLimit A
  q : IsLimit B
abbrev JFIsoDLQLimitPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFIsoDLQLimitInputs C
open Classical in
noncomputable abbrev JFIsoDLQLimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIsoDLQLimitPairOf C) : S.A.pt ⟶ S.B.pt := (S.p.conePointsIsoOfNatIso S.q S.u).hom
structure JFIsoDLQColimitInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : D ⥤ C
  u : F ≅ G
  A : Cocone F
  B : Cocone G
  p : IsColimit A
  q : IsColimit B
abbrev JFIsoDLQColimitPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFIsoDLQColimitInputs C
open Classical in
noncomputable abbrev JFIsoDLQColimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIsoDLQColimitPairOf C) : S.A.pt ⟶ S.B.pt := (S.p.coconePointsIsoOfNatIso S.q S.u).hom
end IsomorphicDiagramLimits
section UniversalVertexArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUVaQLimitInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  A : Cone F
  B : Cone F
  p : IsLimit B
abbrev JFUVaQConePairOf (C : Type) [Leanify.Types.SmallCategory C] := JFUVaQLimitInputs C
open Classical in
noncomputable abbrev JFUVaQConeMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUVaQConePairOf C) : S.A.pt ⟶ S.B.pt := (S.p.liftConeMorphism S.A).hom
open Classical in
noncomputable abbrev JFUVaQConeUniqueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUVaQConePairOf C) : S.A.pt ⟶ S.B.pt := ((Limits.IsLimit.isoUniqueConeMorphism (t := S.B)).hom S.p S.A).default.hom
structure JFUVaQColimitInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  A : Cocone F
  B : Cocone F
  p : IsColimit B
abbrev JFUVaQCoconePairOf (C : Type) [Leanify.Types.SmallCategory C] := JFUVaQColimitInputs C
open Classical in
noncomputable abbrev JFUVaQCoconeMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUVaQCoconePairOf C) : S.B.pt ⟶ S.A.pt := (S.p.descCoconeMorphism S.A).hom
open Classical in
noncomputable abbrev JFUVaQCoconeUniqueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUVaQCoconePairOf C) : S.B.pt ⟶ S.A.pt := ((Limits.IsColimit.isoUniqueCoconeMorphism (t := S.B)).hom S.p S.A).default.hom
end UniversalVertexArrows
section SpectralCycleIdentifications
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpCyQPage (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  I : JFCatSmallOf
  X : Abelian.SpectralObject C I
  U : I
  V : I
  W : I
  Y : I
  a : U ⟶ V
  b : V ⟶ W
  c : W ⟶ Y
  n : ℤ
abbrev JFSpCyQInputsOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFSpCyQPage C
open Classical in
noncomputable abbrev JFSpCyQComplexOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : JEShortComplexOf C := S.X.shortComplex S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl
open Classical in
noncomputable abbrev JFSpCyQCyclesOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : (JFSpCyQComplexOf S).cycles ⟶ S.X.cycles S.a S.b (S.n+1) := (S.X.cyclesIso S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl).hom
open Classical in
noncomputable abbrev JFSpCyQOpcyclesOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFSpCyQInputsOf C) : (JFSpCyQComplexOf S).opcycles ⟶ S.X.opcycles S.b S.c (S.n+1) := (S.X.opcyclesIso S.a S.b S.c S.n (S.n+1) (S.n+1+1) rfl rfl).hom
end SpectralCycleIdentifications
section DayConvolutionCoherence
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonoidalCategory.DayConvolution
structure JFDcChQAssociatorInputs (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  X : D
  F : D ⥤ C
  G : D ⥤ C
  [fg : DayConvolution F G]
  H : D ⥤ C
  [gh : DayConvolution G H]
  [fgh : DayConvolution F (G ⊛ H)]
  [abc : DayConvolution (F ⊛ G) H]
  [left : ∀ (v : C) (d : D), PreservesColimitsOfShape (CostructuredArrow (tensor D) d) (tensorLeft v)]
  [right : ∀ (v : C) (d : D), PreservesColimitsOfShape (CostructuredArrow (tensor D) d) (tensorRight v)]
abbrev JFDcChQAssociatorPairOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFDcChQAssociatorInputs C
open Classical in
noncomputable abbrev JFDcChQAssociatorOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDcChQAssociatorPairOf C) : (let _ := S.m; let _ := S.fg; let _ := S.gh; let _ := S.fgh; let _ := S.abc; let _ := S.left; let _ := S.right; ((S.F ⊛ S.G) ⊛ S.H).obj S.X) ⟶ (let _ := S.m; let _ := S.fg; let _ := S.gh; let _ := S.fgh; let _ := S.abc; let _ := S.left; let _ := S.right; (S.F ⊛ S.G ⊛ S.H).obj S.X) := let _ := S.m; let _ := S.fg; let _ := S.gh; let _ := S.fgh; let _ := S.abc; let _ := S.left; let _ := S.right; (MonoidalCategory.DayConvolution.associator S.F S.G S.H).hom.app S.X
structure JFDcChQBraidingInputs (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  X : D
  F : D ⥤ C
  G : D ⥤ C
  [fg : DayConvolution F G]
  [gf : DayConvolution G F]
  [bc : BraidedCategory C]
  [bd : BraidedCategory D]
abbrev JFDcChQBraidingPairOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFDcChQBraidingInputs C
open Classical in
noncomputable abbrev JFDcChQBraidingOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDcChQBraidingPairOf C) : (let _ := S.m; let _ := S.fg; let _ := S.gf; let _ := S.bc; let _ := S.bd; (S.F ⊛ S.G).obj S.X) ⟶ (let _ := S.m; let _ := S.fg; let _ := S.gf; let _ := S.bc; let _ := S.bd; (S.G ⊛ S.F).obj S.X) := let _ := S.m; let _ := S.fg; let _ := S.gf; let _ := S.bc; let _ := S.bd; (MonoidalCategory.DayConvolution.braiding S.F S.G).hom.app S.X
end DayConvolutionCoherence
section LeibnizBifunctorArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLbFnQPushoutInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ E ⥤ C
  f : Arrow D
  g : Arrow E
  h : HasPushouts C
abbrev JFLbFnQPushoutPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFLbFnQPushoutInputs C
open Classical in
noncomputable abbrev JFLbFnQPushoutOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLbFnQPushoutPairOf C) : (let _ := S.h; (((Functor.leibnizPushout S.F).obj S.f).obj S.g).left) ⟶ (let _ := S.h; (((Functor.leibnizPushout S.F).obj S.f).obj S.g).right) := let _ := S.h; (((Functor.leibnizPushout S.F).obj S.f).obj S.g).hom
open Classical in
noncomputable abbrev JFLbFnQPushoutDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLbFnQPushoutPairOf C) : (let _ := S.h; (((Functor.leibnizPushout S.F).obj S.f).obj S.g).left) ⟶ (let _ := S.h; (((Functor.leibnizPushout S.F).obj S.f).obj S.g).right) := let _ := S.h; (Functor.PushoutObjObj.ofHasPushout S.F S.f.hom S.g.hom).ι
structure JFLbFnQPullbackInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : Dᵒᵖ ⥤ E ⥤ C
  f : Arrow D
  g : Arrow E
  h : HasPullbacks C
abbrev JFLbFnQPullbackPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFLbFnQPullbackInputs C
open Classical in
noncomputable abbrev JFLbFnQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLbFnQPullbackPairOf C) : (let _ := S.h; (((Functor.leibnizPullback S.F).obj (op S.f)).obj S.g).left) ⟶ (let _ := S.h; (((Functor.leibnizPullback S.F).obj (op S.f)).obj S.g).right) := let _ := S.h; (((Functor.leibnizPullback S.F).obj (op S.f)).obj S.g).hom
open Classical in
noncomputable abbrev JFLbFnQPullbackDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLbFnQPullbackPairOf C) : (let _ := S.h; (((Functor.leibnizPullback S.F).obj (op S.f)).obj S.g).left) ⟶ (let _ := S.h; (((Functor.leibnizPullback S.F).obj (op S.f)).obj S.g).right) := let _ := S.h; (Functor.PullbackObjObj.ofHasPullback S.F S.f.hom S.g.hom).π
end LeibnizBifunctorArrows
section DerivedTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDrTCQLeftInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  W : MorphismProperty D
  L : D ⥤ E
  [loc : L.IsLocalization W]
  F : D ⥤ C
  G : D ⥤ C
  t : F ⟶ G
  P : E ⥤ C
  Q : E ⥤ C
  a : L ⋙ P ⟶ F
  b : L ⋙ Q ⟶ G
  [src : P.IsLeftDerivedFunctor a W]
  [tgt : Q.IsLeftDerivedFunctor b W]
  X : D
abbrev JFDrTCQLeftPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFDrTCQLeftInputs C
open Classical in
noncomputable abbrev JFDrTCQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDrTCQLeftPairOf C) : S.P.obj (S.L.obj S.X) ⟶ S.Q.obj (S.L.obj S.X) := let _ := S.loc; let _ := S.src; let _ := S.tgt; (Functor.leftDerivedNatTrans S.P S.Q S.a S.b S.W S.t).app (S.L.obj S.X)
open Classical in
noncomputable abbrev JFDrTCQLeftSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDrTCQLeftPairOf C) : Prop := JFDrTCQLeftOf S ≫ S.b.app S.X = S.a.app S.X ≫ S.t.app S.X
structure JFDrTCQRightInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  W : MorphismProperty D
  L : D ⥤ E
  [loc : L.IsLocalization W]
  F : D ⥤ C
  G : D ⥤ C
  t : F ⟶ G
  P : E ⥤ C
  Q : E ⥤ C
  a : F ⟶ L ⋙ P
  b : G ⟶ L ⋙ Q
  [src : P.IsRightDerivedFunctor a W]
  [tgt : Q.IsRightDerivedFunctor b W]
  X : D
abbrev JFDrTCQRightPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFDrTCQRightInputs C
open Classical in
noncomputable abbrev JFDrTCQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDrTCQRightPairOf C) : S.P.obj (S.L.obj S.X) ⟶ S.Q.obj (S.L.obj S.X) := let _ := S.loc; let _ := S.src; let _ := S.tgt; (Functor.rightDerivedNatTrans S.P S.Q S.a S.b S.W S.t).app (S.L.obj S.X)
open Classical in
noncomputable abbrev JFDrTCQRightSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDrTCQRightPairOf C) : Prop := S.a.app S.X ≫ JFDrTCQRightOf S = S.t.app S.X ≫ S.b.app S.X
end DerivedTransformationComponents
section FunctorParameterRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrReQValues (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : D ⥤ C
  A : D ⥤ Type
  B : D ⥤ Type
  q : A ⟶ B
  u : Functor.HomObj F G B
  X : D
  a : A.obj X
abbrev JFPrReQDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrReQValues C
open Classical in
noncomputable abbrev JFPrReQRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrReQDataOf C) : S.F.obj S.X ⟶ S.G.obj S.X := ((Functor.homObjFunctor S.F S.G).map S.q.op S.u).app S.X S.a
open Classical in
noncomputable abbrev JFPrReQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrReQDataOf C) : S.F.obj S.X ⟶ S.G.obj S.X := (Functor.HomObj.map S.q S.u).app S.X S.a
end FunctorParameterRestriction
section CurriedMonoidalActions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFCurAcQValues (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  [act : MonoidalLeftAction D C]
  X : D
  Y : D
  f : X ⟶ Y
  Z : C
abbrev JFCurAcQDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFCurAcQValues C
open Classical in
noncomputable abbrev JFCurAcQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCurAcQDataOf C) : (let _ := S.m; let _ := S.act; ((MonoidalCategory.MonoidalLeftAction.curriedAction S.D C).obj S.X).obj S.Z) ⟶ (let _ := S.m; let _ := S.act; ((MonoidalCategory.MonoidalLeftAction.curriedAction S.D C).obj S.Y).obj S.Z) := let _ := S.m; let _ := S.act; ((MonoidalCategory.MonoidalLeftAction.curriedActionMop S.D C).map S.f).unmop.app S.Z
open Classical in
noncomputable abbrev JFCurAcQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCurAcQDataOf C) : (let _ := S.m; let _ := S.act; ((MonoidalCategory.MonoidalLeftAction.curriedAction S.D C).obj S.X).obj S.Z) ⟶ (let _ := S.m; let _ := S.act; ((MonoidalCategory.MonoidalLeftAction.curriedAction S.D C).obj S.Y).obj S.Z) := let _ := S.m; let _ := S.act; ((MonoidalCategory.MonoidalLeftAction.curriedAction S.D C).map S.f).app S.Z
end CurriedMonoidalActions
section LocalizerArrowImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocIQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  B : JFCatSmallOf
  W : MorphismProperty D
  V : MorphismProperty E
  u : LocalizerMorphism W V
  L : D ⥤ B
  M : E ⥤ C
  src : L.IsLocalization W
  tgt : M.IsLocalization V
  X : D
  Y : D
  f : L.obj X ⟶ L.obj Y
abbrev JFLocIQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocIQData C
open Classical in
noncomputable abbrev JFLocIQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocIQDiagramOf C) : S.M.obj (S.u.functor.obj S.X) ⟶ S.M.obj (S.u.functor.obj S.Y) := let _ := S.src; let _ := S.tgt; S.u.homMap S.L S.M S.f
open Classical in
noncomputable abbrev JFLocIQCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocIQDiagramOf C) : Prop := ∀ f : S.X ⟶ S.Y, S.f = S.L.map f → JFLocIQImageOf S = S.M.map (S.u.functor.map f)
end LocalizerArrowImages
section PointwiseExternalProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExtPQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  F : D ⥤ C
  G : E ⥤ C
  X : D
  Y : E
abbrev JFExtPQEvaluationOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFExtPQData C
open Classical in
noncomputable abbrev JFExtPQProductOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPQEvaluationOf C) : C := ((MonoidalCategory.externalProductBifunctor S.D S.E C).obj (S.F,S.G)).obj (S.X,S.Y)
open Classical in
noncomputable abbrev JFExtPQCurriedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFExtPQEvaluationOf C) : C := ((((MonoidalCategory.externalProductBifunctorCurried S.D S.E C).obj S.F).obj S.G).obj S.X).obj S.Y
end PointwiseExternalProducts
section SliceDiagramEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlDEQOverInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  A : Cocone F
  X : D
abbrev JFSlDEQOverDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlDEQOverInputs C
open Classical in
noncomputable abbrev JFSlDEQOverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDEQOverDataOf C) : S.F.obj S.X ⟶ S.A.pt := ((Over.lift S.F S.A.ι).obj S.X).hom
open Classical in
noncomputable abbrev JFSlDEQOverLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDEQOverDataOf C) : S.F.obj S.X ⟶ S.A.pt := S.A.ι.app S.X
structure JFSlDEQUnderInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  A : Cone F
  X : D
abbrev JFSlDEQUnderDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlDEQUnderInputs C
open Classical in
noncomputable abbrev JFSlDEQUnderOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDEQUnderDataOf C) : S.A.pt ⟶ S.F.obj S.X := ((Under.lift S.F S.A.π).obj S.X).hom
open Classical in
noncomputable abbrev JFSlDEQUnderLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlDEQUnderDataOf C) : S.A.pt ⟶ S.F.obj S.X := S.A.π.app S.X
end SliceDiagramEvaluations
section SliceSectionCurrying
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalClosed
structure JFSlSCQContext (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  I : C
  X : Over I
  A : C
  [br : BraidedCategory C]
  [closed : Closed I]
  [pb : ChosenPullbacksAlong (curryRightUnitorHom I)]
abbrev JFSlSCQSectionOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ S : JFSlSCQContext C, (toOver S.I).obj S.A ⟶ S.X
abbrev JFSlSCQMapOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ S : JFSlSCQContext C, let _ := S.closed; let _ := S.pb; S.A ⟶ (Over.sections S.I).obj S.X
open Classical in
noncomputable abbrev JFSlSCQObjectOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFSlSCQSectionOf C) : C := let _ := S.1.closed; let _ := S.1.pb; (Over.sections S.1.I).obj S.1.X
open Classical in
noncomputable abbrev JFSlSCQCurryOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFSlSCQSectionOf C) : JFSlSCQMapOf C := let _ := S.1.closed; let _ := S.1.pb; let _ := S.1.br; ⟨S.1,Over.sectionsCurry S.2⟩
open Classical in
noncomputable abbrev JFSlSCQUncurryOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFSlSCQMapOf C) : JFSlSCQSectionOf C := let _ := S.1.closed; let _ := S.1.pb; let _ := S.1.br; ⟨S.1,Over.sectionsUncurry S.2⟩
end SliceSectionCurrying
section PresieveFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFaQChangeInputs (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  T : Presieve Y
  h : T.HasPullbacks f
structure JFPrFaQComparisonInputs (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  T : Presieve Y
  R : Presieve X
abbrev JFPrFaQChangeOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFaQChangeInputs C
abbrev JFPrFaQComparisonOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFaQComparisonInputs C
open Classical in
noncomputable abbrev JFPrFaQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFaQChangeOf C) : JFPrFaQComparisonOf C := let _ := S.h; ⟨S.X,S.Y,S.f,S.T,Presieve.pullbackArrows S.f S.T⟩
open Classical in
noncomputable abbrev JFPrFaQFactorsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFaQComparisonOf C) : Prop := S.R.FactorsThruAlong S.T S.f
end PresieveFactorizations
section NestedSubfunctorInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNsFuQPair (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  A : Subfunctor F
  B : Subfunctor F
  h : A ≤ B
abbrev JFNsFuQPairOf (C : Type) [Leanify.Types.SmallCategory C] := JFNsFuQPair C
abbrev JFNsFuQMapOf (C : Type) [Leanify.Types.SmallCategory C] := Σ F G : C ⥤ Type, F ⟶ G
open Classical in
noncomputable abbrev JFNsFuQIncludeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNsFuQPairOf C) : JFNsFuQMapOf C := ⟨S.A.toFunctor,S.B.toFunctor,Subfunctor.homOfLe S.h⟩
open Classical in
noncomputable abbrev JFNsFuQMonoOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNsFuQMapOf C) : Prop := Mono S.2.2
end NestedSubfunctorInclusions
section SubobjectPresheafValues
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSubPVQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] := Σ (X Y : C), (X ⟶ Y) × Subobject Y
abbrev JFSubPVQResultOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] := Σ X : C, Subobject X
open Classical in
noncomputable abbrev JFSubPVQRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFSubPVQDiagramOf C) : JFSubPVQResultOf C := ⟨S.1,(Subobject.presheaf C).map S.2.2.1.op S.2.2.2⟩
open Classical in
noncomputable abbrev JFSubPVQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFSubPVQDiagramOf C) : JFSubPVQResultOf C := ⟨S.1,(Subobject.pullback S.2.2.1).obj S.2.2.2⟩
end SubobjectPresheafValues
section LinearYonedaComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLyCpQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  R : Type
  [ring : Ring R]
  [linear : CategoryTheory.Linear R C]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFLyCpQPairOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFLyCpQData C
open Classical in
noncomputable abbrev JFLyCpQYonedaOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFLyCpQPairOf C) : S.X ⟶ S.Z := let _ := S.ring; let _ := S.linear; ((linearYoneda S.R C).map S.g).app (op S.X) S.f
open Classical in
noncomputable abbrev JFLyCpQCoyonedaOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFLyCpQPairOf C) : S.X ⟶ S.Z := let _ := S.ring; let _ := S.linear; ((linearCoyoneda S.R C).map S.f.op).app S.Z S.g
end LinearYonedaComposition
section ReversedUniversalSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpSqQPullbackInputs (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ
  Y : Cᵒᵖ
  Z : Cᵒᵖ
  f : X ⟶ Z
  g : Y ⟶ Z
  h : HasPullback f g
abbrev JFOpSqQPullbackInputsOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSqQPullbackInputs C
open Classical in
noncomputable abbrev JFOpSqQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqQPullbackInputsOf C) : (let _ := S.h; pushout S.f.unop S.g.unop) ⟶ (let _ := S.h; unop (pullback S.f S.g)) := let _ := S.h; (Limits.pullbackIsoOpPushout S.f S.g).hom.unop
structure JFOpSqQPushoutInputs (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ
  Y : Cᵒᵖ
  Z : Cᵒᵖ
  f : X ⟶ Z
  g : X ⟶ Y
  h : HasPushout f g
abbrev JFOpSqQPushoutInputsOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSqQPushoutInputs C
open Classical in
noncomputable abbrev JFOpSqQPushoutOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqQPushoutInputsOf C) : (let _ := S.h; pullback S.f.unop S.g.unop) ⟶ (let _ := S.h; unop (pushout S.f S.g)) := let _ := S.h; (Limits.pushoutIsoOpPullback S.f S.g).hom.unop
end ReversedUniversalSquares
section DiagonalPullbackIdentification
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiPbQData (C : Type) [Leanify.Types.SmallCategory C] [HasPullbacks C] where
  X : C
  Y : C
  U : C
  V : C
  W : C
  f : X ⟶ Y
  i : U ⟶ Y
  a : V ⟶ pullback f i
  b : W ⟶ pullback f i
abbrev JFDiPbQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] := JFDiPbQData C
open Classical in
noncomputable abbrev JFDiPbQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFDiPbQDiagramOf C) : (Arrow.mk (Limits.pullbackDiagonalMapIso S.f S.i S.a S.b).hom).left ⟶ pullback S.a S.b := (Limits.pullbackDiagonalMapIso S.f S.i S.a S.b).hom
open Classical in
noncomputable abbrev JFDiPbQInverseOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasPullbacks C] (S : JFDiPbQDiagramOf C) : pullback S.a S.b ⟶ (Arrow.mk (Limits.pullbackDiagonalMapIso S.f S.i S.a S.b).hom).left := (Limits.pullbackDiagonalMapIso S.f S.i S.a S.b).inv
end DiagonalPullbackIdentification
section FreeReflexiveCategories
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFFrRqQFreeOf (S : JFSSzReflQuivOf) : JFCatSmallOf := Cat.freeRefl.obj S
open Classical in
noncomputable abbrev JFFrRqQInhabitedOf (S : JFSSzReflQuivOf) : Prop := Nonempty S
end FreeReflexiveCategories
section DoldKanRetracts
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
abbrev JFDKrQSimplicialOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasFiniteCoproducts C] := Karoubi (SimplicialObject C)
abbrev JFDKrQChainOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasFiniteCoproducts C] := Karoubi (ChainComplex C ℕ)
open Classical in
noncomputable abbrev JFDKrQNormalizeOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasFiniteCoproducts C] (S : JFDKrQSimplicialOf C) : JFDKrQChainOf C := Preadditive.DoldKan.N.obj S
open Classical in
noncomputable abbrev JFDKrQDenormalizeOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasFiniteCoproducts C] (S : JFDKrQChainOf C) : JFDKrQSimplicialOf C := Preadditive.DoldKan.Γ.obj S
open Classical in
noncomputable abbrev JFDKrQUnitOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasFiniteCoproducts C] (S : JFDKrQSimplicialOf C) : Prop := let e := Preadditive.DoldKan.equivalence (C := C); Nonempty (S ≅ e.inverse.obj (e.functor.obj S))
open Classical in
noncomputable abbrev JFDKrQCounitOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [Limits.HasFiniteCoproducts C] (S : JFDKrQChainOf C) : Prop := let e := Preadditive.DoldKan.equivalence (C := C); Nonempty (e.functor.obj (e.inverse.obj S) ≅ S)
end DoldKanRetracts
section EnrichedConicalDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnCdQInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  V : JFCatSmallOf
  [m : MonoidalCategory V]
  [e : EnrichedOrdinaryCategory V C]
  F : D ⥤ C
abbrev JFEnCdQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnCdQInputs C
open Classical in
noncomputable abbrev JFEnCdQConicalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnCdQDiagramOf C) : Prop := let _ := S.m; let _ := S.e; Enriched.HasConicalLimit S.V S.F
open Classical in
noncomputable abbrev JFEnCdQOrdinaryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnCdQDiagramOf C) : Prop := HasLimit S.F
end EnrichedConicalDiagrams
section DiscreteMonoidalImages
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
abbrev JFDscMQProductDataOf := Σ M N : MonCat.{0}, (M →* N) × M × M
abbrev JFDscMQProductTargetOf := Σ N : MonCat.{0}, (N : Type)
open Classical in
noncomputable abbrev JFDscMQProductImageOf (S : JFDscMQProductDataOf) : JFDscMQProductTargetOf := let F := Discrete.monoidalFunctor S.2.2.1; let X := Discrete.mk S.2.2.2.1; let Y := Discrete.mk S.2.2.2.2; ⟨S.2.1,(F.obj (X ⊗ Y)).as⟩
open Classical in
noncomputable abbrev JFDscMQProductSeparateOf (S : JFDscMQProductDataOf) : JFDscMQProductTargetOf := let F := Discrete.monoidalFunctor S.2.2.1; let X := Discrete.mk S.2.2.2.1; let Y := Discrete.mk S.2.2.2.2; ⟨S.2.1,(F.obj X ⊗ F.obj Y).as⟩
abbrev JFDscMQSumDataOf := Σ M N : AddMonCat.{0}, (M →+ N) × M × M
abbrev JFDscMQSumTargetOf := Σ N : AddMonCat.{0}, (N : Type)
open Classical in
noncomputable abbrev JFDscMQSumImageOf (S : JFDscMQSumDataOf) : JFDscMQSumTargetOf := let F := Discrete.addMonoidalFunctor S.2.2.1; let X := Discrete.mk S.2.2.2.1; let Y := Discrete.mk S.2.2.2.2; ⟨S.2.1,(F.obj (X ⊗ Y)).as⟩
open Classical in
noncomputable abbrev JFDscMQSumSeparateOf (S : JFDscMQSumDataOf) : JFDscMQSumTargetOf := let F := Discrete.addMonoidalFunctor S.2.2.1; let X := Discrete.mk S.2.2.2.1; let Y := Discrete.mk S.2.2.2.2; ⟨S.2.1,(F.obj X ⊗ F.obj Y).as⟩
end DiscreteMonoidalImages
section StrongCartesianFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStCaQInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  P : C ⥤ D
  R : D
  S : D
  T : D
  X : C
  Y : C
  Z : C
  f : S ⟶ T
  g : R ⟶ S
  h : R ⟶ T
  eq : h = g ≫ f
  u : Y ⟶ Z
  v : X ⟶ Z
  cart : P.IsStronglyCartesian f u
  lift : P.IsHomLift h v
abbrev JFStCaQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFStCaQInputs C
open Classical in
noncomputable abbrev JFStCaQFactorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCaQDiagramOf C) : S.X ⟶ S.Y := let _ := S.cart; let _ := S.lift; Functor.IsStronglyCartesian.map S.P S.f S.u S.eq S.v
open Classical in
noncomputable abbrev JFStCaQCommutesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCaQDiagramOf C) : Prop := JFStCaQFactorOf S ≫ S.u = S.v
end StrongCartesianFactors
section BicategoryAdjointExistence
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFBcAdQLeftOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKCellOf C) : Prop := Bicategory.IsLeftAdjoint S.2.2
open Classical in
noncomputable abbrev JFBcAdQRightOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBKCellOf C) : Prop := Bicategory.IsRightAdjoint S.2.2
end BicategoryAdjointExistence
section EventualRangeStabilization
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFEvRaQMittagOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnRdReducedOf C) : Prop := S.IsMittagLeffler
open Classical in
noncomputable abbrev JFEvRaQAttainedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnRdReducedOf C) : Prop := ∀ j : C, ∃ (i : C) (f : i ⟶ j), S.eventualRange j = Set.range (S.map f)
end EventualRangeStabilization
section FunctorDensityLoci
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFDenLQLocusOf.{u₁, u₂} {C : Type u₁} {D : Type u₂} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (F : UFunctorOf C D) : Set D := { Y | F.isDenseAt Y }
end FunctorDensityLoci
section KaroubiComplexReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Idempotents
abbrev JFKrCxQOriginalOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := Σ (I : Type) (c : ComplexShape I), Karoubi (HomologicalComplex C c)
abbrev JFKrCxQDegreewiseOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := Σ (I : Type) (c : ComplexShape I), HomologicalComplex (Karoubi C) c
open Classical in
noncomputable abbrev JFKrCxQSeparateOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKrCxQOriginalOf C) : JFKrCxQDegreewiseOf C := ⟨S.1,S.2.1,Idempotents.KaroubiHomologicalComplexEquivalence.Functor.obj S.2.2⟩
open Classical in
noncomputable abbrev JFKrCxQAssembleOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKrCxQDegreewiseOf C) : JFKrCxQOriginalOf C := ⟨S.1,S.2.1,Idempotents.KaroubiHomologicalComplexEquivalence.Inverse.obj S.2.2⟩
open Classical in
noncomputable abbrev JFKrCxQUnitOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKrCxQOriginalOf C) : Prop := Nonempty (S.2.2 ≅ (JFKrCxQAssembleOf (JFKrCxQSeparateOf S)).2.2)
open Classical in
noncomputable abbrev JFKrCxQCounitOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFKrCxQDegreewiseOf C) : Prop := Nonempty ((JFKrCxQSeparateOf (JFKrCxQAssembleOf S)).2.2 ≅ S.2.2)
end KaroubiComplexReconstruction
section ChosenWedgeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChWLQEndInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : Dᵒᵖ ⥤ D ⥤ C
  X : D
  Y : D
  f : X ⟶ Y
  h : ChosenEndsOfShape D C
abbrev JFChWLQEndDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFChWLQEndInputs C
open Classical in
noncomputable abbrev JFChWLQEndFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChWLQEndDiagramOf C) : (let _ := S.h; Limits.chosenEnd S.F) ⟶ (S.F.obj (op S.X)).obj S.X := let _ := S.h; Limits.chosenEnd.π S.F S.X
open Classical in
noncomputable abbrev JFChWLQEndSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChWLQEndDiagramOf C) : (let _ := S.h; Limits.chosenEnd S.F) ⟶ (S.F.obj (op S.Y)).obj S.Y := let _ := S.h; Limits.chosenEnd.π S.F S.Y
open Classical in
noncomputable abbrev JFChWLQEndConditionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChWLQEndDiagramOf C) : Prop := JFChWLQEndFirstOf S ≫ (S.F.obj (op S.X)).map S.f = JFChWLQEndSecondOf S ≫ (S.F.map S.f.op).app S.Y
structure JFChWLQCoendInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : Dᵒᵖ ⥤ D ⥤ C
  X : D
  Y : D
  f : X ⟶ Y
  h : ChosenCoendsOfShape D C
abbrev JFChWLQCoendDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFChWLQCoendInputs C
open Classical in
noncomputable abbrev JFChWLQCoendFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChWLQCoendDiagramOf C) : (S.F.obj (op S.X)).obj S.X ⟶ (let _ := S.h; Limits.chosenCoend S.F) := let _ := S.h; Limits.chosenCoend.ι S.F S.X
open Classical in
noncomputable abbrev JFChWLQCoendSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChWLQCoendDiagramOf C) : (S.F.obj (op S.Y)).obj S.Y ⟶ (let _ := S.h; Limits.chosenCoend S.F) := let _ := S.h; Limits.chosenCoend.ι S.F S.Y
open Classical in
noncomputable abbrev JFChWLQCoendConditionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChWLQCoendDiagramOf C) : Prop := (S.F.map S.f.op).app S.X ≫ JFChWLQCoendFirstOf S = (S.F.obj (op S.Y)).map S.f ≫ JFChWLQCoendSecondOf S
end ChosenWedgeLegs
section KernelAndImageSubobjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKisQSquare (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  X : C
  Y : C
  U : C
  V : C
  f : X ⟶ Y
  g : U ⟶ V
  sq : Arrow.mk f ⟶ Arrow.mk g
  src : HasKernel f
  tgt : HasKernel g
abbrev JFKisQKernelSquareOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFKisQSquare C
open Classical in
noncomputable abbrev JFKisQKernelOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFKisQKernelSquareOf C) : (let _ := S.src; (kernelSubobject S.f : C)) ⟶ (let _ := S.tgt; (kernelSubobject S.g : C)) := let _ := S.src; let _ := S.tgt; kernelSubobjectMap S.sq
open Classical in
noncomputable abbrev JFKisQKernelCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFKisQKernelSquareOf C) : Prop := let _ := S.src; let _ := S.tgt; JFKisQKernelOf S ≫ (kernelSubobject S.g).arrow = (kernelSubobject S.f).arrow ≫ S.sq.left
structure JFKisQArrow (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  h : HasImage f
abbrev JFKisQImageDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFKisQArrow C
open Classical in
noncomputable abbrev JFKisQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKisQImageDataOf C) : S.X ⟶ (let _ := S.h; (imageSubobject S.f : C)) := let _ := S.h; factorThruImageSubobject S.f
open Classical in
noncomputable abbrev JFKisQImageCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKisQImageDataOf C) : Prop := let _ := S.h; JFKisQImageOf S ≫ (imageSubobject S.f).arrow = S.f
end KernelAndImageSubobjects
section GroupoidFunctorImages
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFGpdFQFunctorOf := Σ X Y : Grpd.{0,0}, X ⟶ Y
abbrev JFGpdFQArrowOf := Σ X Y : JFCatSmallOf, X ⟶ Y
open Classical in
noncomputable abbrev JFGpdFQForgetOf (S : JFGpdFQFunctorOf) : JFGpdFQArrowOf := ⟨_,_,Grpd.forgetToCat.map S.2.2⟩
open Classical in
noncomputable abbrev JFGpdFQDetectedOf (S : JFGpdFQFunctorOf) : Prop := ∀ G : S.1 ⟶ S.2.1, Grpd.forgetToCat.map S.2.2 = Grpd.forgetToCat.map G → S.2.2 = G
end GroupoidFunctorImages
section ChosenTerminalPoints
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFTermPQPointDataOf (C : Type) [Leanify.Types.SmallCategory C] := Cat.chosenTerminal.{0,0} ⥤ C
open Classical in
noncomputable abbrev JFTermPQPointOf {C : Type} [Leanify.Types.SmallCategory C] (X : C) : JFTermPQPointDataOf C := Cat.fromChosenTerminalEquiv.symm X
open Classical in
noncomputable abbrev JFTermPQSelectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTermPQPointDataOf C) : C := Cat.fromChosenTerminalEquiv S
end ChosenTerminalPoints
section SingletonDiagramCocones
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSingCoQDataOf := Σ J : JFCatSmallOf, Cocone (Limits.Types.constPUnitFunctor.{0} J)
open Classical in
noncomputable abbrev JFSingCoQCanonicalOf (S : JFCatSmallOf) : JFSingCoQDataOf := ⟨S,Limits.Types.pUnitCocone S⟩
open Classical in
noncomputable abbrev JFSingCoQColimitingOf (S : JFSingCoQDataOf) : Prop := Nonempty (IsColimit S.2)
open Classical in
noncomputable abbrev JFSingCoQConnectedOf (S : JFCatSmallOf) : Prop := IsConnected S
end SingletonDiagramCocones
section DayUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonoidalCategory.DayConvolution
structure JFDCunQLeftInputs (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  X : D
  F : D ⥤ C
  U : D ⥤ C
  [unit : DayConvolutionUnit U]
  [conv : DayConvolution U F]
  [pres : ∀ (v : C) (d : D), PreservesColimitsOfShape (CostructuredArrow (Functor.fromPUnit.{0} (𝟙_ D)) d) (tensorRight v)]
abbrev JFDCunQLeftDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFDCunQLeftInputs C
open Classical in
noncomputable abbrev JFDCunQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCunQLeftDiagramOf C) : (let _ := S.m; let _ := S.unit; let _ := S.conv; let _ := S.pres; (S.U ⊛ S.F).obj S.X) ⟶ S.F.obj S.X := let _ := S.m; let _ := S.unit; let _ := S.conv; let _ := S.pres; (MonoidalCategory.DayConvolutionUnit.leftUnitor S.U S.F).hom.app S.X
structure JFDCunQRightInputs (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFCatSmallOf
  [m : MonoidalCategory D]
  X : D
  F : D ⥤ C
  U : D ⥤ C
  [unit : DayConvolutionUnit U]
  [conv : DayConvolution F U]
  [pres : ∀ (v : C) (d : D), PreservesColimitsOfShape (CostructuredArrow (Functor.fromPUnit.{0} (𝟙_ D)) d) (tensorLeft v)]
abbrev JFDCunQRightDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFDCunQRightInputs C
open Classical in
noncomputable abbrev JFDCunQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFDCunQRightDiagramOf C) : (let _ := S.m; let _ := S.unit; let _ := S.conv; let _ := S.pres; (S.F ⊛ S.U).obj S.X) ⟶ S.F.obj S.X := let _ := S.m; let _ := S.unit; let _ := S.conv; let _ := S.pres; (MonoidalCategory.DayConvolutionUnit.rightUnitor S.U S.F).hom.app S.X
end DayUnitComponents
section PointwiseRangeFactorization
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFPwrFQRangeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNsFuQMapOf C) : JFNsFuQMapOf C := ⟨S.1,_,Subfunctor.toRange S.2.2⟩
open Classical in
noncomputable abbrev JFPwrFQEpicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNsFuQMapOf C) : Prop := Epi S.2.2
open Classical in
noncomputable abbrev JFPwrFQInvertibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNsFuQMapOf C) : Prop := IsIso S.2.2
end PointwiseRangeFactorization
section YonedaGroupMorphisms
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFYGmQGrpArrowOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ X Y : Grp C, X ⟶ Y
abbrev JFYGmQGrpMapOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ X Y : Grp C, yonedaGrp.obj X ⟶ yonedaGrp.obj Y
open Classical in
noncomputable abbrev JFYGmQGrpImageOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFYGmQGrpArrowOf C) : JFYGmQGrpMapOf C := ⟨S.1,S.2.1,yonedaGrp.map S.2.2⟩
open Classical in
noncomputable abbrev JFYGmQGrpRecoverOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFYGmQGrpMapOf C) : JFYGmQGrpArrowOf C := ⟨S.1,S.2.1,yonedaGrpFullyFaithful.preimage S.2.2⟩
abbrev JFYGmQAddGrpArrowOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ X Y : AddGrp C, X ⟶ Y
abbrev JFYGmQAddGrpMapOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := Σ X Y : AddGrp C, yonedaAddGrp.obj X ⟶ yonedaAddGrp.obj Y
open Classical in
noncomputable abbrev JFYGmQAddGrpImageOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFYGmQAddGrpArrowOf C) : JFYGmQAddGrpMapOf C := ⟨S.1,S.2.1,yonedaAddGrp.map S.2.2⟩
open Classical in
noncomputable abbrev JFYGmQAddGrpRecoverOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFYGmQAddGrpMapOf C) : JFYGmQAddGrpArrowOf C := ⟨S.1,S.2.1,yonedaAddGrpFullyFaithful.preimage S.2.2⟩
end YonedaGroupMorphisms
section ZeroCoordinateRetractions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZcrQProductInputs (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  I : Type
  iEq : DecidableEq I
  F : I → C
  i : I
  ex : HasProduct F
abbrev JFZcrQProductDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFZcrQProductInputs C
open Classical in
noncomputable abbrev JFZcrQProductInjectionOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFZcrQProductDiagramOf C) : S.F S.i ⟶ (let _ := S.ex; ∏ᶜ S.F) := let _ := S.iEq; let _ := S.ex; Limits.Pi.ι S.F S.i
open Classical in
noncomputable abbrev JFZcrQProductProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFZcrQProductDiagramOf C) : (let _ := S.ex; ∏ᶜ S.F) ⟶ S.F S.i := let _ := S.iEq; let _ := S.ex; Limits.Pi.π S.F S.i
structure JFZcrQCoproductInputs (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] where
  I : Type
  iEq : DecidableEq I
  F : I → C
  i : I
  ex : HasCoproduct F
abbrev JFZcrQCoproductDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := JFZcrQCoproductInputs C
open Classical in
noncomputable abbrev JFZcrQCoproductInjectionOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFZcrQCoproductDiagramOf C) : S.F S.i ⟶ (let _ := S.ex; ∐ S.F) := let _ := S.iEq; let _ := S.ex; Limits.Sigma.ι S.F S.i
open Classical in
noncomputable abbrev JFZcrQCoproductProjectionOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFZcrQCoproductDiagramOf C) : (let _ := S.ex; ∐ S.F) ⟶ S.F S.i := let _ := S.iEq; let _ := S.ex; Limits.Sigma.π S.F S.i
end ZeroCoordinateRetractions
section ImageComparisonIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFImPrQInputs (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  X : D
  Y : D
  f : X ⟶ Y
  eq : HasEqualizers D
  src : HasImages D
  strong : StrongEpiCategory C
  tgt : HasImages C
  pb : ∀ {U V W : D} (u : U ⟶ W) (v : V ⟶ W), PreservesLimit (cospan u v) F
  po : ∀ {U V W : D} (u : U ⟶ V) (v : U ⟶ W), PreservesColimit (span u v) F
abbrev JFImPrQDataOf (C : Type) [Leanify.Types.SmallCategory C] := JFImPrQInputs C
open Classical in
noncomputable abbrev JFImPrQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImPrQDataOf C) : (let _ := S.tgt; Limits.image (S.F.map S.f)) ⟶ (let _ := S.src; S.F.obj (Limits.image S.f)) := let _ := S.eq; let _ := S.src; let _ := S.strong; let _ := S.tgt; letI _pb {U V W : S.D} (u : U ⟶ W) (v : V ⟶ W) : PreservesLimit (cospan u v) S.F := S.pb u v; letI _po {U V W : S.D} (u : U ⟶ V) (v : U ⟶ W) : PreservesColimit (span u v) S.F := S.po u v; (PreservesImage.iso S.F S.f).hom
open Classical in
noncomputable abbrev JFImPrQCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImPrQDataOf C) : Prop := let _ := S.src; let _ := S.tgt; factorThruImage (S.F.map S.f) ≫ JFImPrQComparisonOf S = S.F.map (factorThruImage S.f)
end ImageComparisonIsomorphisms
section IdentityComplexComponents
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFIdCxQEvaluationOf (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] := Σ (I : Type) (c : ComplexShape I), HomologicalComplex C c × I
open Classical in
noncomputable abbrev JFIdCxQComponentOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFIdCxQEvaluationOf C) : S.2.2.1.X S.2.2.2 ⟶ S.2.2.1.X S.2.2.2 := ((Functor.mapHomologicalComplexIdIso C S.2.1).hom.app S.2.2.1).f S.2.2.2
open Classical in
noncomputable abbrev JFIdCxQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFIdCxQEvaluationOf C) : S.2.2.1.X S.2.2.2 ⟶ S.2.2.1.X S.2.2.2 := 𝟙 (S.2.2.1.X S.2.2.2)
end IdentityComplexComponents
section CochainBifunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChBVQInputs (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  D : JFCatSmallOf
  E : JFCatSmallOf
  [d : HasZeroMorphisms D]
  [e : HasZeroMorphisms E]
  F : D ⥤ E ⥤ C
  [p : F.PreservesZeroMorphisms]
  [q : ∀ X, (F.obj X).PreservesZeroMorphisms]
  [t : ∀ (K : CochainComplex D ℤ) (L : CochainComplex E ℤ), HomologicalComplex.HasMapBifunctor K L F (.up ℤ)]
  X : CochainComplex D ℤ
  Y : CochainComplex E ℤ
abbrev JFChBVQEvaluationOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFChBVQInputs C
open Classical in
noncomputable abbrev JFChBVQApplyOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFChBVQEvaluationOf C) : UCochainComplexOf C := let _ := S.d; let _ := S.e; let _ := S.p; let _ := S.q; let _ := S.t; (S.F.map₂CochainComplex.obj S.X).obj S.Y
open Classical in
noncomputable abbrev JFChBVQTotalOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFChBVQEvaluationOf C) : UCochainComplexOf C := let _ := S.d; let _ := S.e; let _ := S.p; let _ := S.q; let _ := S.t; HomologicalComplex.mapBifunctor S.X S.Y S.F (.up ℤ)
end CochainBifunctorValues
section TriangulatedAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrAdQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  D : Type
  [cat : Leanify.Types.SmallCategory D]
  [a : Preadditive D]
  [z : HasZeroObject D]
  [t : Leanify.Types.PretriangulatedCat D]
  F : C ⥤ D
  G : D ⥤ C
  adj : F ⊣ G
  [f : F.CommShift ℤ]
  [g : G.CommShift ℤ]
abbrev JFTrAdQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFTrAdQData C
open Classical in
noncomputable abbrev JFTrAdQTriangulatedOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTrAdQDiagramOf C) : Prop := let _ := S.cat; let _ := S.a; let _ := S.z; let _ := S.t; let _ := S.f; let _ := S.g; S.adj.IsTriangulated
open Classical in
noncomputable abbrev JFTrAdQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTrAdQDiagramOf C) : Prop := let _ := S.cat; let _ := S.a; let _ := S.z; let _ := S.t; let _ := S.f; let _ := S.g; S.F.IsTriangulated
open Classical in
noncomputable abbrev JFTrAdQRightOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTrAdQDiagramOf C) : Prop := let _ := S.cat; let _ := S.a; let _ := S.z; let _ := S.t; let _ := S.f; let _ := S.g; S.G.IsTriangulated
end TriangulatedAdjunctions
section PartialLiftRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaLRQInputs (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [lin : LinearOrder I]
  [bot : OrderBot I]
  F : I ⥤ C
  T : Cocone F
  X : C
  Y : C
  p : X ⟶ Y
  f : F.obj ⊥ ⟶ X
  g : T.pt ⟶ Y
  i : I
  j : I
  r : i ≤ j
  s : HasLiftingProperty.transfiniteComposition.SqStruct T p f g j
abbrev JFPaLRQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaLRQInputs C
open Classical in
noncomputable abbrev JFPaLRQRestrictOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaLRQDiagramOf C) : (let _ := S.lin; S.F.obj S.i) ⟶ S.X := let _ := S.lin; let _ := S.bot; ((HasLiftingProperty.transfiniteComposition.sqFunctor S.T S.p S.f S.g).map (homOfLE S.r).op S.s).f'
open Classical in
noncomputable abbrev JFPaLRQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaLRQDiagramOf C) : (let _ := S.lin; S.F.obj S.i) ⟶ S.X := let _ := S.lin; let _ := S.bot; S.F.map (homOfLE S.r) ≫ S.s.f'
end PartialLiftRestrictions
section PointwiseInternalHoms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtIHQData where
  I : Type
  D : I → Type
  [cat : ∀ i, Leanify.Types.SmallCategory (D i)]
  [mon : ∀ i, MonoidalCategory (D i)]
  [clo : ∀ i, MonoidalClosed (D i)]
  X : ∀ i, D i
abbrev JFPtIHQFamilyOf := JFPtIHQData
open Classical in
noncomputable abbrev JFPtIHQObjectsOf (S : JFPtIHQFamilyOf) : Prop := let _ := S.cat; let _ := S.mon; let _ := S.clo; ∀ (Y : ∀ i, S.D i) (i : S.I), (CategoryTheory.Pi.ihom S.X).obj Y i = (CategoryTheory.ihom (S.X i)).obj (Y i)
open Classical in
noncomputable abbrev JFPtIHQMorphismsOf (S : JFPtIHQFamilyOf) : Prop := let _ := S.cat; let _ := S.mon; let _ := S.clo; ∀ (Y Z : ∀ i, S.D i) (f : Y ⟶ Z) (i : S.I), (CategoryTheory.Pi.ihom S.X).map f i = (CategoryTheory.ihom (S.X i)).map (f i)
end PointwiseInternalHoms
section TriangulatedEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrEqQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  D : Type
  [cat : Leanify.Types.SmallCategory D]
  [a : Preadditive D]
  [z : HasZeroObject D]
  [t : Leanify.Types.PretriangulatedCat D]
  E : C ≌ D
  [f : E.functor.CommShift ℤ]
  [g : E.inverse.CommShift ℤ]
  [e : E.CommShift ℤ]
abbrev JFTrEqQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFTrEqQData C
open Classical in
noncomputable abbrev JFTrEqQTriangulatedOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTrEqQDiagramOf C) : Prop := let _ := S.cat; let _ := S.a; let _ := S.z; let _ := S.t; let _ := S.f; let _ := S.g; let _ := S.e; S.E.IsTriangulated
open Classical in
noncomputable abbrev JFTrEqQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTrEqQDiagramOf C) : Prop := let _ := S.cat; let _ := S.a; let _ := S.z; let _ := S.t; let _ := S.f; let _ := S.g; S.E.functor.IsTriangulated
open Classical in
noncomputable abbrev JFTrEqQInverseOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFTrEqQDiagramOf C) : Prop := let _ := S.cat; let _ := S.a; let _ := S.z; let _ := S.t; let _ := S.f; let _ := S.g; S.E.inverse.IsTriangulated
end TriangulatedEquivalences
section DiscreteSumEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFDiSEqQSumOf := Σ J K : Type, Discrete (J ⊕ K)
abbrev JFDiSEqQSeparatedOf := Σ J K : Type, Discrete J ⊕ Discrete K
open Classical in
noncomputable abbrev JFDiSEqQSeparateOf (S : JFDiSEqQSumOf) : JFDiSEqQSeparatedOf := ⟨_,_,Discrete.sumEquiv.functor.obj S.2.2⟩
open Classical in
noncomputable abbrev JFDiSEqQCombineOf (S : JFDiSEqQSeparatedOf) : JFDiSEqQSumOf := ⟨_,_,Discrete.sumEquiv.inverse.obj S.2.2⟩
end DiscreteSumEquivalences
section SuccessiveAdjoints
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSucAdQInOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : JFCatSmallOf, { F : D ⥤ C // F.IsRightAdjoint }
abbrev JFSucAdQOutOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : JFCatSmallOf, { F : C ⥤ D // F.IsLeftAdjoint }
open Classical in
noncomputable abbrev JFSucAdQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSucAdQInOf C) : JFSucAdQOutOf C := let _ := S.2.property; ⟨S.1, S.2.val.leftAdjoint, inferInstance⟩
open Classical in
noncomputable abbrev JFSucAdQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSucAdQOutOf C) : JFSucAdQInOf C := let _ := S.2.property; ⟨S.1, S.2.val.rightAdjoint, inferInstance⟩
open Classical in
noncomputable abbrev JFSucAdQRecoverRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSucAdQInOf C) : Prop := let _ := S.2.property; Nonempty (S.2.val ≅ S.2.val.leftAdjoint.rightAdjoint)
open Classical in
noncomputable abbrev JFSucAdQRecoverLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSucAdQOutOf C) : Prop := let _ := S.2.property; Nonempty (S.2.val ≅ S.2.val.rightAdjoint.leftAdjoint)
end SuccessiveAdjoints
section EvaluatedPullbacks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPBEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : D ⥤ C
  H : D ⥤ C
  f : F ⟶ H
  g : G ⟶ H
  d : D
abbrev JFPBEvQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [HasPullbacks C] := JFPBEvQData C
open Classical in
noncomputable abbrev JFPBEvQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [HasPullbacks C] (S : JFPBEvQDiagramOf C) : (pullback S.f S.g).obj S.d ⟶ S.F.obj S.d := (pullbackObjIso S.f S.g S.d).hom ≫ pullback.fst (S.f.app S.d) (S.g.app S.d)
open Classical in
noncomputable abbrev JFPBEvQEvaluatedFirstOf {C : Type} [Leanify.Types.SmallCategory C] [HasPullbacks C] (S : JFPBEvQDiagramOf C) : (pullback S.f S.g).obj S.d ⟶ S.F.obj S.d := (pullback.fst S.f S.g).app S.d
open Classical in
noncomputable abbrev JFPBEvQSecondOf {C : Type} [Leanify.Types.SmallCategory C] [HasPullbacks C] (S : JFPBEvQDiagramOf C) : (pullback S.f S.g).obj S.d ⟶ S.G.obj S.d := (pullbackObjIso S.f S.g S.d).hom ≫ pullback.snd (S.f.app S.d) (S.g.app S.d)
open Classical in
noncomputable abbrev JFPBEvQEvaluatedSecondOf {C : Type} [Leanify.Types.SmallCategory C] [HasPullbacks C] (S : JFPBEvQDiagramOf C) : (pullback S.f S.g).obj S.d ⟶ S.G.obj S.d := (pullback.snd S.f S.g).app S.d
end EvaluatedPullbacks
section EvaluatedPushouts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPOEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  F : D ⥤ C
  G : D ⥤ C
  H : D ⥤ C
  f : F ⟶ G
  g : F ⟶ H
  d : D
abbrev JFPOEvQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [HasPushouts C] := JFPOEvQData C
open Classical in
noncomputable abbrev JFPOEvQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [HasPushouts C] (S : JFPOEvQDiagramOf C) : S.G.obj S.d ⟶ (pushout S.f S.g).obj S.d := pushout.inl (S.f.app S.d) (S.g.app S.d) ≫ (pushoutObjIso S.f S.g S.d).inv
open Classical in
noncomputable abbrev JFPOEvQEvaluatedFirstOf {C : Type} [Leanify.Types.SmallCategory C] [HasPushouts C] (S : JFPOEvQDiagramOf C) : S.G.obj S.d ⟶ (pushout S.f S.g).obj S.d := (pushout.inl S.f S.g).app S.d
open Classical in
noncomputable abbrev JFPOEvQSecondOf {C : Type} [Leanify.Types.SmallCategory C] [HasPushouts C] (S : JFPOEvQDiagramOf C) : S.H.obj S.d ⟶ (pushout S.f S.g).obj S.d := pushout.inr (S.f.app S.d) (S.g.app S.d) ≫ (pushoutObjIso S.f S.g S.d).inv
open Classical in
noncomputable abbrev JFPOEvQEvaluatedSecondOf {C : Type} [Leanify.Types.SmallCategory C] [HasPushouts C] (S : JFPOEvQDiagramOf C) : S.H.obj S.d ⟶ (pushout S.f S.g).obj S.d := (pushout.inr S.f S.g).app S.d
end EvaluatedPushouts
section StrongCocartesianFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSCFacQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : JFCatSmallOf
  p : C ⥤ D
  R : D
  T : D
  U : D
  f : R ⟶ T
  g : T ⟶ U
  k : R ⟶ U
  h : k = f ≫ g
  X : C
  Y : C
  Z : C
  u : X ⟶ Y
  v : X ⟶ Z
  [strong : p.IsStronglyCocartesian f u]
  [lift : p.IsHomLift k v]
abbrev JFSCFacQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFSCFacQData C
open Classical in
noncomputable abbrev JFSCFacQFactorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSCFacQDiagramOf C) : S.Y ⟶ S.Z := let _ := S.strong; let _ := S.lift; Functor.IsStronglyCocartesian.map S.p S.f S.u S.h S.v
open Classical in
noncomputable abbrev JFSCFacQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSCFacQDiagramOf C) : S.X ⟶ S.Z := let _ := S.strong; let _ := S.lift; S.u ≫ Functor.IsStronglyCocartesian.map S.p S.f S.u S.h S.v
open Classical in
noncomputable abbrev JFSCFacQLiftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSCFacQDiagramOf C) : S.X ⟶ S.Z := S.v
end StrongCocartesianFactorizations
section DenseRestrictionExtension
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDRxQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : JFCatSmallOf
  D : JFCatSmallOf
  K : GrothendieckTopology D
  G : B ⥤ D
  [dense : G.IsCoverDense K]
  [full : G.IsLocallyFull K]
  F : Dᵒᵖ ⥤ C
  H : Sheaf K C
  a : F ⟶ H.obj
  X : D
abbrev JFDRxQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFDRxQData C
open Classical in
noncomputable abbrev JFDRxQExtendOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDRxQDiagramOf C) : S.F.obj (op S.X) ⟶ S.H.obj.obj (op S.X) := let _ := S.dense; let _ := S.full; ((Functor.IsCoverDense.restrictHomEquivHom (G := S.G) (ℱ := S.F) (ℱ' := S.H)) (Functor.whiskerLeft S.G.op S.a)).app (op S.X)
open Classical in
noncomputable abbrev JFDRxQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDRxQDiagramOf C) : S.F.obj (op S.X) ⟶ S.H.obj.obj (op S.X) := S.a.app (op S.X)
end DenseRestrictionExtension
section SkyscraperSectionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkScQData (C : Type) [Leanify.Types.SmallCategory C] where
  [prod : HasProducts.{0} C]
  D : JFCatSmallOf
  K : GrothendieckTopology D
  P : GrothendieckTopology.Point.{0} K
  X : D
  M : C
  u : M ⟶ M
abbrev JFSkScQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkScQData C
open Classical in
noncomputable abbrev JFSkScQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkScQDiagramOf C) : (let _ := S.prod; (S.P.skyscraperPresheaf S.M).obj (op S.X)) ⟶ (let _ := S.prod; (S.P.skyscraperPresheaf S.M).obj (op S.X)) := let _ := S.prod; (S.P.skyscraperPresheafFunctor.map S.u).app (op S.X)
open Classical in
noncomputable abbrev JFSkScQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkScQDiagramOf C) : (let _ := S.prod; (S.P.skyscraperPresheaf S.M).obj (op S.X)) ⟶ (let _ := S.prod; (S.P.skyscraperPresheaf S.M).obj (op S.X)) := let _ := S.prod; 𝟙 ((S.P.skyscraperPresheaf S.M).obj (op S.X))
open Classical in
noncomputable abbrev JFSkScQTrivialOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkScQDiagramOf C) : Prop := S.u = 𝟙 S.M
end SkyscraperSectionMaps
section SitePointConstructions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiPtQData (C : Type) [Leanify.Types.SmallCategory C] where
  N : JFCatSmallOf
  [co : IsCofiltered N]
  [init : InitiallySmall.{0} N]
  F : N ⥤ C
  J : GrothendieckTopology C
  h : ∀ ⦃X : C⦄ (R : Sieve X) (_ : R ∈ J X) ⦃U : N⦄ (f : F.obj U ⟶ X),
    ∃ (Y : C) (g : Y ⟶ X) (_ : R g) (V : N) (q : V ⟶ U) (a : F.obj V ⟶ Y),
      a ≫ g = F.map q ≫ f
abbrev JFSiPtQLocalOf (C : Type) [Leanify.Types.SmallCategory C] := { J : GrothendieckTopology C // J.IsLocalSite }
abbrev JFSiPtQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiPtQData C
open Classical in
noncomputable abbrev JFSiPtQCanonicalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPtQLocalOf C) : JFSitePointOf C := let _ := S.property; ⟨S.val, GrothendieckTopology.IsLocalSite.point S.val⟩
open Classical in
noncomputable abbrev JFSiPtQCofilteredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPtQDiagramOf C) : JFSitePointOf C := let _ := S.co; let _ := S.init; ⟨S.J, GrothendieckTopology.Point.ofIsCofiltered S.F S.h⟩
open Classical in
noncomputable abbrev JFSiPtQLocalTopologyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPtQLocalOf C) : LZGrothendieckTopologyOf C := S.val
open Classical in
noncomputable abbrev JFSiPtQDiagramTopologyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPtQDiagramOf C) : LZGrothendieckTopologyOf C := S.J
open Classical in
noncomputable abbrev JFSiPtQTopologyOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSitePointOf C) : LZGrothendieckTopologyOf C := S.1
end SitePointConstructions
section GeneralizedMonoidElements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGMEltQData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  M : C
  N : C
  X : C
  [m : MonObj M]
  [n : MonObj N]
  f : M ⟶ N
  [h : IsMonHom f]
  x : X ⟶ M
abbrev JFGMEltQDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFGMEltQData C
open Classical in
noncomputable abbrev JFGMEltQImageOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGMEltQDiagramOf C) : S.X ⟶ S.N := let _ := S.m; let _ := S.n; let _ := S.h; (IsMonHom.monoidHom S.f S.X) S.x
open Classical in
noncomputable abbrev JFGMEltQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGMEltQDiagramOf C) : S.X ⟶ S.N := S.x ≫ S.f
structure JFGMEltQAddData (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] where
  M : C
  N : C
  X : C
  [m : AddMonObj M]
  [n : AddMonObj N]
  f : M ⟶ N
  [h : IsAddMonHom f]
  x : X ⟶ M
abbrev JFGMEltQAddDiagramOf (C : Type) [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] := JFGMEltQAddData C
open Classical in
noncomputable abbrev JFGMEltQAddImageOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGMEltQAddDiagramOf C) : S.X ⟶ S.N := let _ := S.m; let _ := S.n; let _ := S.h; (IsAddMonHom.addMonoidHom S.f S.X) S.x
open Classical in
noncomputable abbrev JFGMEltQAddCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [CartesianMonoidalCategory C] (S : JFGMEltQAddDiagramOf C) : S.X ⟶ S.N := S.x ≫ S.f
end GeneralizedMonoidElements

section
open scoped TensorProduct
structure JBFiniteONBOf where
  E : Type
  I : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  [size : Fintype I]
  b : OrthonormalBasis I ℝ E
attribute [local instance] JBFiniteONBOf.norm JBFiniteONBOf.inner JBFiniteONBOf.dim JBFiniteONBOf.size
abbrev JBFiniteONBPairOf := JBFiniteONBOf × JBFiniteONBOf
abbrev JBFiniteONBExteriorOf := Σ p : JBFiniteONBOf, LinearOrder p.I × ℕ
noncomputable abbrev JBPackONB {E I : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype I]
    (b : OrthonormalBasis I ℝ E) : JBFiniteONBOf :=
  let := Module.Finite.of_basis b.toBasis
  ⟨E,I,b⟩
noncomputable abbrev JBONBProductOf (p : JBFiniteONBPairOf) : JBFiniteONBOf :=
  JBPackONB (p.1.b.prod p.2.b)
noncomputable abbrev JBONBTensorOf (p : JBFiniteONBPairOf) : JBFiniteONBOf :=
  JBPackONB (p.1.b.tensorProduct p.2.b)
noncomputable abbrev JBONBExteriorOf (p : JBFiniteONBExteriorOf) : JBFiniteONBOf :=
  let := p.2.1
  JBPackONB (p.1.b.exteriorPower p.2.2)
noncomputable abbrev JBONBCoordinatesOf (p : JBFiniteONBOf) : JBFiniteONBOf :=
  JBPackONB (EuclideanSpace.basisFun p.I ℝ)
abbrev JBONBIndependentOf (p : JBFiniteONBOf) : Prop := LinearIndependent ℝ p.b
abbrev JBONBSpanningOf (p : JBFiniteONBOf) : Prop := Submodule.span ℝ (Set.range p.b) = ⊤
structure JBGSInputOf where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  [dim : FiniteDimensional ℝ E]
  n : ℕ
  b : Module.Basis (Fin n) ℝ E
attribute [local instance] JBGSInputOf.norm JBGSInputOf.inner JBGSInputOf.dim
noncomputable abbrev JBGSchmidtOrthoOf (p : JBGSInputOf) : JBGSInputOf :=
  {p with b := InnerProductSpace.gramSchmidtBasis p.b}
noncomputable abbrev JBGSchmidtONBOf (p : JBGSInputOf) : JBFiniteONBOf :=
  JBPackONB (InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis p.b) p.b)
abbrev JBGSIndependentOf (p : JBGSInputOf) : Prop := LinearIndependent ℝ p.b
structure JBUnitLineOf where
  E : Type
  [norm : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
  dim : Module.finrank ℝ E = 1
  v : E
  unit : ‖v‖ = 1
attribute [local instance] JBUnitLineOf.norm JBUnitLineOf.inner
noncomputable abbrev JBUnitLineONBOf (p : JBUnitLineOf) : JBFiniteONBOf :=
  JBPackONB (FiniteDimensional.orthonormalBasisSingleton Unit ℝ p.dim p.v p.unit)
noncomputable abbrev JBUnitLineBasisOf (p : JBUnitLineOf) : JBGSInputOf :=
  let := FiniteDimensional.of_finrank_eq_succ p.dim
  ⟨p.E,1,FiniteDimensional.basisSingleton (Fin 1) p.dim p.v (norm_pos_iff.mp (by rw [p.unit]; exact zero_lt_one))⟩
end
section
abbrev JBChosenSubspaceOf (K : Type) [Field K] := Σ V : ModuleCat.{0} K, Submodule K V
abbrev JBChosenDualSpaceOf (K : Type) [Field K] :=
  Σ V : ModuleCat.{0} K, Submodule K (Module.Dual K V)
abbrev JBLinearEquivalenceOf (K : Type) [Field K] :=
  Σ X Y : ModuleCat.{0} K, X ≃ₗ[K] Y
abbrev JBReflexiveSpaceOf (K : Type) [Field K] :=
  {V : ModuleCat.{0} K // Module.IsReflexive K V}
variable {K : Type} [Field K]
noncomputable abbrev JBPackageLinear {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (f : X →ₗ[K] Y) : ModulePairMap K :=
  ⟨ModuleCat.of K X,ModuleCat.of K Y,f⟩
noncomputable abbrev JBPackageLinearIso {X Y : Type} [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (f : X ≃ₗ[K] Y) : JBLinearEquivalenceOf K :=
  ⟨ModuleCat.of K X,ModuleCat.of K Y,f⟩
noncomputable abbrev JBAnnihilatorOf (p : JBChosenSubspaceOf K) : JBChosenDualSpaceOf K :=
  ⟨p.1,p.2.dualAnnihilator⟩
noncomputable abbrev JBCoannihilatorOf (p : JBChosenDualSpaceOf K) : JBChosenSubspaceOf K :=
  ⟨p.1,p.2.dualCoannihilator⟩
noncomputable abbrev JBDualRestrictionOf (p : JBChosenSubspaceOf K) : ModulePairMap K :=
  JBPackageLinear p.2.dualRestrict
noncomputable abbrev JBDualExtensionOf (p : JBChosenSubspaceOf K) : ModulePairMap K :=
  JBPackageLinear (Subspace.dualLift p.2)
noncomputable abbrev JBDualTransposeOf (p : ModulePairMap K) : ModulePairMap K :=
  JBPackageLinear (Module.Dual.transpose p.2.2)
noncomputable abbrev JBAlgebraicDualMapOf (p : ModulePairMap K) : ModulePairMap K :=
  JBPackageLinear p.2.2.dualMap
noncomputable abbrev JBBidualEquivalenceOf (p : JBReflexiveSpaceOf K) : JBLinearEquivalenceOf K :=
  let := p.2
  JBPackageLinearIso (Module.evalEquiv K p.1)
noncomputable abbrev JBDualQuotientEquivalenceOf (p : JBChosenSubspaceOf K) : JBLinearEquivalenceOf K :=
  JBPackageLinearIso (X := Module.Dual K (p.1 ⧸ p.2)) (Y := ↥p.2.dualAnnihilator) p.2.dualQuotEquivDualAnnihilator
noncomputable abbrev JBDualEquivalenceOf (p : JBLinearEquivalenceOf K) : JBLinearEquivalenceOf K :=
  JBPackageLinearIso p.2.2.dualMap
abbrev JBEquivalenceMapOf (p : JBLinearEquivalenceOf K) : ModulePairMap K :=
  ⟨p.1,p.2.1,p.2.2.toLinearMap⟩
abbrev JBDualPairingPerfectOf (p : JBChosenSubspaceOf K) : Prop := p.2.dualPairing.Nondegenerate
abbrev JBDualCopairingPerfectOf (p : JBChosenSubspaceOf K) : Prop := p.2.dualCopairing.Nondegenerate
abbrev JBModuleMapOntoOf (p : ModulePairMap K) : Prop := Function.Surjective p.2.2
abbrev JBModuleMapInjectiveOf (p : ModulePairMap K) : Prop := Function.Injective p.2.2
end
section
abbrev JBFiniteSubspaceDatumOf (K : Type) [Field K] :=
  {p : JBChosenSubspaceOf K // FiniteDimensional K p.1}
abbrev JBFiniteCodimensionOf (K : Type) [Field K] :=
  {p : JBChosenSubspaceOf K // FiniteDimensional K (p.1 ⧸ p.2)}
variable {K : Type} [Field K]
noncomputable abbrev JBDualRangeIsoOf (p : JBChosenSubspaceOf K) : JBLinearEquivalenceOf K :=
  JBPackageLinearIso (X := Module.Dual K p.2) (Y := ↥(Subspace.dualLift p.2).range)
    (Subspace.dualEquivDual p.2)
noncomputable abbrev JBRestrictionIsoOf (p : JBChosenSubspaceOf K) : JBLinearEquivalenceOf K :=
  JBPackageLinearIso (X := Module.Dual K p.1 ⧸ p.2.dualAnnihilator) (Y := Module.Dual K p.2)
    (Subspace.quotAnnihilatorEquiv p.2)
noncomputable abbrev JBQuotientAnnihilatorOf (p : JBFiniteSubspaceDatumOf K) : JBLinearEquivalenceOf K :=
  let := p.2
  JBPackageLinearIso (X := p.1.1 ⧸ p.1.2) (Y := ↥p.1.2.dualAnnihilator)
    (Subspace.quotEquivAnnihilator p.1.2)
noncomputable abbrev JBExtensionQuotientIsoOf (p : JBFiniteSubspaceDatumOf K) : JBLinearEquivalenceOf K :=
  let := p.2
  JBPackageLinearIso (X := Module.Dual K p.1.1 ⧸ (Subspace.dualLift p.1.2).range)
    (Y := ↥p.1.2.dualAnnihilator) (Subspace.quotDualEquivAnnihilator p.1.2)
noncomputable abbrev JBDualQuotientDistribOf (p : JBFiniteSubspaceDatumOf K) : JBLinearEquivalenceOf K :=
  let := p.2
  JBPackageLinearIso (X := Module.Dual K (p.1.1 ⧸ p.1.2))
    (Y := Module.Dual K p.1.1 ⧸ (Subspace.dualLift p.1.2).range)
    (Subspace.dualQuotDistrib p.1.2)
abbrev JBUnderlyingFiniteSubspaceOf (p : JBFiniteSubspaceDatumOf K) : JBChosenSubspaceOf K := p.1
abbrev JBUnderlyingCofiniteSubspaceOf (p : JBFiniteCodimensionOf K) : JBChosenSubspaceOf K := p.1
noncomputable abbrev JBFiniteAnnihilatorOf (p : JBFiniteSubspaceDatumOf K) : JBChosenDualSpaceOf K :=
  let := p.2
  ⟨p.1.1,OrderDual.ofDual (Subspace.orderIsoFiniteDimensional (K := K) (V := p.1.1) p.1.2)⟩
noncomputable abbrev JBCofiniteAnnihilatorOf (p : JBFiniteCodimensionOf K) : JBChosenDualSpaceOf K :=
  ⟨p.1.1,(OrderDual.ofDual (Subspace.orderIsoFiniteCodimDim (K := K) (V := p.1.1) ⟨p.1.2,p.2⟩)).1⟩
abbrev JBPassedDoubleDualOf (p : JBFiniteSubspaceDatumOf K) : Prop :=
  let := p.2
  p.1.2.dualAnnihilator.dualAnnihilator = Module.mapEvalEquiv K p.1.1 p.1.2
abbrev JBAnnihilatorSeparatesOf (p : JBChosenSubspaceOf K) : Prop :=
  ∀ W : Subspace K p.1, W.dualAnnihilator = p.2.dualAnnihilator → W = p.2
end
section
open scoped TensorProduct
abbrev JBTensorSpacesOf (K : Type) [Field K] := ModuleCat.{0} K × ModuleCat.{0} K
abbrev JBFiniteTensorSpacesOf (K : Type) [Field K] :=
  {p : JBTensorSpacesOf K // FiniteDimensional K p.1 ∧ FiniteDimensional K p.2}
abbrev JBHomTensorSpacesOf (K : Type) [Field K] := JBFiniteTensorSpacesOf K × JBTensorSpacesOf K
variable {K : Type} [Field K]
abbrev JBTensorForgetOf (p : JBFiniteTensorSpacesOf K) : JBTensorSpacesOf K := p.1
noncomputable abbrev JBTensorDualMapOf (p : JBTensorSpacesOf K) : ModulePairMap K :=
  JBPackageLinear (X := Module.Dual K p.1 ⊗[K] Module.Dual K p.2) (Y := Module.Dual K (p.1 ⊗[K] p.2))
    (TensorProduct.dualDistrib K p.1 p.2)
noncomputable abbrev JBTensorHomMapOf (p : JBTensorSpacesOf K) : ModulePairMap K :=
  JBPackageLinear (X := Module.Dual K p.1 ⊗[K] p.2) (Y := p.1 →ₗ[K] p.2)
    (dualTensorHom K p.1 p.2)
noncomputable abbrev JBTensorProductDualIsoOf (p : JBTensorSpacesOf K) : JBLinearEquivalenceOf K :=
  JBPackageLinearIso (Module.dualProdDualEquivDual K p.1 p.2)
noncomputable abbrev JBTensorDualIsoOf (p : JBFiniteTensorSpacesOf K) : JBLinearEquivalenceOf K :=
  let := p.2.1
  let := p.2.2
  JBPackageLinearIso (X := Module.Dual K p.1.1 ⊗[K] Module.Dual K p.1.2) (Y := Module.Dual K (p.1.1 ⊗[K] p.1.2))
    (TensorProduct.dualDistribEquiv K p.1.1 p.1.2)
noncomputable abbrev JBTensorHomIsoOf (p : JBFiniteTensorSpacesOf K) : JBLinearEquivalenceOf K :=
  let := p.2.1
  JBPackageLinearIso (X := Module.Dual K p.1.1 ⊗[K] p.1.2) (Y := p.1.1 →ₗ[K] p.1.2) (dualTensorHomEquiv K p.1.1 p.1.2)
noncomputable abbrev JBTensorHomBasisIsoOf (p : JBFiniteTensorSpacesOf K) : JBLinearEquivalenceOf K := by
  classical
  let := p.2.1
  exact JBPackageLinearIso (X := Module.Dual K p.1.1 ⊗[K] p.1.2) (Y := p.1.1 →ₗ[K] p.1.2) (dualTensorHomEquivOfBasis (N := p.1.2) (Module.finBasis K p.1.1))
noncomputable abbrev JBTensorTwoHomOf (p : JBHomTensorSpacesOf K) : JBLinearEquivalenceOf K :=
  let := p.1.2.1
  let := p.1.2.2
  JBPackageLinearIso (homTensorHomEquiv K p.1.1.1 p.1.1.2 p.2.1 p.2.2)
noncomputable abbrev JBTensorLeftHomOf (p : JBHomTensorSpacesOf K) : JBLinearEquivalenceOf K :=
  let := p.1.2.2
  JBPackageLinearIso (lTensorHomEquivHomLTensor K p.1.1.2 p.2.1 p.2.2)
noncomputable abbrev JBTensorRightHomOf (p : JBHomTensorSpacesOf K) : JBLinearEquivalenceOf K :=
  let := p.1.2.1
  JBPackageLinearIso (rTensorHomEquivHomRTensor K p.1.1.1 p.2.1 p.2.2)
abbrev JBTensorDualBijectiveOf (p : JBTensorSpacesOf K) : Prop :=
  Function.Bijective (TensorProduct.dualDistrib K p.1 p.2)
end
section
open scoped TensorProduct
abbrev JBPointedDualOf (K : Type) [Field K] := Σ V : ModuleCat.{0} K, Module.Dual K V × V
structure JBDualFamiliesOf (K : Type) [Field K] where
  V : ModuleCat.{0} K
  I : Type
  e : I → V
  f : I → Module.Dual K V
  dual : Module.DualBases e f
abbrev JBDualVectorOf (K : Type) [Field K] := Σ p : JBDualFamiliesOf K, p.V
abbrev JBDualCoordinatesOf (K : Type) [Field K] := Σ p : JBDualFamiliesOf K, p.I →₀ K
variable {K : Type} [Field K]
noncomputable abbrev JBContractLeftOf (p : JBPointedDualOf K) : K :=
  contractLeft K p.1 (p.2.1 ⊗ₜ[K] p.2.2)
noncomputable abbrev JBContractRightOf (p : JBPointedDualOf K) : K :=
  contractRight K p.1 (p.2.2 ⊗ₜ[K] p.2.1)
abbrev JBDualProdQuadraticOf (p : JBPointedDualOf K) : K :=
  QuadraticForm.dualProd K p.1 p.2
abbrev JBDualProdDiagonalOf (p : JBPointedDualOf K) : K :=
  LinearMap.dualProd K p.1 p.2 p.2
abbrev JBDualProdPolarOf (p : JBPointedDualOf K) : K :=
  QuadraticForm.dualProd K p.1 (p.2 + p.2) - QuadraticForm.dualProd K p.1 p.2 - QuadraticForm.dualProd K p.1 p.2
abbrev JBDualProdSymmetricOf (p : JBPointedDualOf K) : Prop :=
  LinearMap.IsSymm (LinearMap.dualProd K p.1)
noncomputable abbrev JBDualBasisAnalysisOf (p : JBDualVectorOf K) : JBDualCoordinatesOf K :=
  ⟨p.1,p.1.dual.coeffs p.2⟩
noncomputable abbrev JBDualBasisSynthesisOf (p : JBDualCoordinatesOf K) : JBDualVectorOf K :=
  ⟨p.1,Module.DualBases.lc p.1.e p.2⟩
abbrev JBDualBasisIndependenceOf (p : JBDualFamiliesOf K) : Prop := LinearIndependent K p.e
end
section
open scoped TensorProduct
structure JBInnerFactorOf where
  E : Type
  [normed : NormedAddCommGroup E]
  [inner : InnerProductSpace ℝ E]
attribute [local instance] JBInnerFactorOf.normed JBInnerFactorOf.inner
abbrev JBInnerPairOf := JBInnerFactorOf × JBInnerFactorOf
abbrev JBInnerTripleOf := JBInnerPairOf × JBInnerFactorOf
abbrev JBInnerEquivOf := Σ X Y : JBInnerFactorOf, X.E ≃ₗᵢ[ℝ] Y.E
abbrev JBInnerEmbeddingOf := Σ X Y : JBInnerFactorOf, X.E →ₗᵢ[ℝ] Y.E
abbrev JBInnerSubspacesOf := Σ p : JBInnerPairOf, Submodule ℝ p.1.E × Submodule ℝ p.2.E
abbrev JBInnerEquivPairOf := JBInnerEquivOf × JBInnerEquivOf
abbrev JBInnerEmbeddingPairOf := JBInnerEmbeddingOf × JBInnerEmbeddingOf
abbrev JBInnerEquivFactorOf := JBInnerEquivOf × JBInnerFactorOf
abbrev JBInnerEmbeddingFactorOf := JBInnerEmbeddingOf × JBInnerFactorOf
noncomputable abbrev JBWrapInnerEquiv {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E ≃ₗᵢ[ℝ] F) : JBInnerEquivOf :=
  ⟨{ E := E },{ E := F },e⟩
noncomputable abbrev JBWrapInnerEmbedding {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E →ₗᵢ[ℝ] F) : JBInnerEmbeddingOf :=
  ⟨{ E := E },{ E := F },e⟩
noncomputable abbrev JBInnerCommOf (p : JBInnerPairOf) : JBInnerEquivOf :=
  JBWrapInnerEquiv (TensorProduct.commIsometry ℝ p.1.E p.2.E)
noncomputable abbrev JBInnerAssocOf (p : JBInnerTripleOf) : JBInnerEquivOf :=
  JBWrapInnerEquiv (TensorProduct.assocIsometry ℝ p.1.1.E p.1.2.E p.2.E)
noncomputable abbrev JBInnerLidOf (p : JBInnerFactorOf) : JBInnerEquivOf :=
  JBWrapInnerEquiv (TensorProduct.lidIsometry ℝ p.E)
noncomputable abbrev JBInnerRidOf (p : JBInnerFactorOf) : JBInnerEquivOf :=
  JBWrapInnerEquiv (TensorProduct.ridIsometry ℝ p.E)
noncomputable abbrev JBInnerCongrOf (p : JBInnerEquivPairOf) : JBInnerEquivOf :=
  JBWrapInnerEquiv (TensorProduct.congrIsometry p.1.2.2 p.2.2.2)
noncomputable abbrev JBInnerLeftEquivOf (p : JBInnerEquivFactorOf) : JBInnerEquivOf :=
  JBWrapInnerEquiv (p.1.2.2.lTensor p.2.E)
noncomputable abbrev JBInnerRightEquivOf (p : JBInnerEquivFactorOf) : JBInnerEquivOf :=
  JBWrapInnerEquiv (p.1.2.2.rTensor p.2.E)
noncomputable abbrev JBInnerMapOf (p : JBInnerEmbeddingPairOf) : JBInnerEmbeddingOf :=
  JBWrapInnerEmbedding (TensorProduct.mapIsometry p.1.2.2 p.2.2.2)
noncomputable abbrev JBInnerLeftEmbeddingOf (p : JBInnerEmbeddingFactorOf) : JBInnerEmbeddingOf :=
  JBWrapInnerEmbedding (p.1.2.2.lTensor p.2.E)
noncomputable abbrev JBInnerRightEmbeddingOf (p : JBInnerEmbeddingFactorOf) : JBInnerEmbeddingOf :=
  JBWrapInnerEmbedding (p.1.2.2.rTensor p.2.E)
noncomputable abbrev JBInnerInclusionOf (p : JBInnerSubspacesOf) : JBInnerEmbeddingOf :=
  JBWrapInnerEmbedding (E := ↥p.2.1 ⊗[ℝ] ↥p.2.2) (F := p.1.1.E ⊗[ℝ] p.1.2.E) (TensorProduct.mapInclIsometry p.2.1 p.2.2)
abbrev JBInnerBijectiveOf (p : JBInnerEquivOf) : Prop := Function.Bijective p.2.2
abbrev JBInnerInjectiveOf (p : JBInnerEmbeddingOf) : Prop := Function.Injective p.2.2
end
section
open scoped TensorProduct
attribute [local instance] JBInnerFactorOf.normed JBInnerFactorOf.inner
abbrev JBInnerOperatorOf := Σ X Y : JBInnerFactorOf, X.E →L[ℝ] Y.E
abbrev JBInnerOperatorPairOf := JBInnerOperatorOf × JBInnerOperatorOf
abbrev JBInnerOperatorFactorOf := JBInnerOperatorOf × JBInnerFactorOf
abbrev JBInnerInvertibleOf := Σ X Y : JBInnerFactorOf, X.E ≃L[ℝ] Y.E
abbrev JBInnerInvertiblePairOf := JBInnerInvertibleOf × JBInnerInvertibleOf
abbrev JBInnerElementsOf := Σ p : JBInnerPairOf, p.1.E × p.2.E
abbrev JBInnerBasisPairOf := Σ p : JBInnerPairOf, Σ n m : ℕ,
  OrthonormalBasis (Fin n) ℝ p.1.E × OrthonormalBasis (Fin m) ℝ p.2.E
noncomputable abbrev JBWrapInnerOperator {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] (e : E →L[ℝ] F) : JBInnerOperatorOf :=
  ⟨{ E := E },{ E := F },e⟩
noncomputable abbrev JBInnerMapLOf (p : JBInnerOperatorPairOf) : JBInnerOperatorOf :=
  JBWrapInnerOperator (TensorProduct.mapL p.1.2.2 p.2.2.2)
noncomputable abbrev JBInnerLeftOpOf (p : JBInnerOperatorFactorOf) : JBInnerOperatorOf :=
  JBWrapInnerOperator (p.1.2.2.lTensor p.2.E)
noncomputable abbrev JBInnerRightOpOf (p : JBInnerOperatorFactorOf) : JBInnerOperatorOf :=
  JBWrapInnerOperator (p.1.2.2.rTensor p.2.E)
noncomputable abbrev JBInnerLeftIdOf (p : JBInnerOperatorFactorOf) : JBInnerOperatorPairOf :=
  (⟨p.2,p.2,ContinuousLinearMap.id ℝ p.2.E⟩,p.1)
noncomputable abbrev JBInnerRightIdOf (p : JBInnerOperatorFactorOf) : JBInnerOperatorPairOf :=
  (p.1,⟨p.2,p.2,ContinuousLinearMap.id ℝ p.2.E⟩)
noncomputable abbrev JBInnerInvertibleTensorOf (p : JBInnerInvertiblePairOf) : JBInnerOperatorOf :=
  JBWrapInnerOperator (TensorProduct.congrL p.1.2.2 p.2.2.2).toContinuousLinearMap
noncomputable abbrev JBInnerTensorNormOf (p : JBInnerElementsOf) : ℝ :=
  ‖TensorProduct.mkL ℝ p.1.1.E p.1.2.E p.2.1 p.2.2‖
noncomputable abbrev JBInnerProductNormOf (p : JBInnerElementsOf) : ℝ := ‖p.2.1‖ * ‖p.2.2‖
abbrev JBInnerOpBijectiveOf (p : JBInnerOperatorOf) : Prop := Function.Bijective p.2.2
abbrev JBInnerNormBoundOf (p : JBInnerOperatorPairOf) : Prop :=
  ‖(JBInnerMapLOf p).2.2‖ ≤ ‖p.1.2.2‖ * ‖p.2.2.2‖
abbrev JBInnerBasisTensorIndependentOf (p : JBInnerBasisPairOf) : Prop :=
  LinearIndependent ℝ (p.2.2.2.1.tensorProduct p.2.2.2.2)
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBPositiveArityOf := Σ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin (n+1) => E) ℝ
abbrev JBCurriedFirstOf := Σ n : ℕ, E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
abbrev JBCurriedLastOf := Σ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) (E →L[ℝ] ℝ)
abbrev JBTwoBlockFormOf := Σ m n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin m ⊕ Fin n => E) ℝ
abbrev JBNestedFormOf := Σ m n : ℕ,
  ContinuousMultilinearMap ℝ (fun _ : Fin m => E) (ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ)
abbrev JBNullaryFormOf := ContinuousMultilinearMap ℝ (fun _ : Fin 0 => E) ℝ
abbrev JBUnaryFormOf := ContinuousMultilinearMap ℝ (fun _ : Fin 1 => E) ℝ
variable {E}
noncomputable abbrev JBCurryFirstOf (p : JBPositiveArityOf E) : JBCurriedFirstOf E :=
  ⟨p.1,p.2.curryLeft⟩
noncomputable abbrev JBCurryLastOf (p : JBPositiveArityOf E) : JBCurriedLastOf E :=
  ⟨p.1,p.2.curryRight⟩
noncomputable abbrev JBUncurryFirstOf (p : JBCurriedFirstOf E) : JBPositiveArityOf E :=
  ⟨p.1, (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (p.1+1) => E) ℝ).symm p.2⟩
noncomputable abbrev JBUncurryLastOf (p : JBCurriedLastOf E) : JBPositiveArityOf E :=
  ⟨p.1, (continuousMultilinearCurryRightEquiv ℝ (fun _ : Fin (p.1+1) => E) ℝ).symm p.2⟩
noncomputable abbrev JBCurryBlocksOf (p : JBTwoBlockFormOf E) : JBNestedFormOf E :=
  ⟨p.1,p.2.1,p.2.2.currySum⟩
noncomputable abbrev JBUncurryBlocksOf (p : JBNestedFormOf E) : JBTwoBlockFormOf E :=
  ⟨p.1,p.2.1,p.2.2.uncurrySum⟩
noncomputable abbrev JBNullaryScalarOf (p : JBNullaryFormOf E) : ℝ := ‖p.curry0‖
noncomputable abbrev JBNullaryRebuildOf (p : JBNullaryFormOf E) : JBNullaryFormOf E :=
  ContinuousMultilinearMap.uncurry0 ℝ E p.curry0
noncomputable abbrev JBNullaryNormOf (p : JBNullaryFormOf E) : ℝ := ‖p‖
noncomputable abbrev JBUnaryNormOf (p : JBUnaryFormOf E) : ℝ := ‖p‖
noncomputable abbrev JBUnaryLinearNormOf (p : JBUnaryFormOf E) : ℝ := ‖continuousMultilinearCurryFin1 ℝ E ℝ p‖
abbrev JBNullaryConstantOf (p : JBNullaryFormOf E) : Prop :=
  ∀ x : Fin 0 → E, p x = continuousMultilinearCurryFin0 ℝ E ℝ p
abbrev JBBlockNormPreservedOf (p : JBTwoBlockFormOf E) : Prop :=
  ‖ContinuousMultilinearMap.currySumEquiv ℝ (Fin p.1) (Fin p.2.1) E ℝ p.2.2‖ = ‖p.2.2‖
end
section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
abbrev JBSelfAlternatingOf := Σ n : ℕ, ContinuousAlternatingMap ℝ E E (Fin n)
abbrev JBSelfMultilinearOf := Σ n : ℕ, ContinuousMultilinearMap ℝ (fun _ : Fin n => E) E
abbrev JBAlgebraicSelfAlternatingOf := Σ n : ℕ, AlternatingMap ℝ E E (Fin n)
abbrev JBAlgebraicSelfMultilinearOf := Σ n : ℕ, MultilinearMap ℝ (fun _ : Fin n => E) E
abbrev JBAlternatingActionOf := JBSelfAlternatingOf E × (E →L[ℝ] E)
abbrev JBAlternatingSlotOf := Σ p : JBSelfAlternatingOf E, (Fin p.1 → E) × Fin p.1
abbrev JBAlternatingSymmetryOf := JBSelfAlternatingOf E × (E ≃L[ℝ] E)
abbrev JBSlotOperatorOf := E →L[ℝ] E
variable {E}
noncomputable abbrev JBSelfUnderlyingOf (p : JBSelfAlternatingOf E) : JBSelfMultilinearOf E :=
  ⟨p.1,p.2.toContinuousMultilinearMap⟩
noncomputable abbrev JBSelfUnderlyingAddOf (p : JBSelfAlternatingOf E) : JBSelfMultilinearOf E :=
  ⟨p.1,ContinuousAlternatingMap.toMultilinearAddHom p.2⟩
noncomputable abbrev JBSelfUnderlyingLinearOf (p : JBSelfAlternatingOf E) : JBSelfMultilinearOf E :=
  ⟨p.1,ContinuousAlternatingMap.toContinuousMultilinearMapLinear (R := ℝ) p.2⟩
noncomputable abbrev JBSelfUnderlyingIsoOf (p : JBSelfAlternatingOf E) : JBSelfMultilinearOf E :=
  ⟨p.1,ContinuousAlternatingMap.toContinuousMultilinearMapLI (𝕜 := ℝ) (E := E) (F := E) (ι := Fin p.1) p.2⟩
abbrev JBSelfAlgebraicOf (p : JBSelfAlternatingOf E) : JBAlgebraicSelfAlternatingOf E :=
  ⟨p.1,p.2.toAlternatingMap⟩
abbrev JBSelfForgetOf (p : JBSelfMultilinearOf E) : JBAlgebraicSelfMultilinearOf E :=
  ⟨p.1,p.2.toMultilinearMap⟩
abbrev JBSelfForgetAltOf (p : JBAlgebraicSelfAlternatingOf E) : JBAlgebraicSelfMultilinearOf E :=
  ⟨p.1,p.2.toMultilinearMap⟩
noncomputable abbrev JBAlternatingPullbackOf (p : JBAlternatingActionOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1,p.1.2.compContinuousLinearMap p.2⟩
noncomputable abbrev JBAlternatingPostOf (p : JBAlternatingActionOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1,p.2.compContinuousAlternatingMap p.1.2⟩
noncomputable abbrev JBMultilinearPullbackOf (p : JBAlternatingActionOf E) : JBSelfMultilinearOf E :=
  ⟨p.1.1,p.1.2.toContinuousMultilinearMap.compContinuousLinearMap (fun _ => p.2)⟩
noncomputable abbrev JBMultilinearPostOf (p : JBAlternatingActionOf E) : JBSelfMultilinearOf E :=
  ⟨p.1.1,p.2.compContinuousMultilinearMap p.1.2.toContinuousMultilinearMap⟩
noncomputable abbrev JBAlternatingSlotMapOf (p : JBAlternatingSlotOf E) : JBSlotOperatorOf E :=
  p.1.2.toContinuousLinearMap p.2.1 p.2.2
noncomputable abbrev JBMultilinearSlotMapOf (p : JBAlternatingSlotOf E) : JBSlotOperatorOf E :=
  p.1.2.toContinuousMultilinearMap.toContinuousLinearMap p.2.1 p.2.2
noncomputable abbrev JBAlternatingConjugateOf (p : JBAlternatingSymmetryOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1,p.2.continuousAlternatingMapCongrEquiv p.2 p.1.2⟩
noncomputable abbrev JBAlternatingTransportOf (p : JBAlternatingSymmetryOf E) : JBSelfAlternatingOf E :=
  ⟨p.1.1,p.2.continuousAlternatingMapCongrRightEquiv
    (p.2.continuousAlternatingMapCongrLeftEquiv p.1.2)⟩
abbrev JBAlternatingNormPreservedOf (p : JBSelfAlternatingOf E) : Prop :=
  ‖p.2.toContinuousMultilinearMap‖ = ‖p.2‖
end
section
variable (K : Type) [Field K]
abbrev JBVAlternatingOf := Σ X Y : ModuleCat.{0} K, Σ I : Type, AlternatingMap K X Y I
abbrev JBVMultilinearOf := Σ X Y : ModuleCat.{0} K, Σ I : Type, MultilinearMap K (fun _ : I => X) Y
abbrev JBVChangeOf := Σ p : JBVAlternatingOf K, (p.1 ≃ₗ[K] p.1) × (p.2.1 ≃ₗ[K] p.2.1)
abbrev JBVPreOf := Σ p : JBVAlternatingOf K, Σ U : ModuleCat.{0} K, U →ₗ[K] p.1
abbrev JBVPostOf := Σ p : JBVAlternatingOf K, Σ U : ModuleCat.{0} K, p.2.1 →ₗ[K] U
abbrev JBVNullaryOf := Σ _X Y : ModuleCat.{0} K, Y
abbrev JBVScaledOf := Σ X Y : ModuleCat.{0} K, Σ I : Type, AlternatingMap K X K I × Y
variable {K}
noncomputable abbrev JBVForgetOf (p : JBVAlternatingOf K) : JBVMultilinearOf K :=
  ⟨p.1,p.2.1,p.2.2.1,AlternatingMap.toMultilinearMapLM (S := K) p.2.2.2⟩
noncomputable abbrev JBVAltPreOf (p : JBVPreOf K) : JBVAlternatingOf K :=
  ⟨p.2.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2.compLinearMap p.2.2⟩
noncomputable abbrev JBVAltPostOf (p : JBVPostOf K) : JBVAlternatingOf K :=
  ⟨p.1.1,p.2.1,p.1.2.2.1,p.2.2.compAlternatingMap p.1.2.2.2⟩
noncomputable abbrev JBVMultPreOf (p : JBVPreOf K) : JBVMultilinearOf K :=
  ⟨p.2.1,p.1.2.1,p.1.2.2.1,p.1.2.2.2.toMultilinearMap.compLinearMap (fun _ => p.2.2)⟩
noncomputable abbrev JBVMultPostOf (p : JBVPostOf K) : JBVMultilinearOf K :=
  ⟨p.1.1,p.2.1,p.1.2.2.1,p.2.2.compMultilinearMap p.1.2.2.2.toMultilinearMap⟩
noncomputable abbrev JBVAltChangeOf (p : JBVChangeOf K) : JBVAlternatingOf K :=
  ⟨p.1.1,p.1.2.1,p.1.2.2.1,p.2.2.alternatingMapCongrRight
    (AlternatingMap.domLCongr K p.1.2.1 p.1.2.2.1 K p.2.1 p.1.2.2.2)⟩
noncomputable abbrev JBVMultChangeOf (p : JBVChangeOf K) : JBVMultilinearOf K :=
  ⟨p.1.1,p.1.2.1,p.1.2.2.1,LinearEquiv.multilinearMapCongrRight K p.2.2
    (LinearEquiv.multilinearMapCongrLeft (fun _ : p.1.2.2.1 => p.2.1.symm) p.1.2.2.2.toMultilinearMap)⟩
noncomputable abbrev JBVAltConstOf (p : JBVNullaryOf K) : JBVAlternatingOf K :=
  ⟨p.1,p.2.1,Empty,AlternatingMap.constOfIsEmpty K p.1 Empty p.2.2⟩
noncomputable abbrev JBVAltConstEquivOf (p : JBVNullaryOf K) : JBVAlternatingOf K :=
  ⟨p.1,p.2.1,Empty,(AlternatingMap.constLinearEquivOfIsEmpty :
    p.2.1 ≃ₗ[K] AlternatingMap K p.1 p.2.1 Empty) p.2.2⟩
noncomputable abbrev JBVMultConstEquivOf (p : JBVNullaryOf K) : JBVMultilinearOf K :=
  ⟨p.1,p.2.1,Empty,(MultilinearMap.constLinearEquivOfIsEmpty K K (fun _ : Empty => p.1) p.2.1 :
    p.2.1 ≃ₗ[K] MultilinearMap K (fun _ : Empty => p.1) p.2.1) p.2.2⟩
noncomputable abbrev JBVAltScaleOf (p : JBVScaledOf K) : JBVAlternatingOf K :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1.smulRight p.2.2.2.2⟩
noncomputable abbrev JBVMultScaleOf (p : JBVScaledOf K) : JBVMultilinearOf K :=
  ⟨p.1,p.2.1,p.2.2.1,p.2.2.2.1.toMultilinearMap.smulRight p.2.2.2.2⟩
abbrev JBVAltLineOf (p : JBVScaledOf K) : Prop :=
  ∀ x : p.2.2.1 → p.1, (JBVAltScaleOf p).2.2.2 x ∈ Submodule.span K ({p.2.2.2.2} : Set p.2.1)
end
section
open scoped unitInterval
variable (X : Type) [TopologicalSpace X]
abbrev JBCubicalLoopOf := Σ x : X, Σ n : ℕ, ↥(GenLoop (Fin n) X x)
abbrev JBCubicalCoordinateOf := Σ p : JBCubicalLoopOf X, Fin p.2.1
abbrev JBCubicalPairOf := Σ p : JBCubicalCoordinateOf X, ↥(GenLoop (Fin p.1.2.1) X p.1.1)
abbrev JBCubicalBlocksOf := Σ x : X, Σ m n : ℕ, ↥(GenLoop (Fin m ⊕ Fin n) X x)
abbrev JBCubicalNestedOf := Σ x : X, Σ m n : ℕ,
  ↥(GenLoop (Fin m) (GenLoop (Fin n) X x) GenLoop.const)
variable {X}
noncomputable abbrev JBCubicalConstOf (p : JBCubicalLoopOf X) : JBCubicalLoopOf X :=
  ⟨p.1,p.2.1,GenLoop.const⟩
noncomputable abbrev JBCubicalReverseOf (p : JBCubicalCoordinateOf X) : JBCubicalCoordinateOf X :=
  ⟨⟨p.1.1,p.1.2.1,GenLoop.symmAt p.2 p.1.2.2⟩,p.2⟩
noncomputable abbrev JBCubicalJoinOf (p : JBCubicalPairOf X) : JBCubicalLoopOf X :=
  ⟨p.1.1.1,p.1.1.2.1,GenLoop.transAt p.1.2 p.1.1.2.2 p.2⟩
noncomputable abbrev JBCubicalNestOf (p : JBCubicalBlocksOf X) : JBCubicalNestedOf X :=
  ⟨p.1,p.2.1,p.2.2.1,(GenLoop.genLoopGenLoopEquiv p.1).symm p.2.2.2⟩
noncomputable abbrev JBCubicalFlattenOf (p : JBCubicalNestedOf X) : JBCubicalBlocksOf X :=
  ⟨p.1,p.2.1,p.2.2.1,GenLoop.genLoopGenLoopEquiv p.1 p.2.2.2⟩
abbrev JBCubicalBoundaryOf (p : JBCubicalLoopOf X) : Prop :=
  ∀ y ∈ Cube.boundary (Fin p.2.1), p.2.2 y = p.1
abbrev JBCubicalReversalInvariantOf (p : JBCubicalCoordinateOf X) : Prop :=
  ∀ j, GenLoop.Homotopic (GenLoop.symmAt p.2 p.1.2.2) (GenLoop.symmAt j p.1.2.2)
abbrev JBCubicalJoinInvariantOf (p : JBCubicalPairOf X) : Prop :=
  ∀ j, GenLoop.Homotopic (GenLoop.transAt p.1.2 p.1.1.2.2 p.2) (GenLoop.transAt j p.1.1.2.2 p.2)
abbrev JBCubicalInsertOf (p : JBCubicalCoordinateOf X) : Prop :=
  ∀ t y, GenLoop.cCompInsert p.2 p.1.2.2.1 (t,y) = GenLoop.toLoop p.2 p.1.2.2 t y
abbrev JBCubicalCurryOf (p : JBCubicalBlocksOf X) : Prop :=
  ∀ y, GenLoop.currySum p.1 p.2.2.2 (y ∘ Sum.inl) (y ∘ Sum.inr) = p.2.2.2 y
abbrev JBCubicalUncurryOf (p : JBCubicalNestedOf X) : Prop :=
  ∀ u v, GenLoop.uncurry p.1 p.2.2.2 (u,v) = p.2.2.2 u v
end
section
open MeasureTheory ProbabilityTheory
structure JBKernelExperimentOf where
  A : MeasCat.{0}
  X : MeasCat.{0}
  k : Kernel A X
  μ : Measure A
structure JBKernelObservationsOf where
  ex : JBKernelExperimentOf
  I : Type
  Y : I → MeasCat.{0}
  f : ∀ i, ex.X → Y i
  meas : ∀ i, Measurable (f i)
abbrev JBKernelAlgebrasOf := Σ p : JBKernelExperimentOf, Σ I : Type, I → MeasurableSpace p.X
abbrev JBKernelCollectionsOf := Σ p : JBKernelExperimentOf, Σ I : Type, I → Set (Set p.X)
structure JBKernelObsPairOf where
  ex : JBKernelExperimentOf
  Y : MeasCat.{0}
  Z : MeasCat.{0}
  f : ex.X → Y
  g : ex.X → Z
  hf : Measurable f
  hg : Measurable g
abbrev JBKernelAlgebraPairOf := Σ p : JBKernelExperimentOf, MeasurableSpace p.X × MeasurableSpace p.X
abbrev JBKernelCollectionPairOf := Σ p : JBKernelExperimentOf, Set (Set p.X) × Set (Set p.X)
abbrev JBKernelIndepObsOf (p : JBKernelObservationsOf) : Prop :=
  Kernel.iIndepFun (β := fun i => p.Y i) p.f p.ex.k p.ex.μ
abbrev JBKernelIndepAlgsOf (p : JBKernelAlgebrasOf) : Prop :=
  Kernel.iIndep p.2.2 p.1.k p.1.μ
abbrev JBKernelIndepCollOf (p : JBKernelCollectionsOf) : Prop :=
  Kernel.iIndepSets p.2.2 p.1.k p.1.μ
abbrev JBKernelIndepObsPairOf (p : JBKernelObsPairOf) : Prop :=
  Kernel.IndepFun p.f p.g p.ex.k p.ex.μ
abbrev JBKernelIndepAlgsPairOf (p : JBKernelAlgebraPairOf) : Prop :=
  Kernel.Indep p.2.1 p.2.2 p.1.k p.1.μ
abbrev JBKernelIndepCollPairOf (p : JBKernelCollectionPairOf) : Prop :=
  Kernel.IndepSets p.2.1 p.2.2 p.1.k p.1.μ
abbrev JBKernelGeneratedSigmaOf (p : JBKernelObservationsOf) : JBKernelAlgebrasOf :=
  ⟨p.ex,p.I,fun i => MeasurableSpace.comap (p.f i) inferInstance⟩
abbrev JBKernelSigmaSetsOf (p : JBKernelAlgebrasOf) : JBKernelCollectionsOf :=
  ⟨p.1,p.2.1,fun i => {s | MeasurableSet[p.2.2 i] s}⟩
abbrev JBKernelPairSigmaOf (p : JBKernelObsPairOf) : JBKernelAlgebraPairOf :=
  ⟨p.ex,MeasurableSpace.comap p.f inferInstance,MeasurableSpace.comap p.g inferInstance⟩
abbrev JBKernelPairSetsOf (p : JBKernelAlgebraPairOf) : JBKernelCollectionPairOf :=
  ⟨p.1,{s | MeasurableSet[p.2.1] s},{s | MeasurableSet[p.2.2] s}⟩
structure JBKernelMarkedOf where
  p : JBKernelObservationsOf
  i : p.I
  j : p.I
  ne : i ≠ j
  indep : JBKernelIndepObsOf p
abbrev JBKernelSelectionOf (p : JBKernelMarkedOf) : JBKernelObsPairOf :=
  ⟨p.p.ex,p.p.Y p.i,p.p.Y p.j,p.p.f p.i,p.p.f p.j,p.p.meas p.i,p.p.meas p.j⟩
abbrev JBKernelSwapOf (p : JBKernelObsPairOf) : JBKernelObsPairOf :=
  ⟨p.ex,p.Z,p.Y,p.g,p.f,p.hg,p.hf⟩
end
section
open MeasureTheory ProbabilityTheory
abbrev JBSwapSpacesOf := MeasCat.{0} × MeasCat.{0}
structure JBKernelRestrictionOf where
  p : JBKernelArrowOf
  h : IsSFiniteKernel p.2.2
  s : Set p.2.1
  hs : MeasurableSet s
structure JBKernelSeriesOf where
  X : MeasCat.{0}
  Y : MeasCat.{0}
  k : ℕ → Kernel X Y
  h : ∀ i, IsSFiniteKernel (k i)
structure JBKernelBooleanOf where
  Y : MeasCat.{0}
  μ : Measure Y
  ν : Measure Y
  hμ : IsProbabilityMeasure μ
  hν : IsProbabilityMeasure ν
noncomputable abbrev JBKernelCopyOf (p : JBMeasCatOf) : JBKernelArrowOf :=
  ⟨p,MeasCat.of (p × p),Kernel.copy p⟩
noncomputable abbrev JBKernelSwapSpaceOf (p : JBSwapSpacesOf) : JBKernelArrowOf :=
  ⟨MeasCat.of (p.1 × p.2),MeasCat.of (p.2 × p.1),Kernel.swap p.1 p.2⟩
noncomputable abbrev JBKernelRestrictedOf (p : JBKernelRestrictionOf) : JBKernelArrowOf :=
  ⟨p.p.1,p.p.2.1,Kernel.restrict p.p.2.2 p.hs⟩
noncomputable abbrev JBKernelSeriesSumOf (p : JBKernelSeriesOf) : JBKernelArrowOf :=
  ⟨p.X,p.Y,Kernel.sum p.k⟩
noncomputable abbrev JBKernelBoolOf (p : JBKernelBooleanOf) : JBKernelArrowOf :=
  ⟨MeasCat.of Bool,p.Y,Kernel.boolKernel p.μ p.ν⟩
abbrev JBKernelDeterministicOf (p : JBKernelArrowOf) : Prop := IsDeterministic p.2.2
end
section
open MeasureTheory ProbabilityTheory
structure JBCDFKernelsOf where
  A : MeasCat.{0}
  B : MeasCat.{0}
  joint : Kernel A (B × ℝ)
  marginal : Kernel A B
  hj : IsFiniteKernel joint
  hm : IsFiniteKernel marginal
abbrev JBCDFRatAuxOf := Σ p : JBCDFKernelsOf,
  {f : p.A × p.B → ℚ → ℝ // IsRatCondKernelCDFAux f p.joint p.marginal}
abbrev JBCDFRatOf := Σ p : JBCDFKernelsOf,
  {f : p.A × p.B → ℚ → ℝ // IsRatCondKernelCDF f p.joint p.marginal}
abbrev JBCDFRealOf := Σ p : JBCDFKernelsOf,
  {f : p.A × p.B → StieltjesFunction ℝ // IsCondKernelCDF f p.joint p.marginal}
abbrev JBCDFMeasuredOf := Σ A : MeasCat.{0}, {μ : Measure (A × ℝ) // IsFiniteMeasure μ}
abbrev JBCDFParamOf := Σ A : MeasCat.{0}, {f : A → ℚ → ℝ // IsMeasurableRatCDF f}
abbrev JBCDFFieldOf := Σ A : MeasCat.{0}, A → StieltjesFunction ℝ
abbrev JBCDFFromAuxOf (p : JBCDFRatAuxOf) : JBCDFRatOf :=
  let := p.1.hj
  let := p.1.hm
  ⟨p.1,p.2.1,p.2.2.isRatCondKernelCDF⟩
noncomputable abbrev JBCDFExtensionOf (p : JBCDFRatOf) : JBCDFRealOf :=
  let := p.1.hj
  ⟨p.1,stieltjesOfMeasurableRat p.2.1 p.2.2.measurable,isCondKernelCDF_stieltjesOfMeasurableRat p.2.2⟩
noncomputable abbrev JBCDFKernelOf (p : JBCDFRealOf) : JBKernelArrowOf :=
  ⟨MeasCat.of (p.1.A × p.1.B),MeasCat.of ℝ,p.2.2.toKernel p.2.1⟩
noncomputable abbrev JBCDFJointOf (p : JBCDFRealOf) : JBKernelArrowOf :=
  ⟨p.1.A,MeasCat.of (p.1.B × ℝ),p.1.joint⟩
noncomputable abbrev JBCDFReconstructedOf (p : JBCDFRealOf) : JBKernelArrowOf :=
  ⟨p.1.A,MeasCat.of (p.1.B × ℝ),Kernel.compProd p.1.marginal (p.2.2.toKernel p.2.1)⟩
noncomputable abbrev JBCDFConditionalOf (p : JBCDFMeasuredOf) : JBCDFFieldOf :=
  ⟨p.1,condCDF p.2.1⟩
noncomputable abbrev JBCDFPointwiseOf (p : JBCDFParamOf) : JBCDFFieldOf :=
  ⟨p.1,p.2.2.stieltjesFunction⟩
abbrev JBCDFProbabilitiesOf (p : JBCDFFieldOf) : Prop :=
  ∀ a, (p.2 a).measure Set.univ = 1
abbrev JBCDFRatAgreementOf (p : JBCDFParamOf) : Prop :=
  ∀ a q, (JBCDFPointwiseOf p).2 a (q : ℚ) = p.2.1 a q
abbrev JBCDFIntegralOf (p : JBCDFMeasuredOf) : Prop :=
  ∀ x : ℝ, Integrable (fun a => condCDF p.2.1 a x) p.2.1.fst
end
section
open Metric Module
open scoped Manifold RealInnerProductSpace InnerProductSpace
abbrev JBStereoSourceOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Σ v : sphere (0 : E) 1, {x : sphere (0 : E) 1 // x ≠ v}
abbrev JBStereoTargetOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  Σ v : sphere (0 : E) 1, ↥((ℝ ∙ (v : E))ᗮ)
structure JBSpherePointOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  n : ℕ
  dim : finrank ℝ E = n + 1
  pole : sphere (0 : E) 1
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBStereoProjectOf (p : JBStereoSourceOf E) : JBStereoTargetOf E :=
  ⟨p.1,stereoToFun (p.1 : E) p.2.1⟩
noncomputable abbrev JBStereoLiftOf (p : JBStereoTargetOf E) : JBStereoSourceOf E :=
  ⟨p.1,stereoInvFun (norm_eq_of_mem_sphere p.1) p.2,
    stereoInvFun_ne_north_pole (norm_eq_of_mem_sphere p.1) p.2⟩
noncomputable abbrev JBStereoChartOf (p : JBStereoSourceOf E) : JBStereoTargetOf E :=
  ⟨p.1,stereographic (norm_eq_of_mem_sphere p.1) p.2.1⟩
abbrev JBStereoSourceValidOf (p : JBStereoSourceOf E) : Prop :=
  p.2.1 ∈ (stereographic (norm_eq_of_mem_sphere p.1)).source
abbrev JBStereoOntoOf (p : JBSpherePointOf E) : Prop :=
  let : Fact (finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  (stereographic' p.n p.pole).target = Set.univ
abbrev JBStereoOmittedPointOf (p : JBSpherePointOf E) : Prop :=
  let : Fact (finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  (stereographic' p.n p.pole).source = {p.pole}ᶜ
abbrev JBSphereImmersedOf (p : JBSpherePointOf E) : Prop :=
  let : Fact (finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  Function.Injective (mvfderiv (𝓡 p.n) ((↑) : sphere (0 : E) 1 → E) p.pole)
abbrev JBSphereTangentPlaneOf (p : JBSpherePointOf E) : Prop :=
  let : Fact (finrank ℝ E = p.n + 1) := ⟨p.dim⟩
  (mvfderiv (𝓡 p.n) ((↑) : sphere (0 : E) 1 → E) p.pole).range = (ℝ ∙ (p.pole : E))ᗮ
end
end Leanify.Types
