import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section LeftWhiskerCompositeComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeWhCoCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ B
  H : B ⥤ E
  X : C
abbrev JFLeWhCoCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeWhCoCvQData C
open Classical in
noncomputable abbrev JFLeWhCoCvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeWhCoCvQInputOf C) : Prop := letI := S.d; letI := S.b; letI := S.e; ((Functor.whiskeringLeftObjCompIso (E := S.E) S.F S.G).hom.app S.H).app S.X = 𝟙 _
end LeftWhiskerCompositeComparisonValues
section RightWhiskerCompositeComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiWhCoCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ B
  H : E ⥤ C
  X : E
abbrev JFRiWhCoCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiWhCoCvQData C
open Classical in
noncomputable abbrev JFRiWhCoCvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiWhCoCvQInputOf C) : Prop := letI := S.d; letI := S.b; letI := S.e; ((Functor.whiskeringRightObjCompIso (E := S.E) S.F S.G).hom.app S.H).app S.X = 𝟙 _
end RightWhiskerCompositeComparisonValues
section SecondWhiskeringVariableValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeWhTriVrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  T : Type
  [t : Leanify.Types.SmallCategory T]
  F : C ⥤ D
  G : A ⥤ B
  J : H ⥤ T
  P : D ⥤ B ⥤ T ⥤ E
  Q : A ⥤ B
  α : G ⟶ Q
  X : C
  Y : A
  Z : H
abbrev JFLeWhTriVrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeWhTriVrVQData C
open Classical in
noncomputable abbrev JFLeWhTriVrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeWhTriVrVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.h; letI := S.t; ((Functor.whiskeringLeft₃ObjMap S.H S.T S.E S.F S.α |>.app S.J).app S.P |>.app S.X |>.app S.Y |>.app S.Z) = (((S.P.obj (S.F.obj S.X)).map (S.α.app S.Y)).app (S.J.obj S.Z))
end SecondWhiskeringVariableValues
section ThirdWhiskeringVariableValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiWhTriVrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  T : Type
  [t : Leanify.Types.SmallCategory T]
  F : C ⥤ D
  G : A ⥤ B
  J : H ⥤ T
  P : D ⥤ B ⥤ T ⥤ E
  Q : H ⥤ T
  α : J ⟶ Q
  X : C
  Y : A
  Z : H
abbrev JFRiWhTriVrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiWhTriVrVQData C
open Classical in
noncomputable abbrev JFRiWhTriVrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiWhTriVrVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.h; letI := S.t; ((Functor.whiskeringLeft₃ObjObjMap S.E S.F S.G S.α).app S.P |>.app S.X |>.app S.Y |>.app S.Z) = ((S.P.obj (S.F.obj S.X)).obj (S.G.obj S.Y)).map (S.α.app S.Z)
end ThirdWhiskeringVariableValues
section SingleArrowDiagramComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiArDiCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSiArDiCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiArDiCvQData C
open Classical in
noncomputable abbrev JFSiArDiCvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiArDiCvQInputOf C) : Prop := letI := S.d; (S.F.mapComposableArrowsObjMk₁Iso S.f).hom.app 0 = 𝟙 (S.F.obj S.X)
end SingleArrowDiagramComparisonValues
section DoubleArrowDiagramComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDoArDiCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
  Z : C
  g : Y ⟶ Z
abbrev JFDoArDiCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDoArDiCvQData C
open Classical in
noncomputable abbrev JFDoArDiCvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDoArDiCvQInputOf C) : Prop := letI := S.d; (S.F.mapComposableArrowsObjMk₂Iso S.f S.g).hom.app 0 = 𝟙 (S.F.obj S.X)
end DoubleArrowDiagramComparisonValues
section SequenceFunctorSuccessorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeqFuScVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : ℕ → C
  f : ∀ i, X i ⟶ X (i + 1)
  n : ℕ
abbrev JFSeqFuScVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeqFuScVQData C
open Classical in
noncomputable abbrev JFSeqFuScVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeqFuScVQInputOf C) : Prop := (Functor.ofSequence S.f).map (homOfLE (Nat.le_add_right S.n 1)) = S.f S.n
end SequenceFunctorSuccessorValues
section LinearFunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLinFuArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : Type
  [r : Semiring R]
  [a : Preadditive C]
  [b : Preadditive D]
  [u : CategoryTheory.Linear R C]
  [v : CategoryTheory.Linear R D]
  F : C ⥤ D
  [l : Functor.Linear R F]
  [p : F.Additive]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLinFuArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLinFuArVQData C
open Classical in
noncomputable abbrev JFLinFuArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLinFuArVQInputOf C) : Prop := letI := S.d; letI := S.r; letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.l; letI := S.p; S.F.mapLinearMap S.R S.f = S.F.map S.f
end LinearFunctorArrowValues
section ContinuousRestrictionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFContReCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [f : F.IsContinuous J K]
  P : Sheaf K A
abbrev JFContReCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFContReCoVQData C
open Classical in
noncomputable abbrev JFContReCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFContReCoVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.f; (S.F.sheafPushforwardContinuousCompSheafToPresheafIso S.A S.J S.K).hom.app S.P = 𝟙 (S.F.op ⋙ S.P.obj)
end ContinuousRestrictionComponents
section CocontinuousRestrictionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCocontReCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [f : F.IsCocontinuous J K]
  [u : ∀ P : Cᵒᵖ ⥤ A, F.op.HasPointwiseRightKanExtension P]
  P : Sheaf J A
abbrev JFCocontReCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCocontReCoVQData C
open Classical in
noncomputable abbrev JFCocontReCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCocontReCoVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.f; letI := S.u; (S.F.sheafPushforwardCocontinuousCompSheafToPresheafIso S.A S.J S.K).hom.app S.P = 𝟙 (S.F.op.ran.obj S.P.obj)
end CocontinuousRestrictionComponents
section ContinuousIdentityPushforwardComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFContIdPuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  P : Sheaf J A
abbrev JFContIdPuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFContIdPuCoVQData C
open Classical in
noncomputable abbrev JFContIdPuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFContIdPuCoVQInputOf C) : Prop := letI := S.a; (Functor.sheafPushforwardContinuousId S.A S.J).hom.app S.P = 𝟙 S.P
end ContinuousIdentityPushforwardComponents
section ContinuousCompositionPushforwardComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFContCoPuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [f : F.IsContinuous J K]
  L : GrothendieckTopology E
  G : D ⥤ E
  [g : G.IsContinuous K L]
  P : Sheaf L A
abbrev JFContCoPuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFContCoPuCoVQData C
open Classical in
noncomputable abbrev JFContCoPuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFContCoPuCoVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.e; letI := S.f; letI := S.g; (Functor.sheafPushforwardContinuousComp S.F S.G S.A S.J S.K S.L).hom.app S.P = 𝟙 _
end ContinuousCompositionPushforwardComponents
section ContinuousIsoPushforwardComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFContIsoPuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [f : F.IsContinuous J K]
  G : C ⥤ D
  [g : G.IsContinuous J K]
  i : F ≅ G
abbrev JFContIsoPuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFContIsoPuCoVQData C
open Classical in
noncomputable abbrev JFContIsoPuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFContIsoPuCoVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.f; letI := S.g; (Functor.sheafPushforwardContinuousIso S.i S.A S.J S.K).hom = Functor.sheafPushforwardContinuousNatTrans S.i.inv S.A S.J S.K
end ContinuousIsoPushforwardComponents
section ContinuousIdentityIsoPushforwardComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFContIdIsoPuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  F : C ⥤ C
  [f : F.IsContinuous J J]
  i : F ≅ 𝟭 C
abbrev JFContIdIsoPuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFContIdIsoPuVQData C
open Classical in
noncomputable abbrev JFContIdIsoPuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFContIdIsoPuVQInputOf C) : Prop := letI := S.a; letI := S.f; Functor.sheafPushforwardContinuousId' S.i S.A S.J = Functor.sheafPushforwardContinuousIso S.i S.A S.J S.J ≪≫ Functor.sheafPushforwardContinuousId S.A S.J
end ContinuousIdentityIsoPushforwardComponents
section ContinuousCompositeIsoPushforwardComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFContCoIsoPuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [f : F.IsContinuous J K]
  L : GrothendieckTopology E
  G : D ⥤ E
  [g : G.IsContinuous K L]
  H : C ⥤ E
  [u : H.IsContinuous J L]
  i : F ⋙ G ≅ H
abbrev JFContCoIsoPuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFContCoIsoPuVQData C
open Classical in
noncomputable abbrev JFContCoIsoPuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFContCoIsoPuVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.e; letI := S.f; letI := S.g; letI := S.u; letI := Functor.isContinuous_comp S.F S.G S.J S.K S.L; Functor.sheafPushforwardContinuousComp' S.i S.A S.J S.K S.L = Functor.sheafPushforwardContinuousComp S.F S.G S.A S.J S.K S.L ≪≫ Functor.sheafPushforwardContinuousIso S.i S.A S.J S.L
end ContinuousCompositeIsoPushforwardComponents
section MappedGrpFunctorObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMapGrpFnObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [u : CartesianMonoidalCategory C]
  [v : CartesianMonoidalCategory D]
  F : C ⥤ₗ D
  X : Grp C
abbrev JFMapGrpFnObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMapGrpFnObVQData C
open Classical in
noncomputable abbrev JFMapGrpFnObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMapGrpFnObVQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.v; (((Functor.mapGrpFunctor (C := C) (D := S.D)).obj S.F).obj S.X).X = S.F.obj.obj S.X.X
end MappedGrpFunctorObjectValues
section MappedAddGrpFunctorObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMapAddGrpFnObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [u : CartesianMonoidalCategory C]
  [v : CartesianMonoidalCategory D]
  F : C ⥤ₗ D
  X : AddGrp C
abbrev JFMapAddGrpFnObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMapAddGrpFnObVQData C
open Classical in
noncomputable abbrev JFMapAddGrpFnObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMapAddGrpFnObVQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.v; (((Functor.mapAddGrpFunctor (C := C) (D := S.D)).obj S.F).obj S.X).X = S.F.obj.obj S.X.X
end MappedAddGrpFunctorObjectValues
section MappedCommGrpFunctorObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMapCommGrpFnObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [u : CartesianMonoidalCategory C]
  [v : CartesianMonoidalCategory D]
  [b : BraidedCategory C]
  [a : BraidedCategory D]
  F : C ⥤ₗ D
  X : CommGrp C
abbrev JFMapCommGrpFnObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMapCommGrpFnObVQData C
open Classical in
noncomputable abbrev JFMapCommGrpFnObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMapCommGrpFnObVQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.v; letI := S.b; letI := S.a; (((Functor.mapCommGrpFunctor (C := C) (D := S.D)).obj S.F).obj S.X).X = S.F.obj.obj S.X.X
end MappedCommGrpFunctorObjectValues
section LeftDerivedIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeDrIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  W : MorphismProperty C
  L : C ⥤ D
  [l : L.IsLocalization W]
  F : C ⥤ H
  G : C ⥤ H
  i : F ≅ G
  P : D ⥤ H
  Q : D ⥤ H
  α : L ⋙ P ⟶ F
  β : L ⋙ Q ⟶ G
  [u : P.IsLeftDerivedFunctor α W]
  [v : Q.IsLeftDerivedFunctor β W]
abbrev JFLeDrIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeDrIsoVQData C
open Classical in
noncomputable abbrev JFLeDrIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeDrIsoVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.l; letI := S.u; letI := S.v; (Functor.leftDerivedNatIso S.P S.Q S.α S.β S.W S.i).hom = Functor.leftDerivedNatTrans S.P S.Q S.α S.β S.W S.i.hom
end LeftDerivedIsomorphismValues
section RightDerivedIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiDrIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  W : MorphismProperty C
  L : C ⥤ D
  [l : L.IsLocalization W]
  F : C ⥤ H
  G : C ⥤ H
  i : F ≅ G
  P : D ⥤ H
  Q : D ⥤ H
  α : F ⟶ L ⋙ P
  β : G ⟶ L ⋙ Q
  [u : P.IsRightDerivedFunctor α W]
  [v : Q.IsRightDerivedFunctor β W]
abbrev JFRiDrIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiDrIsoVQData C
open Classical in
noncomputable abbrev JFRiDrIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiDrIsoVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.l; letI := S.u; letI := S.v; (Functor.rightDerivedNatIso S.P S.Q S.α S.β S.W S.i).hom = Functor.rightDerivedNatTrans S.P S.Q S.α S.β S.W S.i.hom
end RightDerivedIsomorphismValues
section RightKanUniqueIsoLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKanUnLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  G : C ⥤ H
  i : F ≅ G
  P : D ⥤ H
  Q : D ⥤ H
  α : L ⋙ P ⟶ F
  β : L ⋙ Q ⟶ G
  [u : P.IsRightKanExtension α]
  [v : Q.IsRightKanExtension β]
abbrev JFRiKanUnLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKanUnLiVQData C
open Classical in
noncomputable abbrev JFRiKanUnLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanUnLiVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.u; letI := S.v; (S.P.rightKanExtensionUniqueOfIso S.α S.i S.Q S.β).hom = S.Q.liftOfIsRightKanExtension S.β S.P (S.α ≫ S.i.hom)
end RightKanUniqueIsoLiftValues
section ShrunkFunctorLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShrFuLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  x : Shrink.{0} (F.obj X)
abbrev JFShrFuLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShrFuLiVQData C
open Classical in
noncomputable abbrev JFShrFuLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShrFuLiVQInputOf C) : Prop := (FunctorToTypes.shrinkCompUliftFunctorIso.{0,0,0,0,0} S.F).hom.app S.X (ULift.up S.x) = S.x
end ShrunkFunctorLiftValues
section MatrixIdentityFunctorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMatIdFCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  X : Mat_ C
abbrev JFMatIdFCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMatIdFCoVQData C
open Classical in
noncomputable abbrev JFMatIdFCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMatIdFCoVQInputOf C) : Prop := letI := S.p; (Functor.mapMatId (C := C)).hom.app S.X = 𝟙 S.X
end MatrixIdentityFunctorComponents
section MatrixCompositeFunctorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMatCoFCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  [p : Preadditive C]
  [q : Preadditive D]
  [r : Preadditive E]
  F : C ⥤ D
  [f : F.Additive]
  G : D ⥤ E
  [g : G.Additive]
  X : Mat_ C
abbrev JFMatCoFCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMatCoFCoVQData C
open Classical in
noncomputable abbrev JFMatCoFCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMatCoFCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.p; letI := S.q; letI := S.r; letI := S.f; letI := S.g; (Functor.mapMatComp S.F S.G).hom.app S.X = 𝟙 _
end MatrixCompositeFunctorComponents
section GrothendieckTransportArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGroTrArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Grothendieck F
  Y : C
  t : X.base ⟶ Y
abbrev JFGroTrArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGroTrArVQData C
open Classical in
noncomputable abbrev JFGroTrArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroTrArVQInputOf C) : Prop := (S.X.toTransport S.t).base = S.t
end GrothendieckTransportArrowValues
section GradedIsoAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGraIsoAsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : GradedObject I C
  Y : GradedObject I C
  e : ∀ i, X i ≅ Y i
  j : I
abbrev JFGraIsoAsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGraIsoAsVQData C
open Classical in
noncomputable abbrev JFGraIsoAsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGraIsoAsVQInputOf C) : Prop := (GradedObject.isoMk S.X S.Y S.e).hom S.j = (S.e S.j).hom
end GradedIsoAssemblyValues
section GradedReindexIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGraReIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  X : GradedObject I C
  Y : GradedObject I C
  e : X ≅ Y
  p : I → J
  [h : ∀ j : J, HasColimitsOfShape (Discrete (p ⁻¹' {j})) C]
abbrev JFGraReIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGraReIsoVQData C
open Classical in
noncomputable abbrev JFGraReIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGraReIsoVQInputOf C) : Prop := letI := S.h; (GradedObject.mapIso S.e S.p).hom = (GradedObject.map C S.p).map S.e.hom
end GradedReindexIsoValues
section GradedSingleEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGraSiEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [i : DecidableEq I]
  [h : HasInitial C]
  j : I
  X : C
abbrev JFGraSiEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGraSiEvVQData C
open Classical in
noncomputable abbrev JFGraSiEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGraSiEvVQInputOf C) : Prop := letI := S.i; letI := S.h; (GradedObject.singleCompEval C S.j).hom.app S.X = (GradedObject.singleObjApplyIso S.j S.X).hom
end GradedSingleEvaluationValues
section InducedHomIdentificationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndOrdHoIdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  F : D → C
  X : InducedCategory C F
  Y : InducedCategory C F
  f : X ⟶ Y
abbrev JFIndOrdHoIdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndOrdHoIdVQData C
open Classical in
noncomputable abbrev JFIndOrdHoIdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndOrdHoIdVQInputOf C) : Prop := InducedCategory.homEquiv S.f = S.f.hom
end InducedHomIdentificationValues
section InducedAddHomIdentificationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndAdHoIdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  D : Type
  F : D → C
  X : InducedCategory C F
  Y : InducedCategory C F
  f : X ⟶ Y
abbrev JFIndAdHoIdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndAdHoIdVQData C
open Classical in
noncomputable abbrev JFIndAdHoIdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndAdHoIdVQInputOf C) : Prop := letI := S.p; InducedCategory.homAddEquiv S.f = S.f.hom
end InducedAddHomIdentificationValues
section InducedLinearHomIdentificationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndLiHoIdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  R : Type
  [r : Semiring R]
  [p : Preadditive C]
  [l : CategoryTheory.Linear R C]
  D : Type
  F : D → C
  X : InducedCategory C F
  Y : InducedCategory C F
  f : X ⟶ Y
abbrev JFIndLiHoIdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndLiHoIdVQData C
open Classical in
noncomputable abbrev JFIndLiHoIdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndLiHoIdVQInputOf C) : Prop := letI := S.r; letI := S.p; letI := S.l; InducedCategory.homLinearEquiv (R := S.R) S.f = S.f.hom
end InducedLinearHomIdentificationValues
section BoundCoverMiddleArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBoCoMiArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  U : J.Cover X
  V : ∀ i : U.Arrow, J.Cover i.Y
  i : (U.bind V).Arrow
abbrev JFBoCoMiArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBoCoMiArVQData C
open Classical in
noncomputable abbrev JFBoCoMiArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBoCoMiArVQInputOf C) : Prop := S.i.fromMiddle.f = S.i.fromMiddleHom
end BoundCoverMiddleArrowValues
section SieveClosureOperatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSieClOpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  U : Sieve X
abbrev JFSieClOpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSieClOpVQData C
open Classical in
noncomputable abbrev JFSieClOpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSieClOpVQInputOf C) : Prop := S.J.closureOperator S.X S.U = S.J.close S.U
end SieveClosureOperatorValues
section PresheafSitePointMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrSiPoMeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFPrSiPoMeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrSiPoMeVQData C
open Classical in
noncomputable abbrev JFPrSiPoMeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSiPoMeVQInputOf C) : Prop := GrothendieckTopology.pointsBot.{0} C (GrothendieckTopology.pointBotFunctor.{0}.obj S.X)
end PresheafSitePointMembership
section PointYonedaFiberValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoiYoFiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  Φ : J.Point.{0}
  X : C
  x : Φ.fiber.obj X
abbrev JFPoiYoFiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoiYoFiVQData C
open Classical in
noncomputable abbrev JFPoiYoFiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoiYoFiVQInputOf C) : Prop := S.Φ.shrinkYonedaCompPresheafFiberIso.inv.app S.X S.x = S.Φ.toPresheafFiber S.X S.x (shrinkYoneda.{0}.obj S.X) (shrinkYonedaObjObjEquiv.symm (𝟙 S.X))
end PointYonedaFiberValues
section SkyscraperAdjunctionMorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkyAdMoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  Φ : J.Point.{0}
  [u : HasProducts.{0} A]
  [v : HasColimitsOfSize.{0,0} A]
  P : Cᵒᵖ ⥤ A
  X : A
  f : Φ.presheafFiber.obj P ⟶ X
abbrev JFSkyAdMoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkyAdMoVQData C
open Classical in
noncomputable abbrev JFSkyAdMoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkyAdMoVQInputOf C) : Prop := letI := S.a; letI := S.u; letI := S.v; S.Φ.skyscraperPresheafAdjunction.homEquiv S.P S.X S.f = S.Φ.skyscraperPresheafHomEquiv S.f
end SkyscraperAdjunctionMorphismValues
section PointSheafCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoShCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  J : GrothendieckTopology C
  Φ : J.Point.{0}
  [u : HasColimitsOfSize.{0,0} A]
  [v : HasColimitsOfSize.{0,0} B]
  F : A ⥤ B
  [p : PreservesFilteredColimitsOfSize.{0,0} F]
  [q : J.HasSheafCompose F]
  P : Sheaf J A
abbrev JFPoShCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoShCoVQData C
open Classical in
noncomputable abbrev JFPoShCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoShCoVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.u; letI := S.v; letI := S.p; letI := S.q; (S.Φ.sheafFiberCompIso S.F).hom.app S.P = (S.Φ.presheafFiberCompIso S.F).hom.app S.P.obj
end PointSheafCompositionValues
section KaroubiExtensionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKarExArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Idempotents.Karoubi D
  G : C ⥤ Idempotents.Karoubi D
  α : F ⟶ G
  P : Idempotents.Karoubi C
abbrev JFKarExArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarExArVQData C
open Classical in
noncomputable abbrev JFKarExArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarExArVQInputOf C) : Prop := letI := S.d; ((Idempotents.FunctorExtension₁.map S.α).app S.P).f = (S.F.map S.P.p).f ≫ (S.α.app S.P.X).f
end KaroubiExtensionArrowValues
section KaroubiEmbeddingArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKarEmArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : Idempotents.Karoubi (C ⥤ D)
  Q : Idempotents.Karoubi (C ⥤ D)
  f : P ⟶ Q
  X : C
abbrev JFKarEmArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarEmArVQData C
open Classical in
noncomputable abbrev JFKarEmArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarEmArVQInputOf C) : Prop := letI := S.d; ((Idempotents.KaroubiFunctorCategoryEmbedding.map S.f).app S.X).f = S.f.f.app S.X
end KaroubiEmbeddingArrowValues
section KaroubiExtensionRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKarExReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
abbrev JFKarExReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarExReVQData C
open Classical in
noncomputable abbrev JFKarExReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarExReVQInputOf C) : Prop := letI := S.d; (((Idempotents.functorExtension₂CompWhiskeringLeftToKaroubiIso C S.D).hom.app S.F).app S.X).f = 𝟙 (S.F.obj S.X)
end KaroubiExtensionRestrictionValues
section GroupObjectMorphismConstructorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrObMoCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  X : Grp C
  Y : Grp C
  f : X.X ⟶ Y.X
  [p : IsMonHom f]
abbrev JFGrObMoCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrObMoCvQData C
open Classical in
noncomputable abbrev JFGrObMoCvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrObMoCvQInputOf C) : Prop := letI := S.c; letI := S.p; (Grp.homMk (A := S.X) (B := S.Y) S.f).hom.hom = S.f
end GroupObjectMorphismConstructorValues
section GroupObjectMonoidLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrObMoLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  X : Grp C
  Y : Grp C
  f : X.toMon ⟶ Y.toMon
abbrev JFGrObMoLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrObMoLiVQData C
open Classical in
noncomputable abbrev JFGrObMoLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrObMoLiVQInputOf C) : Prop := letI := S.c; (Grp.homMk' (A := S.X) (B := S.Y) S.f).hom = S.f
end GroupObjectMonoidLiftValues
section GroupObjectIsoLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrObIsoLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  X : C
  Y : C
  [x : GrpObj X]
  [y : GrpObj Y]
  i : X ≅ Y
  [p : IsMonHom i.hom]
abbrev JFGrObIsoLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrObIsoLiVQData C
open Classical in
noncomputable abbrev JFGrObIsoLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrObIsoLiVQInputOf C) : Prop := letI := S.c; letI := S.x; letI := S.y; letI := S.p; (Grp.mkIso' S.i).hom.hom.hom = S.i.hom
end GroupObjectIsoLiftValues
section VertexGroupImageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVerGrImVQData (C : Type) [Leanify.Types.SmallGroupoid C] where
  D : Type
  [d : Leanify.Types.SmallGroupoid D]
  F : C ⥤ D
  X : C
  f : X ⟶ X
abbrev JFVerGrImVQInputOf (C : Type) [Leanify.Types.SmallGroupoid C] := JFVerGrImVQData C
open Classical in
noncomputable abbrev JFVerGrImVQLawOf {C : Type} [Leanify.Types.SmallGroupoid C] (S : JFVerGrImVQInputOf C) : Prop := letI := S.d; S.F.mapVertexGroup S.X S.f = S.F.map S.f
end VertexGroupImageValues
section SlicedSitePointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSliSiPoiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  Φ : J.Point.{0}
  X : C
  x : Φ.fiber.obj X
  Y : Over X
abbrev JFSliSiPoiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSliSiPoiVQData C
open Classical in
noncomputable abbrev JFSliSiPoiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSliSiPoiVQInputOf C) : Prop := (S.Φ.over S.x).fiber.obj S.Y = {y : S.Φ.fiber.obj S.Y.left // S.Φ.fiber.map S.Y.hom y = S.x}
end SlicedSitePointValues
section OneHypercoverIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOnHyIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  E : J.OneHypercover.{0} X
  F : J.OneHypercover.{0} X
  i : E.toPreOneHypercover ≅ F.toPreOneHypercover
abbrev JFOnHyIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOnHyIsoVQData C
open Classical in
noncomputable abbrev JFOnHyIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOnHyIsoVQInputOf C) : Prop := (GrothendieckTopology.OneHypercover.isoMk (E := S.E) (F := S.F) S.i).hom = S.i.hom
end OneHypercoverIsoValues
section OneHypercoverMultiforkValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOnHyMuFoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  X : C
  E : J.OneHypercover.{0} X
  P : Sheaf J A
  c : Multifork (E.multicospanIndex P.obj)
  i : E.I₀
abbrev JFOnHyMuFoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOnHyMuFoVQData C
open Classical in
noncomputable abbrev JFOnHyMuFoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOnHyMuFoVQInputOf C) : Prop := letI := S.a; GrothendieckTopology.OneHypercover.multiforkLift (E := S.E) (F := S.P) S.c ≫ S.P.obj.map (S.E.f S.i).op = S.c.ι S.i
end OneHypercoverMultiforkValues
section MayerVietorisGluingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMavGlVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [j : HasWeakSheafify J (Type 0)]
  Q : J.MayerVietorisSquare
  P : Cᵒᵖ ⥤ Type
  h : Q.SheafCondition P
  x : P.obj (op Q.X₂)
  y : P.obj (op Q.X₃)
  w : P.map Q.f₁₂.op x = P.map Q.f₁₃.op y
abbrev JFMavGlVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMavGlVaVQData C
open Classical in
noncomputable abbrev JFMavGlVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMavGlVaVQInputOf C) : Prop := letI := S.j; (S.Q.toPullbackObj S.P (S.h.glue S.x S.y S.w)).val = (S.x, S.y)
end MayerVietorisGluingValues
section MayerVietorisConnectingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMavConVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [j : HasWeakSheafify J (Type 0)]
  Q : J.MayerVietorisSquare
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  P : Sheaf J AddCommGrpCat.{0}
  n : ℕ
abbrev JFMavConVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMavConVaVQData C
open Classical in
noncomputable abbrev JFMavConVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMavConVaVQInputOf C) : Prop := letI := S.j; letI := S.a; letI := S.b; (S.Q.sequence S.P S.n (S.n + 1) rfl).map' 2 3 = S.Q.δ S.P S.n (S.n + 1) rfl
end MayerVietorisConnectingValues
section PointComapSkyscraperValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoCoSkVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  Φ : K.Point.{0}
  F : C ⥤ D
  [r : RepresentablyFlat F]
  h : CoverPreserving J K F
  [u : InitiallySmall.{0} (F ⋙ Φ.fiber).Elements]
  [v : HasProducts.{0} A]
  [t : F.IsContinuous J K]
  X : A
abbrev JFPoCoSkVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoCoSkVaVQData C
open Classical in
noncomputable abbrev JFPoCoSkVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoCoSkVaVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.r; letI := S.u; letI := S.v; letI := S.t; (S.Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous S.F S.h S.A).hom.app S.X = 𝟙 _
end PointComapSkyscraperValues
section PointComapFiberConjugationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoCoFiCvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  Φ : K.Point.{0}
  F : C ⥤ D
  [r : RepresentablyFlat F]
  h : CoverPreserving J K F
  [u : InitiallySmall.{0} (F ⋙ Φ.fiber).Elements]
  [v : HasProducts.{0} A]
  [t : F.IsContinuous J K]
  [j : (F.sheafPushforwardContinuous A J K).IsRightAdjoint]
  [l : HasColimitsOfSize.{0,0} A]
abbrev JFPoCoFiCvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoCoFiCvVQData C
open Classical in
noncomputable abbrev JFPoCoFiCvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoCoFiCvVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.r; letI := S.u; letI := S.v; letI := S.t; letI := S.j; letI := S.l; S.Φ.sheafFiberComapIso S.F S.h S.A = (conjugateIsoEquiv ((S.F.sheafAdjunctionContinuous S.A S.J S.K).comp S.Φ.skyscraperSheafAdjunction) (S.Φ.comap S.F S.h).skyscraperSheafAdjunction).symm (S.Φ.skyscraperSheafFunctorCompSheafPushforwardContinuous S.F S.h S.A)
end PointComapFiberConjugationValues
section FilteredParallelMapEqualizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFilteredPaEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : IsFilteredOrEmpty C]
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
abbrev JFFilteredPaEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFilteredPaEqVQData C
open Classical in
noncomputable abbrev JFFilteredPaEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFilteredPaEqVQInputOf C) : Prop := letI := S.h; S.f ≫ IsFiltered.coeqHom S.f S.g = S.g ≫ IsFiltered.coeqHom S.f S.g
end FilteredParallelMapEqualizations
section CofilteredParallelMapEqualizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCofilteredPaEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : IsCofilteredOrEmpty C]
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
abbrev JFCofilteredPaEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCofilteredPaEqVQData C
open Classical in
noncomputable abbrev JFCofilteredPaEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCofilteredPaEqVQInputOf C) : Prop := letI := S.h; IsCofiltered.eqHom S.f S.g ≫ S.f = IsCofiltered.eqHom S.f S.g ≫ S.g
end CofilteredParallelMapEqualizations
section SubterminalDiagonalInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSubtDiInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  h : IsSubterminal X
  [p : HasBinaryProduct X X]
abbrev JFSubtDiInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSubtDiInVQData C
open Classical in
noncomputable abbrev JFSubtDiInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSubtDiInVQInputOf C) : Prop := letI := S.p; S.h.isoDiag.inv = Limits.diag S.X
end SubterminalDiagonalInverseValues
section InverseEquivalenceCompositeDuality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInvEqCoDuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : C ≌ D
  F : C ⥤ E
  H : D ⥤ E
  i : F ≅ G.functor ⋙ H
abbrev JFInvEqCoDuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInvEqCoDuVQData C
open Classical in
noncomputable abbrev JFInvEqCoDuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInvEqCoDuVQInputOf C) : Prop := letI := S.d; letI := S.e; (Iso.inverseCompIso (G := S.G) S.i).inv = (Iso.isoInverseComp (G := S.G) S.i.symm).hom
end InverseEquivalenceCompositeDuality
section JoinLeftSumComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoLeSuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
abbrev JFJoLeSuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoLeSuCoVQData C
open Classical in
noncomputable abbrev JFJoLeSuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoLeSuCoVQInputOf C) : Prop := letI := S.d; (Join.inlCompFromSum C S.D).hom.app S.X = 𝟙 _
end JoinLeftSumComponentValues
section JoinRightSumComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoRiSuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : D
abbrev JFJoRiSuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoRiSuCoVQData C
open Classical in
noncomputable abbrev JFJoRiSuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoRiSuCoVQInputOf C) : Prop := letI := S.d; (Join.inrCompFromSum C S.D).hom.app S.X = 𝟙 _
end JoinRightSumComponentValues
section JoinLeftOppositeComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoLeOpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
abbrev JFJoLeOpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoLeOpCoVQData C
open Classical in
noncomputable abbrev JFJoLeOpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoLeOpCoVQInputOf C) : Prop := letI := S.d; (Join.InclLeftCompRightOpOpEquivFunctor C S.D).hom.app S.X = 𝟙 _
end JoinLeftOppositeComponentValues
section JoinRightOppositeComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoRiOpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : D
abbrev JFJoRiOpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoRiOpCoVQData C
open Classical in
noncomputable abbrev JFJoRiOpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoRiOpCoVQInputOf C) : Prop := letI := S.d; (Join.InclRightCompRightOpOpEquivFunctor C S.D).hom.app S.X = 𝟙 _
end JoinRightOppositeComponentValues
section JoinLeftInverseOppositeComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoLeIOCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : Dᵒᵖ
abbrev JFJoLeIOCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoLeIOCoVQData C
open Classical in
noncomputable abbrev JFJoLeIOCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoLeIOCoVQInputOf C) : Prop := letI := S.d; (Join.inclLeftCompOpEquivInverse C S.D).hom.app S.X = 𝟙 _
end JoinLeftInverseOppositeComponentValues
section JoinRightInverseOppositeComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoRiIOCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : Cᵒᵖ
abbrev JFJoRiIOCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoRiIOCoVQData C
open Classical in
noncomputable abbrev JFJoRiIOCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoRiIOCoVQInputOf C) : Prop := letI := S.d; (Join.inclRightCompOpEquivInverse C S.D).hom.app S.X = 𝟙 _
end JoinRightInverseOppositeComponentValues
section JoinFunctorLeftComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoFnLeCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  G : D ⥤ E
  α : CategoryTheory.Prod.fst C D ⋙ F ⟶ CategoryTheory.Prod.snd C D ⋙ G
  X : C
abbrev JFJoFnLeCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoFnLeCoVQData C
open Classical in
noncomputable abbrev JFJoFnLeCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoFnLeCoVQInputOf C) : Prop := letI := S.d; letI := S.e; (Join.mkFunctorLeft S.F S.G S.α).hom.app S.X = 𝟙 _
end JoinFunctorLeftComponentValues
section JoinFunctorRightComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoFnRiCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  G : D ⥤ E
  α : CategoryTheory.Prod.fst C D ⋙ F ⟶ CategoryTheory.Prod.snd C D ⋙ G
  X : D
abbrev JFJoFnRiCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoFnRiCoVQData C
open Classical in
noncomputable abbrev JFJoFnRiCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoFnRiCoVQInputOf C) : Prop := letI := S.d; letI := S.e; (Join.mkFunctorRight S.F S.G S.α).hom.app S.X = 𝟙 _
end JoinFunctorRightComponentValues
section JoinMapPairLeftComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoPaLeCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  F : C ⥤ E
  G : D ⥤ B
  X : C
abbrev JFJoPaLeCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoPaLeCoVQData C
open Classical in
noncomputable abbrev JFJoPaLeCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoPaLeCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; (Join.mapPairLeft S.F S.G).hom.app S.X = 𝟙 _
end JoinMapPairLeftComponentValues
section JoinMapPairRightComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoPaRiCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  F : C ⥤ E
  G : D ⥤ B
  X : D
abbrev JFJoPaRiCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoPaRiCoVQData C
open Classical in
noncomputable abbrev JFJoPaRiCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoPaRiCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; (Join.mapPairRight S.F S.G).hom.app S.X = 𝟙 _
end JoinMapPairRightComponentValues
section JoinReassemblyComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoReAsCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : Join C D ⥤ E
  X : C
  Y : D
abbrev JFJoReAsCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoReAsCoVQData C
open Classical in
noncomputable abbrev JFJoReAsCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoReAsCoVQInputOf C) : Prop := letI := S.d; letI := S.e; (Join.isoMkFunctor S.F).hom.app (Join.left S.X) = 𝟙 _ ∧ (Join.isoMkFunctor S.F).hom.app (Join.right S.Y) = 𝟙 _
end JoinReassemblyComponentValues
section JoinIdentityCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoIdCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : Join C D
  Y : Join C D
  f : Join.Hom X Y
abbrev JFJoIdCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoIdCpVQData C
open Classical in
noncomputable abbrev JFJoIdCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoIdCpVQInputOf C) : Prop := letI := S.d; Join.comp (Join.id S.X) S.f = S.f
end JoinIdentityCompositionValues
section LaxFunctorLaxLeftUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.LaxTrans
structure JFLxFuLxLeUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.LaxTrans F G
  X : C
abbrev JFLxFuLxLeUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuLxLeUnCoVQData C
open Classical in
noncomputable abbrev JFLxFuLxLeUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuLxLeUnCoVQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.leftUnitor S.η).hom.as.app S.X = (λ_ (S.η.app S.X)).hom
end LaxFunctorLaxLeftUnitorComponents
section LaxFunctorOplaxLeftUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.OplaxTrans
structure JFLxFuOpxLeUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.OplaxTrans F G
  X : C
abbrev JFLxFuOpxLeUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuOpxLeUnCoVQData C
open Classical in
noncomputable abbrev JFLxFuOpxLeUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuOpxLeUnCoVQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.leftUnitor S.η).hom.as.app S.X = (λ_ (S.η.app S.X)).hom
end LaxFunctorOplaxLeftUnitorComponents
section LaxFunctorLaxRightUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.LaxTrans
structure JFLxFuLxRiUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.LaxTrans F G
  X : C
abbrev JFLxFuLxRiUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuLxRiUnCoVQData C
open Classical in
noncomputable abbrev JFLxFuLxRiUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuLxRiUnCoVQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.rightUnitor S.η).hom.as.app S.X = (ρ_ (S.η.app S.X)).hom
end LaxFunctorLaxRightUnitorComponents
section LaxFunctorOplaxRightUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.OplaxTrans
structure JFLxFuOpxRiUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.OplaxTrans F G
  X : C
abbrev JFLxFuOpxRiUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuOpxRiUnCoVQData C
open Classical in
noncomputable abbrev JFLxFuOpxRiUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuOpxRiUnCoVQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.rightUnitor S.η).hom.as.app S.X = (ρ_ (S.η.app S.X)).hom
end LaxFunctorOplaxRightUnitorComponents
section LaxFunctorLaxAssociatorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.LaxTrans
structure JFLxFuLxAsCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.LaxTrans F G
  X : C
  H : LaxFunctor C D
  I : LaxFunctor C D
  θ : Lax.LaxTrans G H
  ι : Lax.LaxTrans H I
abbrev JFLxFuLxAsCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuLxAsCoVQData C
open Classical in
noncomputable abbrev JFLxFuLxAsCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuLxAsCoVQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.associator S.η S.θ S.ι).hom.as.app S.X = (α_ (S.η.app S.X) (S.θ.app S.X) (S.ι.app S.X)).hom
end LaxFunctorLaxAssociatorComponents
section LaxFunctorOplaxAssociatorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.OplaxTrans
structure JFLxFuOpxAsCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.OplaxTrans F G
  X : C
  H : LaxFunctor C D
  I : LaxFunctor C D
  θ : Lax.OplaxTrans G H
  ι : Lax.OplaxTrans H I
abbrev JFLxFuOpxAsCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuOpxAsCoVQData C
open Classical in
noncomputable abbrev JFLxFuOpxAsCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuOpxAsCoVQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.associator S.η S.θ S.ι).hom.as.app S.X = (α_ (S.η.app S.X) (S.θ.app S.X) (S.ι.app S.X)).hom
end LaxFunctorOplaxAssociatorComponents
section LaxFunctorLaxModificationIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.LaxTrans
structure JFLxFuLxMiCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.LaxTrans F G
  X : C
  θ : Lax.LaxTrans F G
  e : ∀ a, η.app a ≅ θ.app a
  h : ∀ {a b} (f : a ⟶ b), (e a).hom ▷ G.map f ≫ θ.naturality f = η.naturality f ≫ F.map f ◁ (e b).hom
abbrev JFLxFuLxMiCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuLxMiCoVQData C
open Classical in
noncomputable abbrev JFLxFuLxMiCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuLxMiCoVQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.isoMk (η := S.η) (θ := S.θ) S.e (@S.h)).hom.as.app S.X = (S.e S.X).hom
end LaxFunctorLaxModificationIsoComponents
section LaxFunctorOplaxModificationIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Lax.OplaxTrans
structure JFLxFuOpxMiCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  η : Lax.OplaxTrans F G
  X : C
  θ : Lax.OplaxTrans F G
  e : ∀ a, η.app a ≅ θ.app a
  h : ∀ {a b} (f : a ⟶ b), F.map f ◁ (e b).hom ≫ θ.naturality f = η.naturality f ≫ (e a).hom ▷ G.map f
abbrev JFLxFuOpxMiCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFuOpxMiCoVQData C
open Classical in
noncomputable abbrev JFLxFuOpxMiCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFuOpxMiCoVQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.isoMk (η := S.η) (θ := S.θ) S.e (@S.h)).hom.as.app S.X = (S.e S.X).hom
end LaxFunctorOplaxModificationIsoComponents
section LaxFunctorIdentityCellValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxFnIdCeVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  X : C
abbrev JFLxFnIdCeVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxFnIdCeVQData C
open Classical in
noncomputable abbrev JFLxFnIdCeVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxFnIdCeVQInputOf C) : Prop := letI := S.d; S.F.mapId' (𝟙 S.X) rfl = S.F.mapId S.X
end LaxFunctorIdentityCellValues
section BundledLaxMonoidalIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBuLxMoIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [u : MonoidalCategory C]
  [v : MonoidalCategory D]
  F : LaxMonoidalFunctor C D
  G : LaxMonoidalFunctor C D
  i : F.toFunctor ≅ G.toFunctor
  [a : NatTrans.IsMonoidal i.hom]
abbrev JFBuLxMoIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBuLxMoIsoVQData C
open Classical in
noncomputable abbrev JFBuLxMoIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBuLxMoIsoVQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.v; letI := S.a; (LaxMonoidalFunctor.isoMk (F := S.F) (G := S.G) S.i).hom.hom = S.i.hom
end BundledLaxMonoidalIsomorphismValues
section BundledLaxBraidedIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBuLxBrIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [u : MonoidalCategory C]
  [v : MonoidalCategory D]
  [r : BraidedCategory C]
  [t : BraidedCategory D]
  F : LaxBraidedFunctor C D
  G : LaxBraidedFunctor C D
  i : F.toFunctor ≅ G.toFunctor
  [a : NatTrans.IsMonoidal i.hom]
abbrev JFBuLxBrIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBuLxBrIsoVQData C
open Classical in
noncomputable abbrev JFBuLxBrIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBuLxBrIsoVQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.v; letI := S.r; letI := S.t; letI := S.a; (LaxBraidedFunctor.isoMk (F := S.F) (G := S.G) S.i).hom.hom.hom = S.i.hom
end BundledLaxBraidedIsomorphismValues
section LinearHomTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiHoTrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  R : Type
  [r : Semiring R]
  [p : Preadditive C]
  [l : CategoryTheory.Linear R C]
  X : C
  Y : C
  W : C
  Z : C
  i : X ≅ Y
  j : W ≅ Z
  f : X ⟶ W
abbrev JFLiHoTrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiHoTrVaVQData C
open Classical in
noncomputable abbrev JFLiHoTrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiHoTrVaVQInputOf C) : Prop := letI := S.r; letI := S.p; letI := S.l; CategoryTheory.Linear.homCongr S.R S.i S.j S.f = (S.i.inv ≫ S.f) ≫ S.j.hom
end LinearHomTransportValues
section RightResolutionOppositeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiResOpReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  U : MorphismProperty C
  V : MorphismProperty D
  Φ : LocalizerMorphism U V
  X : D
  L : Φ.RightResolution X
abbrev JFRiResOpReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiResOpReVQData C
open Classical in
noncomputable abbrev JFRiResOpReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiResOpReVQInputOf C) : Prop := letI := S.d; LocalizerMorphism.LeftResolution.unop (Φ := S.Φ) (LocalizerMorphism.RightResolution.op S.L) = S.L
end RightResolutionOppositeRecovery
section LocalizationObjectEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocObEqVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
abbrev JFLocObEqVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocObEqVaVQData C
open Classical in
noncomputable abbrev JFLocObEqVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocObEqVaVQInputOf C) : Prop := Localization.Construction.objEquiv S.W S.X = S.W.Q.obj S.X
end LocalizationObjectEquivalenceValues
section LocalizationInvertedMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocInMaVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  h : W f
abbrev JFLocInMaVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocInMaVaVQData C
open Classical in
noncomputable abbrev JFLocInMaVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocInMaVaVQInputOf C) : Prop := (Localization.Construction.wIso S.f S.h).hom = S.W.Q.map S.f
end LocalizationInvertedMapValues
section LocalizationWhiskeringTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocWhTrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  F : W.Localization ⥤ D
abbrev JFLocWhTrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocWhTrVaVQData C
open Classical in
noncomputable abbrev JFLocWhTrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocWhTrVaVQInputOf C) : Prop := letI := S.d; let E := Localization.Construction.whiskeringLeftEquivalence S.W S.D; E.functor.map ((Localization.Construction.WhiskeringLeftEquivalence.unitIso S.W S.D).hom.app S.F) ≫ (Localization.Construction.WhiskeringLeftEquivalence.counitIso S.W S.D).hom.app (E.functor.obj S.F) = 𝟙 _
end LocalizationWhiskeringTriangleValues
section LocalizationNegativeFractionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocNeFrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  L : C ⥤ D
  [l : L.IsLocalization W]
  [a : Preadditive C]
  [h : W.HasLeftCalculusOfFractions]
  X : C
  Y : C
  f : W.LeftFraction X Y
abbrev JFLocNeFrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocNeFrVQData C
open Classical in
noncomputable abbrev JFLocNeFrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocNeFrVQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.a; letI := S.h; Localization.Preadditive.neg' S.W (S.f.map S.L (Localization.inverts S.L S.W)) = S.f.neg.map S.L (Localization.inverts S.L S.W)
end LocalizationNegativeFractionValues
section LocalizationTransportHomValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocTrHoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  L : C ⥤ D
  [l : L.IsLocalization W]
  X : C
  Y : C
  A : D
  B : D
  i : L.obj X ≅ A
  j : L.obj Y ≅ B
  f : A ⟶ B
abbrev JFLocTrHoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocTrHoVQData C
open Classical in
noncomputable abbrev JFLocTrHoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocTrHoVQInputOf C) : Prop := letI := S.d; letI := S.l; Localization.Preadditive.homEquiv S.i S.j S.f = S.i.hom ≫ S.f ≫ S.j.inv
end LocalizationTransportHomValues
section LocalizationRestrictionObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocReObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  L : C ⥤ D
  [l : L.IsLocalization W]
  F : D ⥤ E
abbrev JFLocReObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocReObVQData C
open Classical in
noncomputable abbrev JFLocReObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocReObVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.l; ((Localization.whiskeringLeftFunctor S.L S.W S.E).obj S.F).obj = S.L ⋙ S.F
end LocalizationRestrictionObjectValues
section RegularModuleUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRegMoUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : C
  [a : MonObj A]
abbrev JFRegMoUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRegMoUnVQData C
open Classical in
noncomputable abbrev JFRegMoUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRegMoUnVQInputOf C) : Prop := letI := S.m; letI := S.a; (CategoryTheory.Mod.forget (D := C) S.A).obj (CategoryTheory.Mod.regular S.A) = S.A
end RegularModuleUnderlyingValues
section TrivialModuleUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTriMoUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  M : Mon C
  X : C
abbrev JFTriMoUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTriMoUnVQData C
open Classical in
noncomputable abbrev JFTriMoUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTriMoUnVQInputOf C) : Prop := letI := S.m; (CategoryTheory.Mod.trivialAction S.M S.X).X = S.X
end TrivialModuleUnderlyingValues
section ComparisonForgetUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComFoUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  L : C ⥤ D
  R : D ⥤ C
  h : L ⊣ R
  X : D
abbrev JFComFoUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComFoUnVQData C
open Classical in
noncomputable abbrev JFComFoUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComFoUnVQInputOf C) : Prop := letI := S.d; (CategoryTheory.Monad.comparisonForget S.h).hom.app S.X = 𝟙 (S.R.obj S.X)
end ComparisonForgetUnderlyingValues
section MonadLimitConeVertexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMndLiCoVeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : CategoryTheory.Monad C
  F : D ⥤ CategoryTheory.Monad.Algebra T
  c : Cone (F ⋙ T.forget)
abbrev JFMndLiCoVeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMndLiCoVeVQData C
open Classical in
noncomputable abbrev JFMndLiCoVeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMndLiCoVeVQInputOf C) : Prop := letI := S.d; (CategoryTheory.Monad.ForgetCreatesLimits.newCone S.F S.c).pt = S.T.obj S.c.pt
end MonadLimitConeVertexValues
section OppositeTensorEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTeBiEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : MonoidalOpposite C
  Y : MonoidalOpposite C
abbrev JFOpTeBiEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTeBiEvVQData C
open Classical in
noncomputable abbrev JFOpTeBiEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTeBiEvVQInputOf C) : Prop := letI := S.m; (MonoidalOpposite.tensorIso (C := C)).hom.app (S.X, S.Y) = 𝟙 _
end OppositeTensorEvaluationValues
section OppositeTensorLeftEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTeLeEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : MonoidalOpposite C
  Y : MonoidalOpposite C
abbrev JFOpTeLeEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTeLeEvVQData C
open Classical in
noncomputable abbrev JFOpTeLeEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTeLeEvVQInputOf C) : Prop := letI := S.m; (MonoidalOpposite.tensorLeftIso S.X).hom.app S.Y = 𝟙 _
end OppositeTensorLeftEvaluationValues
section OppositeTensorRightEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTeRiEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : MonoidalOpposite C
  Y : MonoidalOpposite C
abbrev JFOpTeRiEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTeRiEvVQData C
open Classical in
noncomputable abbrev JFOpTeRiEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTeRiEvVQInputOf C) : Prop := letI := S.m; (MonoidalOpposite.tensorRightIso S.X).hom.app S.Y = 𝟙 _
end OppositeTensorRightEvaluationValues
section OppositeTensorLeftMopEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTeLeMoEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : MonoidalOpposite C
abbrev JFOpTeLeMoEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTeLeMoEvVQData C
open Classical in
noncomputable abbrev JFOpTeLeMoEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTeLeMoEvVQInputOf C) : Prop := letI := S.m; (MonoidalOpposite.tensorLeftMopIso S.X).hom.app S.Y = 𝟙 _
end OppositeTensorLeftMopEvaluationValues
section OppositeTensorRightMopEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTeRiMoEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : MonoidalOpposite C
abbrev JFOpTeRiMoEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTeRiMoEvVQData C
open Classical in
noncomputable abbrev JFOpTeRiMoEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTeRiMoEvVQInputOf C) : Prop := letI := S.m; (MonoidalOpposite.tensorRightMopIso S.X).hom.app S.Y = 𝟙 _
end OppositeTensorRightMopEvaluationValues
section OppositeTensorLeftUnmopEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTeLeUnEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : MonoidalOpposite C
  Y : C
abbrev JFOpTeLeUnEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTeLeUnEvVQData C
open Classical in
noncomputable abbrev JFOpTeLeUnEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTeLeUnEvVQInputOf C) : Prop := letI := S.m; (MonoidalOpposite.tensorLeftUnmopIso S.X).hom.app S.Y = 𝟙 _
end OppositeTensorLeftUnmopEvaluationValues
section OppositeTensorRightUnmopEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpTeRiUnEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : MonoidalOpposite C
  Y : C
abbrev JFOpTeRiUnEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpTeRiUnEvVQData C
open Classical in
noncomputable abbrev JFOpTeRiUnEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpTeRiUnEvVQInputOf C) : Prop := letI := S.m; (MonoidalOpposite.tensorRightUnmopIso S.X).hom.app S.Y = 𝟙 _
end OppositeTensorRightUnmopEvaluationValues
section MonoidSingletonCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoSiCounVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  M : Mon C
abbrev JFMoSiCounVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoSiCounVaVQData C
open Classical in
noncomputable abbrev JFMoSiCounVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoSiCounVaVQInputOf C) : Prop := letI := S.m; ((Mon.EquivLaxMonoidalFunctorPUnit.counitIso.{0} C).hom.app S.M).hom = 𝟙 S.M.X
end MonoidSingletonCounitValues
section MonSingletonUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoSiUnVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  F : LaxMonoidalFunctor (Discrete PUnit.{1}) C
abbrev JFMoSiUnVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoSiUnVaVQData C
open Classical in
noncomputable abbrev JFMoSiUnVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoSiUnVaVQInputOf C) : Prop := letI := S.m; ((Mon.EquivLaxMonoidalFunctorPUnit.unitIso.{0} C).hom.app S.F).hom.app (Discrete.mk PUnit.unit) = S.F.toFunctor.map (𝟙 _)
end MonSingletonUnitValues
section AddMonSingletonUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdMoSiUnVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  F : LaxMonoidalFunctor (Discrete PUnit.{1}) C
abbrev JFAdMoSiUnVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdMoSiUnVaVQData C
open Classical in
noncomputable abbrev JFAdMoSiUnVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdMoSiUnVaVQInputOf C) : Prop := letI := S.m; ((AddMon.EquivLaxMonoidalFunctorPUnit.addUnitIso.{0} C).hom.app S.F).hom.app (Discrete.mk PUnit.unit) = S.F.toFunctor.map (𝟙 _)
end AddMonSingletonUnitValues
section InternalMonoidLimitConeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIntMoLiCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  F : D ⥤ Mon C
  c : Cone (F ⋙ Mon.forget C)
  h : IsLimit c
abbrev JFIntMoLiCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIntMoLiCoVQData C
open Classical in
noncomputable abbrev JFIntMoLiCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIntMoLiCoVQInputOf C) : Prop := letI := S.d; letI := S.m; (Mon.forgetMapConeLimitConeIso S.F S.c S.h).hom.hom = 𝟙 S.c.pt
end InternalMonoidLimitConeValues
section RestrictedArrowConstructionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReArConVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  W : MorphismProperty C
  [w : W.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  h : P f
abbrev JFReArConVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReArConVQData C
open Classical in
noncomputable abbrev JFReArConVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReArConVQInputOf C) : Prop := letI := S.q; letI := S.w; (MorphismProperty.Arrow.mk (P := S.P) (Q := S.Q) (W := S.W) S.f S.h).hom = S.f
end RestrictedArrowConstructionValues
section RestrictedArrowIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReArIsoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  W : MorphismProperty C
  [w : W.IsMultiplicative]
  [a : Q.RespectsIso]
  [b : W.RespectsIso]
  X : P.Arrow Q W
  Y : P.Arrow Q W
  i : X.left ≅ Y.left
  j : X.right ≅ Y.right
  h : i.hom ≫ Y.hom = X.hom ≫ j.hom
abbrev JFReArIsoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReArIsoVaVQData C
open Classical in
noncomputable abbrev JFReArIsoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReArIsoVaVQInputOf C) : Prop := letI := S.q; letI := S.w; letI := S.a; letI := S.b; (MorphismProperty.Arrow.isoMk (A := S.X) (B := S.Y) S.i S.j S.h).hom.left = S.i.hom
end RestrictedArrowIsoValues
section RestrictedCommaIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCmIsoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [u : Q.RespectsIso]
  [v : W.RespectsIso]
  X : P.Comma L R Q W
  Y : P.Comma L R Q W
  i : X.toComma ≅ Y.toComma
abbrev JFReCmIsoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCmIsoVaVQData C
open Classical in
noncomputable abbrev JFReCmIsoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCmIsoVaVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; letI := S.u; letI := S.v; (MorphismProperty.Comma.isoFromComma (X := S.X) (Y := S.Y) S.i).hom.hom = S.i.hom
end RestrictedCommaIsoValues
section RestrictedCommaFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCmFuVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  F : D ⥤ CategoryTheory.Comma L R
  h : ∀ X, P (F.obj X).hom
  j : ∀ {X Y} (f : X ⟶ Y), Q (F.map f).left
  l : ∀ {X Y} (f : X ⟶ Y), W (F.map f).right
  X : D
abbrev JFReCmFuVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCmFuVaVQData C
open Classical in
noncomputable abbrev JFReCmFuVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCmFuVaVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.q; letI := S.w; ((MorphismProperty.Comma.lift (P := S.P) (Q := S.Q) (W := S.W) S.F S.h (@S.j) (@S.l)).obj S.X).toComma = S.F.obj S.X
end RestrictedCommaFunctorValues
section RestrictedCostructuredArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCoArVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  P : MorphismProperty D
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : D
  Y : C
  f : F.obj Y ⟶ X
  h : P f
abbrev JFReCoArVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCoArVaVQData C
open Classical in
noncomputable abbrev JFReCoArVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCoArVaVQInputOf C) : Prop := letI := S.d; letI := S.q; (MorphismProperty.CostructuredArrow.mk (P := S.P) (F := S.F) S.Q S.f S.h).hom = S.f
end RestrictedCostructuredArrowValues
section RestrictedCostructuredArrowIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCoArIsoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  P : MorphismProperty D
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : D
  U : P.CostructuredArrow Q F X
  V : P.CostructuredArrow Q F X
  i : U.left ≅ V.left
  h : Q i.hom
  g : Q i.inv
  t : F.map i.hom ≫ V.hom = U.hom
abbrev JFReCoArIsoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCoArIsoVaVQData C
open Classical in
noncomputable abbrev JFReCoArIsoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCoArIsoVaVQInputOf C) : Prop := letI := S.d; letI := S.q; (MorphismProperty.CostructuredArrow.isoMk (A := S.U) (B := S.V) S.i S.h S.g S.t).hom.left = S.i.hom
end RestrictedCostructuredArrowIsoValues
section RestrictedSlicePropertyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReSlPrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  U : MorphismProperty C
  V : MorphismProperty C
  [v : V.IsMultiplicative]
  h : P ≤ U
  g : Q ≤ V
  X : C
  Y : P.Over Q X
abbrev JFReSlPrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReSlPrVaVQData C
open Classical in
noncomputable abbrev JFReSlPrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReSlPrVaVQInputOf C) : Prop := letI := S.q; letI := S.v; ((MorphismProperty.Over.changeProp S.X S.h S.g).obj S.Y).hom = S.Y.hom
end RestrictedSlicePropertyValues
section LeftFractionCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeFrCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  [h : W.HasLeftCalculusOfFractions]
  Z : C
  f : W.LeftFraction X Y
  g : W.LeftFraction Y Z
  t : W.LeftFraction f.Y' g.Y'
  w : g.f ≫ t.s = f.s ≫ t.f
abbrev JFLeFrCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeFrCoVaVQData C
open Classical in
noncomputable abbrev JFLeFrCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeFrCoVaVQInputOf C) : Prop := letI := S.h; S.f.comp S.g = MorphismProperty.LeftFraction.Localization.Hom.mk (S.f.comp₀ S.g S.t)
end LeftFractionCompositionValues
section FractionSideChangeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrSiChVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  [h : W.HasRightCalculusOfFractions]
  f : W.LeftFraction X Y
abbrev JFFrSiChVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrSiChVaVQData C
open Classical in
noncomputable abbrev JFFrSiChVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrSiChVaVQInputOf C) : Prop := letI := S.h; S.f.rightFraction.s ≫ S.f.f = S.f.rightFraction.f ≫ S.f.s
end FractionSideChangeValues
section FractionLocalizationIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrLocIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  [h : W.HasLeftCalculusOfFractions]
  f : X ⟶ Y
  w : W f
abbrev JFFrLocIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrLocIsoVQData C
open Classical in
noncomputable abbrev JFFrLocIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrLocIsoVQInputOf C) : Prop := letI := S.h; (MorphismProperty.LeftFraction.Localization.Qiso S.f S.w).hom = (MorphismProperty.LeftFraction.Localization.Q S.W).map S.f
end FractionLocalizationIsoValues
section FractionClassMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrClMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  X : C
  Y : C
  [h : W.HasLeftCalculusOfFractions]
  F : C ⥤ D
  i : W.IsInvertedBy F
  f : W.LeftFraction X Y
abbrev JFFrClMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrClMaVQData C
open Classical in
noncomputable abbrev JFFrClMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrClMaVQInputOf C) : Prop := letI := S.d; letI := S.h; MorphismProperty.LeftFraction.Localization.Hom.map (MorphismProperty.LeftFraction.Localization.Hom.mk S.f) S.F S.i = S.f.map S.F S.i
end FractionClassMapValues
section OverMapEqualityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlMaEqVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [a : P.IsStableUnderComposition]
  [r : Q.RespectsIso]
  g : X ⟶ Y
  h : f = g
  t : P f
  U : P.Over Q X
abbrev JFSlMaEqVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlMaEqVaVQData C
open Classical in
noncomputable abbrev JFSlMaEqVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlMaEqVaVQInputOf C) : Prop := letI := S.q; letI := S.a; letI := S.r; ((MorphismProperty.Over.mapCongr S.Q S.h S.t).hom.app S.U).left = 𝟙 _
end OverMapEqualityValues
section UnderMapEqualityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsMaEqVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [a : P.IsStableUnderComposition]
  [r : Q.RespectsIso]
  g : X ⟶ Y
  h : f = g
  t : P f
  U : P.Under Q Y
abbrev JFCsMaEqVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsMaEqVaVQData C
open Classical in
noncomputable abbrev JFCsMaEqVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsMaEqVaVQInputOf C) : Prop := letI := S.q; letI := S.a; letI := S.r; ((MorphismProperty.Under.mapCongr S.Q S.h S.t).hom.app S.U).right = 𝟙 _
end UnderMapEqualityValues
section OverBaseChangeForgetValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlBaChFoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [a : HasPullbacks C]
  [r : P.IsStableUnderBaseChangeAlong f]
  [v : Q.IsStableUnderBaseChange]
  U : P.Over Q Y
abbrev JFSlBaChFoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlBaChFoVQData C
open Classical in
noncomputable abbrev JFSlBaChFoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlBaChFoVQInputOf C) : Prop := letI := S.q; letI := S.a; letI := S.r; letI := S.v; (MorphismProperty.Over.pullbackCompForgetIso (P := S.P) (Q := S.Q) S.f).hom.app S.U = 𝟙 _
end OverBaseChangeForgetValues
section UnderBaseChangeForgetValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsBaChFoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [a : HasPushouts C]
  [r : P.IsStableUnderCobaseChangeAlong f]
  [v : Q.IsStableUnderCobaseChange]
  U : P.Under Q X
abbrev JFCsBaChFoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsBaChFoVQData C
open Classical in
noncomputable abbrev JFCsBaChFoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsBaChFoVQInputOf C) : Prop := letI := S.q; letI := S.a; letI := S.r; letI := S.v; (MorphismProperty.Under.pushoutCompForgetIso (P := S.P) (Q := S.Q) S.f).hom.app S.U = 𝟙 _
end UnderBaseChangeForgetValues
section OverBaseChangeEqualityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlBaChEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [a : HasPullbacks C]
  [r : P.IsStableUnderBaseChangeAlong f]
  [v : Q.IsStableUnderBaseChange]
  [i : Q.RespectsIso]
  g : X ⟶ Y
  h : f = g
  U : P.Over Q Y
abbrev JFSlBaChEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlBaChEqVQData C
open Classical in
noncomputable abbrev JFSlBaChEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlBaChEqVQInputOf C) : Prop := letI := S.q; letI := S.a; letI := S.r; letI := S.v; letI := S.i; let u := ((MorphismProperty.Over.pullbackCongr (P := S.P) (Q := S.Q) S.h).hom.app S.U).left; u ≫ pullback.fst S.U.hom S.g = pullback.fst S.U.hom S.f
end OverBaseChangeEqualityValues
section UnderBaseChangeEqualityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsBaChEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [a : HasPushouts C]
  [r : P.IsStableUnderCobaseChangeAlong f]
  [v : Q.IsStableUnderCobaseChange]
  [i : Q.RespectsIso]
  g : X ⟶ Y
  h : f = g
  U : P.Under Q X
abbrev JFCsBaChEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsBaChEqVQData C
open Classical in
noncomputable abbrev JFCsBaChEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsBaChEqVQInputOf C) : Prop := letI := S.q; letI := S.a; letI := S.r; letI := S.v; letI := S.i; let u := ((MorphismProperty.Under.pushoutCongr (P := S.P) (Q := S.Q) S.h).hom.app S.U).right; pushout.inl S.U.hom S.f ≫ u = pushout.inl S.U.hom S.g
end UnderBaseChangeEqualityValues
section OplaxFunctorLaxLeftUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.LaxTrans
structure JFOpxFuLxLeUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.LaxTrans F G
  X : C
abbrev JFOpxFuLxLeUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuLxLeUnCoVQData C
open Classical in
noncomputable abbrev JFOpxFuLxLeUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuLxLeUnCoVQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.leftUnitor S.η).hom.as.app S.X = (λ_ (S.η.app S.X)).hom
end OplaxFunctorLaxLeftUnitorComponents
section OplaxFunctorOplaxLeftUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.OplaxTrans
structure JFOpxFuOpxLeUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.OplaxTrans F G
  X : C
abbrev JFOpxFuOpxLeUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuOpxLeUnCoVQData C
open Classical in
noncomputable abbrev JFOpxFuOpxLeUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuOpxLeUnCoVQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.leftUnitor S.η).hom.as.app S.X = (λ_ (S.η.app S.X)).hom
end OplaxFunctorOplaxLeftUnitorComponents
section OplaxFunctorLaxRightUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.LaxTrans
structure JFOpxFuLxRiUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.LaxTrans F G
  X : C
abbrev JFOpxFuLxRiUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuLxRiUnCoVQData C
open Classical in
noncomputable abbrev JFOpxFuLxRiUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuLxRiUnCoVQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.rightUnitor S.η).hom.as.app S.X = (ρ_ (S.η.app S.X)).hom
end OplaxFunctorLaxRightUnitorComponents
section OplaxFunctorOplaxRightUnitorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.OplaxTrans
structure JFOpxFuOpxRiUnCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.OplaxTrans F G
  X : C
abbrev JFOpxFuOpxRiUnCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuOpxRiUnCoVQData C
open Classical in
noncomputable abbrev JFOpxFuOpxRiUnCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuOpxRiUnCoVQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.rightUnitor S.η).hom.as.app S.X = (ρ_ (S.η.app S.X)).hom
end OplaxFunctorOplaxRightUnitorComponents
section OplaxFunctorLaxAssociatorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.LaxTrans
structure JFOpxFuLxAsCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.LaxTrans F G
  X : C
  H : OplaxFunctor C D
  I : OplaxFunctor C D
  θ : Oplax.LaxTrans G H
  ι : Oplax.LaxTrans H I
abbrev JFOpxFuLxAsCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuLxAsCoVQData C
open Classical in
noncomputable abbrev JFOpxFuLxAsCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuLxAsCoVQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.associator S.η S.θ S.ι).hom.as.app S.X = (α_ (S.η.app S.X) (S.θ.app S.X) (S.ι.app S.X)).hom
end OplaxFunctorLaxAssociatorComponents
section OplaxFunctorOplaxAssociatorComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.OplaxTrans
structure JFOpxFuOpxAsCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.OplaxTrans F G
  X : C
  H : OplaxFunctor C D
  I : OplaxFunctor C D
  θ : Oplax.OplaxTrans G H
  ι : Oplax.OplaxTrans H I
abbrev JFOpxFuOpxAsCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuOpxAsCoVQData C
open Classical in
noncomputable abbrev JFOpxFuOpxAsCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuOpxAsCoVQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.associator S.η S.θ S.ι).hom.as.app S.X = (α_ (S.η.app S.X) (S.θ.app S.X) (S.ι.app S.X)).hom
end OplaxFunctorOplaxAssociatorComponents
section OplaxFunctorLaxModificationIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.LaxTrans
structure JFOpxFuLxMiCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.LaxTrans F G
  X : C
  θ : Oplax.LaxTrans F G
  e : ∀ a, η.app a ≅ θ.app a
  h : ∀ {a b} (f : a ⟶ b), (e a).hom ▷ G.map f ≫ θ.naturality f = η.naturality f ≫ F.map f ◁ (e b).hom
abbrev JFOpxFuLxMiCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuLxMiCoVQData C
open Classical in
noncomputable abbrev JFOpxFuLxMiCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuLxMiCoVQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.isoMk (η := S.η) (θ := S.θ) S.e (@S.h)).hom.as.app S.X = (S.e S.X).hom
end OplaxFunctorLaxModificationIsoComponents
section OplaxFunctorOplaxModificationIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.OplaxTrans
structure JFOpxFuOpxMiCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.OplaxTrans F G
  X : C
  θ : Oplax.OplaxTrans F G
  e : ∀ a, η.app a ≅ θ.app a
  h : ∀ {a b} (f : a ⟶ b), F.map f ◁ (e b).hom ≫ θ.naturality f = η.naturality f ≫ (e a).hom ▷ G.map f
abbrev JFOpxFuOpxMiCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxFuOpxMiCoVQData C
open Classical in
noncomputable abbrev JFOpxFuOpxMiCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxFuOpxMiCoVQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.isoMk (η := S.η) (θ := S.θ) S.e (@S.h)).hom.as.app S.X = (S.e S.X).hom
end OplaxFunctorOplaxModificationIsoComponents
section OplaxStrongModificationIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.StrongTrans
structure JFOpxStMiCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.StrongTrans F G
  θ : Oplax.StrongTrans F G
  X : C
  e : ∀ a, η.app a ≅ θ.app a
  h : ∀ {a b} (f : a ⟶ b), F.map f ◁ (e b).hom ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ (e a).hom ▷ G.map f
abbrev JFOpxStMiCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxStMiCoVQData C
open Classical in
noncomputable abbrev JFOpxStMiCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxStMiCoVQInputOf C) : Prop := letI := S.d; (Oplax.StrongTrans.isoMk (η := S.η) (θ := S.θ) S.e (@S.h)).hom.as.app S.X = (S.e S.X).hom
end OplaxStrongModificationIsoComponents
section OplaxStrongModificationRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Oplax.StrongTrans
structure JFOpxStMiReVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  η : Oplax.StrongTrans F G
  θ : Oplax.StrongTrans F G
  Γ : Oplax.StrongTrans.Modification η θ
abbrev JFOpxStMiReVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpxStMiReVQData C
open Classical in
noncomputable abbrev JFOpxStMiReVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpxStMiReVQInputOf C) : Prop := letI := S.d; Oplax.StrongTrans.Modification.mkOfOplax (η := S.η) (θ := S.θ) (Oplax.StrongTrans.Modification.toOplax S.Γ) = S.Γ ∧ (Oplax.StrongTrans.Modification.equivOplax (η := S.η) (θ := S.θ)).symm S.Γ = Oplax.StrongTrans.Modification.toOplax S.Γ
end OplaxStrongModificationRecovery
section OpSequenceTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpSeqTrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ℕᵒᵖ ⥤ C
  G : ℕᵒᵖ ⥤ C
  a : ∀ i : ℕ, F.obj (op i) ⟶ G.obj (op i)
  h : ∀ i : ℕ, F.map (homOfLE (i.le_add_right 1)).op ≫ a i = a (i + 1) ≫ G.map (homOfLE (i.le_add_right 1)).op
  n : ℕ
abbrev JFOpSeqTrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSeqTrVaVQData C
open Classical in
noncomputable abbrev JFOpSeqTrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSeqTrVaVQInputOf C) : Prop := (NatTrans.ofOpSequence (F := S.F) (G := S.G) S.a S.h).app (op S.n) = S.a S.n
end OpSequenceTransformationValues
section RemovedLeftOppositeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRemLeOpVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Dᵒᵖ
  G : C ⥤ Dᵒᵖ
  α : F.leftOp ⟶ G.leftOp
  X : C
abbrev JFRemLeOpVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRemLeOpVaVQData C
open Classical in
noncomputable abbrev JFRemLeOpVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRemLeOpVaVQInputOf C) : Prop := letI := S.d; (NatTrans.removeLeftOp (F := S.F) (G := S.G) S.α).app S.X = (S.α.app (op S.X)).op
end RemovedLeftOppositeValues
section SummedTransformationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSumTrCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  H : A ⥤ B
  I : A ⥤ B
  α : F ⟶ G
  β : H ⟶ I
  X : C
  Y : A
abbrev JFSumTrCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSumTrCoVaVQData C
open Classical in
noncomputable abbrev JFSumTrCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSumTrCoVaVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; (NatTrans.sum S.α S.β).app (Sum.inl S.X) = (CategoryTheory.Sum.inl_ S.D S.B).map (S.α.app S.X) ∧ (NatTrans.sum S.α S.β).app (Sum.inr S.Y) = (CategoryTheory.Sum.inr_ S.D S.B).map (S.β.app S.Y)
end SummedTransformationComponentValues
section StructuredLimitProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrLiPrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ObjectProperty C
  X : C
  t : P.LimitOfShape D X
  i : D
abbrev JFStrLiPrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrLiPrVaVQData C
open Classical in
noncomputable abbrev JFStrLiPrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrLiPrVaVQInputOf C) : Prop := letI := S.d; (S.t.toStructuredArrow.obj S.i).hom = S.t.π.app S.i
end StructuredLimitProjectionValues
section FullSubcategoryPreimageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuSuPrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : P.FullSubcategory
  Y : P.FullSubcategory
  f : X.obj ⟶ Y.obj
abbrev JFFuSuPrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuSuPrVaVQData C
open Classical in
noncomputable abbrev JFFuSuPrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuSuPrVaVQInputOf C) : Prop := (S.P.fullyFaithfulι.preimage (X := S.X) (Y := S.Y) S.f).hom = S.f
end FullSubcategoryPreimageValues
section SliceTerminalFactorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlTeFaVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Over X
  T : C
  h : IsTerminal T
abbrev JFSlTeFaVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlTeFaVaVQData C
open Classical in
noncomputable abbrev JFSlTeFaVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlTeFaVaVQInputOf C) : Prop := (Over.forgetMapTerminal S.X S.h).hom.app S.Y = 𝟙 S.Y.left
end SliceTerminalFactorValues
section SliceFunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlFuArVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  U : Over X
abbrev JFSlFuArVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlFuArVaVQData C
open Classical in
noncomputable abbrev JFSlFuArVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlFuArVaVQInputOf C) : Prop := (((Over.mapFunctor C).map S.f).toFunctor.obj S.U).hom = S.U.hom ≫ S.f
end SliceFunctorArrowValues
section PathNaturalIsoComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaNaIsoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [q : Quiver.{0} V]
  F : Paths V ⥤ C
  G : Paths V ⥤ C
  e : ∀ x : V, F.obj x ≅ G.obj x
  h : ∀ {x y : V} (f : x ⟶ y), F.map (Quiver.Hom.toPath f) ≫ (e y).hom = (e x).hom ≫ G.map (Quiver.Hom.toPath f)
  X : V
abbrev JFPaNaIsoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaNaIsoCoVQData C
open Classical in
noncomputable abbrev JFPaNaIsoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaNaIsoCoVQInputOf C) : Prop := letI := S.q; (Paths.liftNatIso (F := S.F) (G := S.G) S.e (@S.h)).hom.app S.X = (S.e S.X).hom
end PathNaturalIsoComponentValues

section
structure JBCirclePeriodOf where
  T : ℝ
  h : T ≠ 0
  x : ℝ
  y : ℝ
noncomputable abbrev JBCirclePeriodPointOf (z : JBCirclePeriodOf) : ℂ :=
  ↑(AddCircle.homeomorphCircle z.h z.x)
noncomputable abbrev JBCirclePeriodCharacterOf (z : JBCirclePeriodOf) : ℂ :=
  ↑(AddCircle.toCircle_addChar (z.x : AddCircle z.T))
noncomputable abbrev JBCirclePeriodUnitOf (z : JBCirclePeriodOf) : Prop :=
  AddCircle.homeomorphCircle' z.x = Circle.exp z.x
noncomputable abbrev JBCirclePeriodMulOf (z : JBCirclePeriodOf) : Prop :=
  AddCircle.toCircle_addChar ((z.x : AddCircle z.T) + (z.y : AddCircle z.T)) = AddCircle.toCircle_addChar (z.x : AddCircle z.T) * AddCircle.toCircle_addChar (z.y : AddCircle z.T)
noncomputable abbrev JBCirclePeriodNormOf (z : JBCirclePeriodOf) : Prop :=
  ‖(AddCircle.toCircle_addChar (z.x : AddCircle z.T) : ℂ)‖ = 1
noncomputable abbrev JBCirclePeriodInverseOf (z : JBCirclePeriodOf) : Prop :=
  (AddCircle.homeomorphCircle z.h).symm (AddCircle.toCircle_addChar (z.x : AddCircle z.T)) = (z.x : AddCircle z.T)

end
section
structure JBUnitizedComplexOf where
  x : WithLp 1 (Unitization ℝ ℂ)
noncomputable abbrev JBUnitizedComplexScalarOf (z : JBUnitizedComplexOf) : ℝ :=
  (Unitization.splitMul ℝ ℂ (WithLp.ofLp z.x)).1
noncomputable abbrev JBUnitizedComplexBaseOf (z : JBUnitizedComplexOf) : ℝ :=
  (WithLp.ofLp z.x).fst
noncomputable abbrev JBUnitizedComplexProductOf (z : JBUnitizedComplexOf) : Prop :=
  Unitization.uniformEquivProd (WithLp.ofLp z.x) = ((WithLp.ofLp z.x).fst, (WithLp.ofLp z.x).snd)
noncomputable abbrev JBUnitizedComplexUniformOf (z : JBUnitizedComplexOf) : Prop :=
  WithLp.unitization_addEquiv_prod ℝ ℂ z.x = WithLp.uniformEquiv_unitization_addEquiv_prod ℝ ℂ z.x
noncomputable abbrev JBUnitizedComplexForgetOf (z : JBUnitizedComplexOf) : Prop :=
  WithLp.unitizationAlgEquiv (𝕜 := ℝ) (A := ℂ) ℝ z.x = WithLp.ofLp z.x
noncomputable abbrev JBUnitizedComplexSumOf (z : JBUnitizedComplexOf) : Prop :=
  ‖z.x‖ = ‖(WithLp.ofLp z.x).fst‖ + ‖(WithLp.ofLp z.x).snd‖

end
section
structure JBNormCompletionProbeOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  F : Type
  [ng : NormedAddCommGroup F]
  [ns : NormedSpace ℝ F]
  [cs : CompleteSpace F]
  f : E →ₗᵢ[ℝ] F
  g : NormedAddGroupHom E ℝ
  h : NormedAddGroupHom E ℝ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBNormCompletionProbeExtensionOf (z : JBNormCompletionProbeOf E) : ℝ :=
  z.g.extension (NormedAddCommGroup.toCompl z.x)
noncomputable abbrev JBNormCompletionProbeValueOf (z : JBNormCompletionProbeOf E) : ℝ :=
  z.g z.x
noncomputable abbrev JBNormCompletionProbeSumOf (z : JBNormCompletionProbeOf E) : Prop :=
  normedAddGroupHomCompletionHom (z.g + z.h) = z.g.completion + z.h.completion
noncomputable abbrev JBNormCompletionProbeNormOf (z : JBNormCompletionProbeOf E) : Prop :=
  ‖z.g.completion‖ = ‖z.g‖
noncomputable abbrev JBNormCompletionProbeLinearOf (z : JBNormCompletionProbeOf E) : Prop :=
  let _ := z.ng
  let _ := z.ns
  let _ := z.cs
  z.f.fromCompletion (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) z.x) = z.f z.x
noncomputable abbrev JBNormCompletionProbeCompleteOf (z : JBNormCompletionProbeOf E) : Prop :=
  let _ := z.ng
  let _ := z.ns
  let _ := z.cs
  z.f.completion (UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) z.x) = UniformSpace.Completion.toComplₗᵢ (𝕜 := ℝ) (z.f z.x)

end
section
open scoped ENNReal
structure JBGrowthLatticeOf where
  u : ℕ → ℝ≥0∞
  v : ℕ → ℝ≥0∞
  a : ℕ → EReal
  b : ℕ → EReal
noncomputable abbrev JBGrowthLatticeExpGrowthValueOf (z : JBGrowthLatticeOf) : ℝ≥0∞ :=
  EReal.exp (ExpGrowth.expGrowthInfTopHom z.u)
noncomputable abbrev JBGrowthLatticeExpGrowthBaseOf (z : JBGrowthLatticeOf) : ℝ≥0∞ :=
  EReal.exp (ExpGrowth.expGrowthInf z.u)
noncomputable abbrev JBGrowthLatticeExpGrowthMinOf (z : JBGrowthLatticeOf) : Prop :=
  ExpGrowth.expGrowthInfTopHom (z.u ⊓ z.v) = ExpGrowth.expGrowthInfTopHom z.u ⊓ ExpGrowth.expGrowthInfTopHom z.v
noncomputable abbrev JBGrowthLatticeExpGrowthMaxOf (z : JBGrowthLatticeOf) : Prop :=
  ExpGrowth.expGrowthSupBotHom (z.u ⊔ z.v) = ExpGrowth.expGrowthSupBotHom z.u ⊔ ExpGrowth.expGrowthSupBotHom z.v
noncomputable abbrev JBGrowthLatticeLinearGrowthValueOf (z : JBGrowthLatticeOf) : ℝ≥0∞ :=
  EReal.exp (LinearGrowth.linearGrowthInfTopHom z.a)
noncomputable abbrev JBGrowthLatticeLinearGrowthBaseOf (z : JBGrowthLatticeOf) : ℝ≥0∞ :=
  EReal.exp (LinearGrowth.linearGrowthInf z.a)
noncomputable abbrev JBGrowthLatticeLinearGrowthMinOf (z : JBGrowthLatticeOf) : Prop :=
  LinearGrowth.linearGrowthInfTopHom (z.a ⊓ z.b) = LinearGrowth.linearGrowthInfTopHom z.a ⊓ LinearGrowth.linearGrowthInfTopHom z.b
noncomputable abbrev JBGrowthLatticeLinearGrowthMaxOf (z : JBGrowthLatticeOf) : Prop :=
  LinearGrowth.linearGrowthSupBotHom (z.a ⊔ z.b) = LinearGrowth.linearGrowthSupBotHom z.a ⊔ LinearGrowth.linearGrowthSupBotHom z.b

end
section
structure JBSchauderRankSampleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  D : SchauderBasis.RankOneDecomposition ℝ E
  n : ℕ
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSchauderRankSampleCoefficientOf (z : JBSchauderRankSampleOf E) : ℝ :=
  z.D.basis.coord z.n z.x
noncomputable abbrev JBSchauderRankSampleBaseOf (z : JBSchauderRankSampleOf E) : ℝ :=
  z.D.basisCoeff z.n z.x
noncomputable abbrev JBSchauderRankSampleTermOf (z : JBSchauderRankSampleOf E) : Prop :=
  z.D.basisCoeff z.n z.x • z.D.e z.n = (SchauderBasis.succSub z.D.P z.n) z.x
noncomputable abbrev JBSchauderRankSampleInitialOf (z : JBSchauderRankSampleOf E) : Prop :=
  GeneralSchauderBasis.proj z.D.basis (Finset.range z.n) = z.D.P z.n
noncomputable abbrev JBSchauderRankSampleProjectOf (z : JBSchauderRankSampleOf E) : Prop :=
  z.D.basis.proj = z.D.P
noncomputable abbrev JBSchauderRankSampleIdempotentOf (z : JBSchauderRankSampleOf E) : Prop :=
  z.D.basis.proj z.n (z.D.basis.proj z.n z.x) = z.D.basis.proj z.n z.x

end
section
structure JBGraphSimplexPairOf where
  V : Type
  [dec : DecidableEq V]
  G : SimpleGraph V
  v : V
  e : Sym2 V
  he : e ∈ G.edgeSet
noncomputable abbrev JBGraphSimplexPairSizeOf (z : JBGraphSimplexPairOf) : ℝ :=
  let _ := z.dec
  (z.e.toFinset.card : ℝ)
noncomputable abbrev JBGraphSimplexPairTwoOf (z : JBGraphSimplexPairOf) : ℝ :=
  (z.e.toMultiset.card : ℝ)
noncomputable abbrev JBGraphSimplexPairVertexOf (z : JBGraphSimplexPairOf) : Prop :=
  let _ := z.dec
  {z.v} ∈ (Geometry.AbstractSimplicialComplex.ofSimpleGraph z.G).faces
noncomputable abbrev JBGraphSimplexPairEdgeOf (z : JBGraphSimplexPairOf) : Prop :=
  let _ := z.dec
  z.e.toFinset ∈ (Geometry.AbstractSimplicialComplex.ofSimpleGraph z.G).faces
noncomputable abbrev JBGraphSimplexPairRealizeOf (z : JBGraphSimplexPairOf) : Prop :=
  let _ := z.dec
  (Geometry.SimplicialComplex.ofSimpleGraph (𝕜 := ℝ) z.G) = Geometry.SimplicialComplex.onFinsupp (Geometry.AbstractSimplicialComplex.ofSimpleGraph z.G).toPreAbstractSimplicialComplex
noncomputable abbrev JBGraphSimplexPairFacetOf (z : JBGraphSimplexPairOf) : Prop :=
  let _ := z.dec
  (Geometry.SimplicialComplex.ofSimpleGraph (𝕜 := ℝ) z.G).facets ⊆ (Geometry.SimplicialComplex.ofSimpleGraph (𝕜 := ℝ) z.G).faces

end
section
open scoped NNReal
structure JBPicardIterationDataOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [cs : CompleteSpace E]
  l : ℝ
  b : ℝ
  t : Set.Icc l b
  s : Set.Icc l b
  f : ℝ → E → E
  a : ℝ≥0
  r : ℝ≥0
  L : ℝ≥0
  K : ℝ≥0
  c : E
  x : E
  hf : IsPicardLindelof f t c a r L K
  hx : x ∈ Metric.closedBall c r
  u : ODE.FunSpace t c r L
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPicardIterationDataProjectedOf (z : JBPicardIterationDataOf E) : E :=
  z.u.compProj z.s
noncomputable abbrev JBPicardIterationDataContinuousOf (z : JBPicardIterationDataOf E) : E :=
  z.u.toContinuousMap z.s
noncomputable abbrev JBPicardIterationDataExtendOf (z : JBPicardIterationDataOf E) : Prop :=
  Continuous z.u.compProj
noncomputable abbrev JBPicardIterationDataIntegralOf (z : JBPicardIterationDataOf E) : Prop :=
  IntervalIntegrable (fun t => z.f t (z.u.compProj t)) MeasureTheory.volume z.t z.s
noncomputable abbrev JBPicardIterationDataInitialOf (z : JBPicardIterationDataOf E) : Prop :=
  (ODE.FunSpace.next z.hf z.hx z.u) z.t = z.x
noncomputable abbrev JBPicardIterationDataBoundOf (z : JBPicardIterationDataOf E) : Prop :=
  LipschitzWith z.L (ODE.FunSpace.next z.hf z.hx z.u).toFun

end
section
structure JBSmoothDiracDataOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : TopologicalSpace.Opens E
  x : E
  hx : x ∈ U
  v : E
  f : TestFunction U ℝ ⊤
  A : ℝ →L[ℝ] ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSmoothDiracDataPointOf (z : JBSmoothDiracDataOf E) : ℝ :=
  (Distribution.delta z.x : Distribution z.U ℝ ⊤) z.f
noncomputable abbrev JBSmoothDiracDataValueOf (z : JBSmoothDiracDataOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBSmoothDiracDataMapOf (z : JBSmoothDiracDataOf E) : Prop :=
  Distribution.mapCLM z.A (Distribution.delta z.x : Distribution z.U ℝ ⊤) z.f = z.A (z.f z.x)
noncomputable abbrev JBSmoothDiracDataDerivativeOf (z : JBSmoothDiracDataOf E) : Prop :=
  (Distribution.lineDerivCLM z.v (Distribution.delta z.x : Distribution z.U ℝ ⊤) : Distribution z.U ℝ ⊤) z.f = -(TestFunction.lineDerivCLM ℝ z.v z.f : TestFunction z.U ℝ ⊤) z.x
noncomputable abbrev JBSmoothDiracDataMappedOf (z : JBSmoothDiracDataOf E) : Prop :=
  Distribution.mapCLM z.A (Distribution.lineDerivCLM z.v (Distribution.delta z.x : Distribution z.U ℝ ⊤) : Distribution z.U ℝ ⊤) z.f = z.A (-(TestFunction.lineDerivCLM ℝ z.v z.f : TestFunction z.U ℝ ⊤) z.x)

end
section
structure JBGeometricFaceInputOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [dec : DecidableEq E]
  K : PreAbstractSimplicialComplex E
  h : AffineIndependent ℝ (Subtype.val : (⋃ s ∈ K.faces, (s : Set E)) → E)
  F : Set (Finset E)
  ind : ∀ s ∈ F, AffineIndependent ℝ ((↑) : s → E)
  lower : IsLowerSet F
  inter : ∀ᵉ (s ∈ F) (t ∈ F), convexHull ℝ ↑s ∩ convexHull ℝ ↑t ⊆ convexHull ℝ (s ∩ t : Set E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBGeometricFaceInputVerticesOf (z : JBGeometricFaceInputOf E) : Set E :=
  let _ := z.dec
  (Geometry.SimplicialComplex.ofAffineIndependent z.K z.h).vertices
noncomputable abbrev JBGeometricFaceInputUnionOf (z : JBGeometricFaceInputOf E) : Set E :=
  ⋃ s ∈ z.K.faces, (s : Set E)
noncomputable abbrev JBGeometricFaceInputKeepOf (z : JBGeometricFaceInputOf E) : Prop :=
  let _ := z.dec
  (Geometry.SimplicialComplex.ofAffineIndependent z.K z.h).faces = z.K.faces
noncomputable abbrev JBGeometricFaceInputEraseOf (z : JBGeometricFaceInputOf E) : Prop :=
  let _ := z.dec
  (Geometry.SimplicialComplex.ofErase z.F z.ind z.lower z.inter).faces = z.F \ {∅}
noncomputable abbrev JBGeometricFaceInputEmptyOf (z : JBGeometricFaceInputOf E) : Prop :=
  let _ := z.dec
  ∅ ∉ (Geometry.SimplicialComplex.ofErase z.F z.ind z.lower z.inter).faces
noncomputable abbrev JBGeometricFaceInputSubOf (z : JBGeometricFaceInputOf E) : Prop :=
  let _ := z.dec
  ((Geometry.SimplicialComplex.ofErase z.F z.ind z.lower z.inter).ofSubcomplex ∅ (Set.empty_subset _) (by intro a b _ h; exact h)).faces = ∅

end
section
structure JBRingNormProjectionsOf (R : Type) [Ring R] where
  p : RingNorm R
  q : MulRingNorm R
  x : R
  y : R
variable {R : Type} [Ring R]
noncomputable abbrev JBRingNormProjectionsAddOf (z : JBRingNormProjectionsOf R) : ℝ :=
  z.p.toAddGroupNorm z.x
noncomputable abbrev JBRingNormProjectionsBaseOf (z : JBRingNormProjectionsOf R) : ℝ :=
  z.p z.x
noncomputable abbrev JBRingNormProjectionsTriangleOf (z : JBRingNormProjectionsOf R) : Prop :=
  z.p.toAddGroupNorm (z.x + z.y) ≤ z.p z.x + z.p z.y
noncomputable abbrev JBRingNormProjectionsCompareOf (z : JBRingNormProjectionsOf R) : Prop :=
  z.q.toAddGroupNorm z.x = z.q.toMulRingSeminorm.toMonoidWithZeroHom z.x
noncomputable abbrev JBRingNormProjectionsMulOf (z : JBRingNormProjectionsOf R) : Prop :=
  z.q.toAddGroupNorm (z.x * z.y) = z.q.toMulRingSeminorm.toMonoidWithZeroHom z.x * z.q.toMulRingSeminorm.toMonoidWithZeroHom z.y

end
section
structure JBRieszEvaluationOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBRieszEvaluationStrongOf (z : JBRieszEvaluationOf E) : ℝ :=
  NormedSpace.inclusionInDoubleDual ℝ E z.y (InnerProductSpace.toDualMap ℝ E z.x)
noncomputable abbrev JBRieszEvaluationInnerOf (z : JBRieszEvaluationOf E) : ℝ :=
  Inner.inner ℝ z.x z.y
noncomputable abbrev JBRieszEvaluationBoundOf (z : JBRieszEvaluationOf E) : Prop :=
  ‖NormedSpace.inclusionInDoubleDual ℝ E z.y‖ ≤ ‖z.y‖
noncomputable abbrev JBRieszEvaluationWeakOf (z : JBRieszEvaluationOf E) : ℝ :=
  NormedSpace.inclusionInDoubleDualWeak ℝ E (toWeakSpace ℝ E z.y) (InnerProductSpace.toDualMap ℝ E z.x)
noncomputable abbrev JBRieszEvaluationContinuityOf (z : JBRieszEvaluationOf E) : Prop :=
  ContinuousAt (NormedSpace.inclusionInDoubleDualWeak ℝ E) (toWeakSpace ℝ E z.y)
noncomputable abbrev JBRieszEvaluationNormOf (z : JBRieszEvaluationOf E) : Prop :=
  ‖(InnerProductSpace.toDualMap ℝ E z.x)‖ = ‖z.x‖

end
section
structure JBPointedClosureOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  K : PointedCone ℝ E
  x : E
  y : E
  hx : x ∈ closure (K : Set E)
  hy : y ∈ closure (K : Set E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPointedClosurePointedOf (z : JBPointedClosureOf E) : Set E :=
  (z.K.closure : Set E)
noncomputable abbrev JBPointedClosureBaseOf (z : JBPointedClosureOf E) : Set E :=
  closure (z.K : Set E)
noncomputable abbrev JBPointedClosureZeroOf (z : JBPointedClosureOf E) : Prop :=
  (0 : E) ∈ z.K.closure
noncomputable abbrev JBPointedClosureConvexOf (z : JBPointedClosureOf E) : Set E :=
  ((z.K : ConvexCone ℝ E).closure : Set E)
noncomputable abbrev JBPointedClosureClosedOf (z : JBPointedClosureOf E) : Prop :=
  IsClosed ((z.K : ConvexCone ℝ E).closure : Set E)
noncomputable abbrev JBPointedClosureAddOf (z : JBPointedClosureOf E) : Prop :=
  z.x + z.y ∈ (z.K : ConvexCone ℝ E).closure

end
section
structure JBComplexRealExtensionOf where
  f : StrongDual ℝ ℂ
  w : ℂ
noncomputable abbrev JBComplexRealExtensionContinuousOf (z : JBComplexRealExtensionOf) : ℂ :=
  (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := ℂ)) z.f z.w
noncomputable abbrev JBComplexRealExtensionIsometryOf (z : JBComplexRealExtensionOf) : ℂ :=
  (StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := ℂ)) z.f z.w
noncomputable abbrev JBComplexRealExtensionNormOf (z : JBComplexRealExtensionOf) : Prop :=
  ‖(StrongDual.extendRCLikeₗᵢ (𝕜 := ℂ) (F := ℂ)) z.f‖ = ‖z.f‖
noncomputable abbrev JBComplexRealExtensionRecoveryOf (z : JBComplexRealExtensionOf) : Prop :=
  (StrongDual.extendRCLikeL (𝕜 := ℂ) (F := ℂ)).symm ((StrongDual.extendRCLikeL (𝕜 := ℂ) (F := ℂ)) z.f) = z.f
noncomputable abbrev JBComplexRealExtensionConjOf (z : JBComplexRealExtensionOf) : Prop :=
  (Complex.conjCAE ((StrongDual.extendRCLikeL (𝕜 := ℂ) (F := ℂ)) z.f z.w)).im = -((StrongDual.extendRCLikeL (𝕜 := ℂ) (F := ℂ)) z.f z.w).im

end
section
open ClosedSubmodule
structure JBRotatedClosedSubspaceOf where
  H : Type
  [ng : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  S : ClosedSubmodule ℝ H
  x : H
noncomputable abbrev JBRotatedClosedSubspaceSquareOf (z : JBRotatedClosedSubspaceOf) : ℝ :=
  let _ := z.ng
  let _ := z.ip
  Inner.inner ℝ z.x z.x
noncomputable abbrev JBRotatedClosedSubspaceComplexOf (z : JBRotatedClosedSubspaceOf) : ℝ :=
  let _ := z.ng
  let _ := z.ip
  (Inner.inner ℂ z.x z.x).re
noncomputable abbrev JBRotatedClosedSubspaceRotateOf (z : JBRotatedClosedSubspaceOf) : Prop :=
  let _ := z.ng
  let _ := z.ip
  z.S.mulI.mulI = z.S
noncomputable abbrev JBRotatedClosedSubspaceOrthoOf (z : JBRotatedClosedSubspaceOf) : Prop :=
  let _ := z.ng
  let _ := z.ip
  z.S.orthogonal.mulI = z.S.mulI.orthogonal
noncomputable abbrev JBRotatedClosedSubspaceSymplecticOf (z : JBRotatedClosedSubspaceOf) : Prop :=
  let _ := z.ng
  let _ := z.ip
  z.S.orthogonal.mulI = z.S.symplComp

end
section
structure JBProjectionPairDataOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  K : Submodule ℝ E
  [hp : K.HasOrthogonalProjection]
  x : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBProjectionPairDataLengthOf (z : JBProjectionPairDataOf E) : ℝ :=
  let _ := z.hp
  ‖z.K.orthogonalDecomposition z.x‖
noncomputable abbrev JBProjectionPairDataBaseOf (z : JBProjectionPairDataOf E) : ℝ :=
  ‖z.x‖
noncomputable abbrev JBProjectionPairDataProjectionOf (z : JBProjectionPairDataOf E) : Prop :=
  let _ := z.hp
  z.K.orthogonalDecomposition z.x = WithLp.toLp 2 (z.K.orthogonalProjectionOnto z.x, z.K.orthogonal.orthogonalProjectionOnto z.x)
noncomputable abbrev JBProjectionPairDataReconstructionOf (z : JBProjectionPairDataOf E) : Prop :=
  let _ := z.hp
  z.K.orthogonalDecomposition.symm (z.K.orthogonalDecomposition z.x) = z.x
noncomputable abbrev JBProjectionPairDataNegOf (z : JBProjectionPairDataOf E) : Prop :=
  let _ := z.hp
  z.K.orthogonalDecomposition (-z.x) = -(z.K.orthogonalDecomposition z.x)

end
section
structure JBSurjectionBoundOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [cs : CompleteSpace E]
  f : E →L[ℝ] E
  h : f.range = ⊤
  e : E ≃L[ℝ] E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSurjectionBoundRightOf (z : JBSurjectionBoundOf E) : E :=
  z.e.toNonlinearRightInverse z.y
noncomputable abbrev JBSurjectionBoundInvOf (z : JBSurjectionBoundOf E) : E :=
  z.e.symm z.y
noncomputable abbrev JBSurjectionBoundExactOf (z : JBSurjectionBoundOf E) : Prop :=
  z.e (z.e.toNonlinearRightInverse z.y) = z.y
noncomputable abbrev JBSurjectionBoundSurjOf (z : JBSurjectionBoundOf E) : Prop :=
  let _ := z.cs
  z.f ((z.f.nonlinearRightInverseOfSurjective z.h) z.y) = z.y
noncomputable abbrev JBSurjectionBoundBoundOf (z : JBSurjectionBoundOf E) : Prop :=
  let _ := z.cs
  ‖(z.f.nonlinearRightInverseOfSurjective z.h) z.y‖ ≤ (z.f.nonlinearRightInverseOfSurjective z.h).nnnorm * ‖z.y‖
noncomputable abbrev JBSurjectionBoundPositiveOf (z : JBSurjectionBoundOf E) : Prop :=
  let _ := z.cs
  0 < (z.f.nonlinearRightInverseOfSurjective z.h).nnnorm

end
section
structure JBOrientedFrameProbeOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  n : ℕ
  pos : 0 < n
  dim : Module.finrank ℝ E = n
  o : Orientation ℝ E (Fin n)
  e : OrthonormalBasis (Fin n) ℝ E
  i : Fin n
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBOrientedFrameProbeLengthOf (z : JBOrientedFrameProbeOf E) : ℝ :=
  let _ : Nonempty (Fin z.n) := Fin.pos_iff_nonempty.mp z.pos
  ‖z.e.adjustToOrientation z.o z.i‖
noncomputable abbrev JBOrientedFrameProbeBaseOf (z : JBOrientedFrameProbeOf E) : ℝ :=
  ‖z.e z.i‖
noncomputable abbrev JBOrientedFrameProbeSignOf (z : JBOrientedFrameProbeOf E) : Prop :=
  let _ : Nonempty (Fin z.n) := Fin.pos_iff_nonempty.mp z.pos
  z.e.adjustToOrientation z.o z.i = z.e z.i ∨ z.e.adjustToOrientation z.o z.i = -z.e z.i
noncomputable abbrev JBOrientedFrameProbeOrientationOf (z : JBOrientedFrameProbeOf E) : Prop :=
  let _ : Nonempty (Fin z.n) := Fin.pos_iff_nonempty.mp z.pos
  (z.e.adjustToOrientation z.o).toBasis.orientation = z.o
noncomputable abbrev JBOrientedFrameProbeChosenOf (z : JBOrientedFrameProbeOf E) : Prop :=
  (z.o.finOrthonormalBasis z.pos z.dim).toBasis.orientation = z.o
noncomputable abbrev JBOrientedFrameProbeUnitOf (z : JBOrientedFrameProbeOf E) : Prop :=
  ‖z.o.finOrthonormalBasis z.pos z.dim z.i‖ = 1

end
section
structure JBFredholmSplitDataOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  u : E →L[ℝ] E
  hf : u.IsFredholm
  K : Submodule ℝ E
  R : Submodule ℝ E
  hK : Submodule.IsTopCompl u.ker K
  hR : Submodule.IsTopCompl u.range R
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFredholmSplitDataInverseOf (z : JBFredholmSplitDataOf E) : E :=
  (z.hf.fredholmPackage z.hK z.hR).quasiInverse z.x
noncomputable abbrev JBFredholmSplitDataBaseOf (z : JBFredholmSplitDataOf E) : E :=
  ↑((z.hf.fredholmPackage z.hK z.hR).equiv.symm ((z.hf.fredholmPackage z.hK z.hR).decCodom.proj z.x))
noncomputable abbrev JBFredholmSplitDataQuasiOf (z : JBFredholmSplitDataOf E) : Prop :=
  (z.hf.fredholmPackage z.hK z.hR).quasiInverse.IsQuasiInverse z.u
noncomputable abbrev JBFredholmSplitDataKernelOf (z : JBFredholmSplitDataOf E) : Prop :=
  (z.hf.fredholmPackage z.hK z.hR).decDom.X₀ = z.u.ker
noncomputable abbrev JBFredholmSplitDataRangeOf (z : JBFredholmSplitDataOf E) : Prop :=
  (z.hf.fredholmPackage z.hK z.hR).decCodom.X₁ = z.u.range

end
section
structure JBWeakPairingDataOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  hl : B.SeparatingLeft
  hr : B.SeparatingRight
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWeakPairingDataRightOf (z : JBWeakPairingDataOf E) : ℝ :=
  (z.B.rightDualEquiv z.hr) z.y z.x
noncomputable abbrev JBWeakPairingDataBaseOf (z : JBWeakPairingDataOf E) : ℝ :=
  z.B z.x z.y
noncomputable abbrev JBWeakPairingDataRecoverRightOf (z : JBWeakPairingDataOf E) : Prop :=
  (z.B.rightDualEquiv z.hr).symm ((z.B.rightDualEquiv z.hr) z.y) = z.y
noncomputable abbrev JBWeakPairingDataLeftOf (z : JBWeakPairingDataOf E) : ℝ :=
  (z.B.leftDualEquiv z.hl) z.x z.y
noncomputable abbrev JBWeakPairingDataRecoverLeftOf (z : JBWeakPairingDataOf E) : Prop :=
  (z.B.leftDualEquiv z.hl).symm ((z.B.leftDualEquiv z.hl) z.x) = z.x

end
section
open scoped MatrixOrder
structure JBPositiveTracePairOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  n : ℕ
  b : OrthonormalBasis (Fin n) ℝ E
  f : E →ₗ[ℝ] E
  hf : f.IsPositive
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBPositiveTracePairOperatorOf (z : JBPositiveTracePairOf E) : ℝ :=
  LinearMap.tracePositiveLinearMap ℝ E z.f
noncomputable abbrev JBPositiveTracePairMatrixOf (z : JBPositiveTracePairOf E) : ℝ :=
  Matrix.tracePositiveLinearMap (Fin z.n) ℝ ℝ (z.f.toMatrix z.b.toBasis z.b.toBasis)
noncomputable abbrev JBPositiveTracePairNonnegativeOf (z : JBPositiveTracePairOf E) : Prop :=
  0 ≤ LinearMap.tracePositiveLinearMap ℝ E z.f
noncomputable abbrev JBPositiveTracePairSemidefiniteOf (z : JBPositiveTracePairOf E) : Prop :=
  (z.f.toMatrix z.b.toBasis z.b.toBasis).PosSemidef
noncomputable abbrev JBPositiveTracePairTraceOf (z : JBPositiveTracePairOf E) : Prop :=
  0 ≤ Matrix.tracePositiveLinearMap (Fin z.n) ℝ ℝ (z.f.toMatrix z.b.toBasis z.b.toBasis)

end
section
structure JBNormalNormExtensionOf where
  K : Type
  [nf : NontriviallyNormedField K]
  [um : IsUltrametricDist K]
  L : Type
  [lf : Field L]
  [alg : Algebra K L]
  [fin : FiniteDimensional K L]
  [nor : Normal K L]
  [cs : CompleteSpace K]
  k : K
  x : L
  y : L
  σ : L ≃ₐ[K] L
noncomputable abbrev JBNormalNormExtensionExtensionOf (z : JBNormalNormExtensionOf) : ℝ :=
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  IsUltrametricDist.invariantExtension z.K z.L z.x
noncomputable abbrev JBNormalNormExtensionNormalOf (z : JBNormalNormExtensionOf) : ℝ :=
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  spectralAlgNorm_of_finiteDimensional_normal z.K z.L z.x
noncomputable abbrev JBNormalNormExtensionTwistOf (z : JBNormalNormExtensionOf) : Prop :=
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  IsUltrametricDist.algNormOfAlgEquiv z.σ (algebraMap z.K z.L z.k) = ‖z.k‖
noncomputable abbrev JBNormalNormExtensionGeneralOf (z : JBNormalNormExtensionOf) : ℝ :=
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  spectralAlgNorm z.K z.L z.x
noncomputable abbrev JBNormalNormExtensionProductOf (z : JBNormalNormExtensionOf) : Prop :=
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  spectralMulAlgNorm z.K z.L (z.x * z.y) = spectralAlgNorm z.K z.L z.x * spectralAlgNorm z.K z.L z.y
noncomputable abbrev JBNormalNormExtensionPowerOf (z : JBNormalNormExtensionOf) : Prop :=
  let _ := z.nf
  let _ := z.um
  let _ := z.lf
  let _ := z.alg
  let _ := z.fin
  let _ := z.nor
  let _ := z.cs
  ∀ h : spectralAlgNorm z.K z.L z.x ≠ 0, algNormFromConst h spectralAlgNorm_isPowMul z.x = spectralAlgNorm z.K z.L z.x

end
section
open scoped lp
structure JBOrthogonalSynthesisOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [cs : CompleteSpace E]
  n : ℕ
  V : Fin n → Submodule ℝ E
  dec : DirectSum.IsInternal V
  orth : OrthogonalFamily ℝ (fun i => V i) (fun i => (V i).subtypeₗᵢ)
  x : E
  y : lp (fun i => ↥(V i)) 2
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBOrthogonalSynthesisLengthOf (z : JBOrthogonalSynthesisOf E) : ℝ :=
  ‖(z.dec.isometryL2OfOrthogonalFamily z.orth) z.x‖
noncomputable abbrev JBOrthogonalSynthesisBeforeOf (z : JBOrthogonalSynthesisOf E) : ℝ :=
  ‖z.x‖
noncomputable abbrev JBOrthogonalSynthesisInverseOf (z : JBOrthogonalSynthesisOf E) : Prop :=
  (z.dec.isometryL2OfOrthogonalFamily z.orth).symm ((z.dec.isometryL2OfOrthogonalFamily z.orth) z.x) = z.x
noncomputable abbrev JBOrthogonalSynthesisAfterOf (z : JBOrthogonalSynthesisOf E) : ℝ :=
  let _ := z.cs
  ‖z.orth.linearIsometry z.y‖
noncomputable abbrev JBOrthogonalSynthesisTupleOf (z : JBOrthogonalSynthesisOf E) : ℝ :=
  ‖z.y‖
noncomputable abbrev JBOrthogonalSynthesisNegOf (z : JBOrthogonalSynthesisOf E) : Prop :=
  let _ := z.cs
  z.orth.linearIsometry (-z.y) = -z.orth.linearIsometry z.y

end
section
open MeasureTheory
structure JBRealBumpIntegralOf where
  c : ℝ
  f : ContDiffBump c
  R : ℝ
  h : 1 < R
noncomputable abbrev JBRealBumpIntegralBaseOf (z : JBRealBumpIntegralOf) : ℝ :=
  (someContDiffBumpBase ℝ).toFun z.R 0
noncomputable abbrev JBRealBumpIntegralRadialOf (z : JBRealBumpIntegralOf) : ℝ :=
  (ContDiffBumpBase.ofInnerProductSpace ℝ).toFun z.R 0
noncomputable abbrev JBRealBumpIntegralSupportOf (z : JBRealBumpIntegralOf) : Prop :=
  Function.support ((someContDiffBumpBase ℝ).toFun z.R) = Function.support ((ContDiffBumpBase.ofInnerProductSpace ℝ).toFun z.R)
noncomputable abbrev JBRealBumpIntegralIntegralOf (z : JBRealBumpIntegralOf) : Prop :=
  0 < ∫ x, z.f x
noncomputable abbrev JBRealBumpIntegralUnitOf (z : JBRealBumpIntegralOf) : Prop :=
  (∫ x, z.f.normed MeasureTheory.volume x) = 1
noncomputable abbrev JBRealBumpIntegralContinuousOf (z : JBRealBumpIntegralOf) : Prop :=
  Continuous (z.f.normed MeasureTheory.volume)

end
section
structure JBScalarDirectionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : StrongDual ℝ E
  x : E
  hx : x ≠ 0
  y : E
  S : Set E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBScalarDirectionRightOf (z : JBScalarDirectionOf E) : E :=
  ContinuousLinearMap.smulRightL ℝ E E z.f z.x z.y
noncomputable abbrev JBScalarDirectionScaleOf (z : JBScalarDirectionOf E) : E :=
  z.f z.y • z.x
noncomputable abbrev JBScalarDirectionCoordOf (z : JBScalarDirectionOf E) : Prop :=
  ContinuousLinearEquiv.coord ℝ z.x z.hx (ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ z.x z.hx (z.f z.y)) = z.f z.y
noncomputable abbrev JBScalarDirectionMaxSetOf (z : JBScalarDirectionOf E) : Set E :=
  ContinuousLinearMap.toExposed z.f z.S
noncomputable abbrev JBScalarDirectionFormulaOf (z : JBScalarDirectionOf E) : Set E :=
  {x ∈ z.S | ∀ y ∈ z.S, z.f y ≤ z.f x}
noncomputable abbrev JBScalarDirectionSubsetOf (z : JBScalarDirectionOf E) : Prop :=
  ContinuousLinearMap.toExposed z.f z.S ⊆ z.S

end
section
structure JBQuaternionCoordinatesOf where
  x : Quaternion ℝ
  y : Quaternion ℝ
noncomputable abbrev JBQuaternionCoordinatesLengthOf (z : JBQuaternionCoordinatesOf) : ℝ :=
  ‖Quaternion.linearIsometryEquivTuple z.x‖
noncomputable abbrev JBQuaternionCoordinatesBaseOf (z : JBQuaternionCoordinatesOf) : ℝ :=
  ‖z.x‖
noncomputable abbrev JBQuaternionCoordinatesRealOf (z : JBQuaternionCoordinatesOf) : Prop :=
  Quaternion.linearIsometryEquivTuple z.x 0 = z.x.re
noncomputable abbrev JBQuaternionCoordinatesAffineOf (z : JBQuaternionCoordinatesOf) : Prop :=
  Quaternion.linearIsometryEquivTuple.toIsometryEquiv.toRealAffineIsometryEquiv z.x = Quaternion.linearIsometryEquivTuple z.x
noncomputable abbrev JBQuaternionCoordinatesDistanceOf (z : JBQuaternionCoordinatesOf) : Prop :=
  dist (Quaternion.linearIsometryEquivTuple.toIsometryEquiv.toRealAffineIsometryEquiv z.x) (Quaternion.linearIsometryEquivTuple.toIsometryEquiv.toRealAffineIsometryEquiv z.y) = dist z.x z.y

end
section
open CategoryTheory CategoryTheory.Limits
structure JBSeminormedDescentOf where
  X : SemiNormedGrp.{0}
  Y : SemiNormedGrp.{0}
  Z : SemiNormedGrp.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  h : f ≫ g = 0
  x : X
  M : SemiNormedGrp₁.{0}
  u : M ⟶ M
  y : M
noncomputable abbrev JBSeminormedDescentValueOf (z : JBSeminormedDescentOf) : ℝ :=
  ‖SemiNormedGrp.Hom.Simps.hom z.X z.Y z.f z.x‖
noncomputable abbrev JBSeminormedDescentBaseOf (z : JBSeminormedDescentOf) : ℝ :=
  ‖z.f z.x‖
noncomputable abbrev JBSeminormedDescentDescOf (z : JBSeminormedDescentOf) : Prop :=
  SemiNormedGrp.explicitCokernelπ z.f ≫ (SemiNormedGrp.isColimitCokernelCocone z.f).desc (CategoryTheory.Limits.Cofork.ofπ (f := z.f) (g := 0) z.g (by simp [z.h])) = z.g
noncomputable abbrev JBSeminormedDescentEndOf (z : JBSeminormedDescentOf) : Prop :=
  SemiNormedGrp₁.Hom.Simps.hom z.M z.M z.u z.y = (SemiNormedGrp₁.Hom.hom z.u).1 z.y
noncomputable abbrev JBSeminormedDescentBoundOf (z : JBSeminormedDescentOf) : Prop :=
  ‖SemiNormedGrp₁.Hom.Simps.hom z.M z.M z.u z.y‖ ≤ ‖z.y‖

end
section
structure JBCantorDigitSeriesOf where
  c : ℝ
  pos : 0 < c
  h : c < 1 / 2
  f : ℕ → Bool
  g : ℕ → Bool
  le : ∀ n, f n → g n
noncomputable abbrev JBCantorDigitSeriesValueOf (z : JBCantorDigitSeriesOf) : ℝ :=
  Cardinal.cantorFunction z.c z.f
noncomputable abbrev JBCantorDigitSeriesTailOf (z : JBCantorDigitSeriesOf) : ℝ :=
  cond (z.f 0) 1 0 + z.c * Cardinal.cantorFunction z.c (fun n => z.f (n + 1))
noncomputable abbrev JBCantorDigitSeriesSummableOf (z : JBCantorDigitSeriesOf) : Prop :=
  Summable (Cardinal.cantorFunctionAux z.c z.f)
noncomputable abbrev JBCantorDigitSeriesMonotoneOf (z : JBCantorDigitSeriesOf) : Prop :=
  Cardinal.cantorFunction z.c z.f ≤ Cardinal.cantorFunction z.c z.g
noncomputable abbrev JBCantorDigitSeriesInjectiveOf (z : JBCantorDigitSeriesOf) : Prop :=
  Function.Injective (Cardinal.cantorFunction z.c)

end
section
structure JBPositiveFourierModesOf where
  p : Polynomial ℂ
  n : ℕ
  k : ℤ
  hk : k < 0
noncomputable abbrev JBPositiveFourierModesCoefficientOf (z : JBPositiveFourierModesOf) : ℂ :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  fourierCoeff (T := 2 * Real.pi) (Polynomial.toAddCircle z.p) z.n
noncomputable abbrev JBPositiveFourierModesBaseOf (z : JBPositiveFourierModesOf) : ℂ :=
  z.p.coeff z.n
noncomputable abbrev JBPositiveFourierModesNegativeOf (z : JBPositiveFourierModesOf) : Prop :=
  let _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  fourierCoeff (T := 2 * Real.pi) (Polynomial.toAddCircle z.p) z.k = 0
noncomputable abbrev JBPositiveFourierModesMulOf (z : JBPositiveFourierModesOf) : Prop :=
  Polynomial.toAddCircle (z.p * z.p) = Polynomial.toAddCircle z.p * Polynomial.toAddCircle z.p
noncomputable abbrev JBPositiveFourierModesContinuousOf (z : JBPositiveFourierModesOf) : Prop :=
  Continuous (Polynomial.toAddCircle z.p)

end
section
structure JBAdditiveNormViewOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAdditiveNormViewGroupOf (z : JBAdditiveNormViewOf E) : ℝ :=
  normGroupNorm (Multiplicative E) (Multiplicative.ofAdd z.x)
noncomputable abbrev JBAdditiveNormViewBaseOf (z : JBAdditiveNormViewOf E) : ℝ :=
  normAddGroupNorm E z.x
noncomputable abbrev JBAdditiveNormViewProductOf (z : JBAdditiveNormViewOf E) : Prop :=
  normGroupNorm (Multiplicative E) (Multiplicative.ofAdd z.x * Multiplicative.ofAdd z.y) = normAddGroupNorm E (z.x + z.y)
noncomputable abbrev JBAdditiveNormViewInverseOf (z : JBAdditiveNormViewOf E) : Prop :=
  normGroupNorm (Multiplicative E) (Multiplicative.ofAdd z.x)⁻¹ = normAddGroupNorm E z.x
noncomputable abbrev JBAdditiveNormViewTriangleOf (z : JBAdditiveNormViewOf E) : Prop :=
  normGroupNorm (Multiplicative E) (Multiplicative.ofAdd z.x * Multiplicative.ofAdd z.y) ≤ normAddGroupNorm E z.x + normAddGroupNorm E z.y

end
section
structure JBCharacterCombinationOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : AddChar ℝ Circle
  he : Continuous e
  L : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  hL : Continuous (fun p : E × E => L p.1 p.2)
  w : AddMonoidAlgebra ℂ E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCharacterCombinationImageOf (z : JBCharacterCombinationOf E) : ℂ :=
  (BoundedContinuousFunction.charAlgHom z.he z.hL) z.w z.x
noncomputable abbrev JBCharacterCombinationSumOf (z : JBCharacterCombinationOf E) : ℂ :=
  z.w.coeff.sum (fun a c => c • (z.e (z.L z.x a) : ℂ))
noncomputable abbrev JBCharacterCombinationContinuousOf (z : JBCharacterCombinationOf E) : Prop :=
  Continuous ((BoundedContinuousFunction.charAlgHom z.he z.hL) z.w)
noncomputable abbrev JBCharacterCombinationSquareOf (z : JBCharacterCombinationOf E) : Prop :=
  (BoundedContinuousFunction.charAlgHom z.he z.hL) (z.w * z.w) = (BoundedContinuousFunction.charAlgHom z.he z.hL) z.w * (BoundedContinuousFunction.charAlgHom z.he z.hL) z.w
noncomputable abbrev JBCharacterCombinationNegOf (z : JBCharacterCombinationOf E) : Prop :=
  (BoundedContinuousFunction.charAlgHom z.he z.hL) (-z.w) = -(BoundedContinuousFunction.charAlgHom z.he z.hL) z.w

end
section
structure JBTaylorCenterLimitOf where
  f : ℝ → ℂ
  hf : ContDiff ℝ ⊤ f
  x : ℝ
  w : ℂ
  h : f x = Complex.exp w
  n : ℕ
noncomputable abbrev JBTaylorCenterLimitCenterOf (z : JBTaylorCenterLimitOf) : ℂ :=
  PolynomialModule.eval z.x (taylorWithin z.f z.n Set.univ z.x)
noncomputable abbrev JBTaylorCenterLimitLimitOf (z : JBTaylorCenterLimitOf) : ℂ :=
  CauSeq.lim (Complex.exp' z.w)
noncomputable abbrev JBTaylorCenterLimitZeroOf (z : JBTaylorCenterLimitOf) : Prop :=
  ∀ t : ℝ, PolynomialModule.eval t (taylorWithin z.f 0 Set.univ z.x) = z.f z.x
noncomputable abbrev JBTaylorCenterLimitPartialOf (z : JBTaylorCenterLimitOf) : ℂ :=
  Complex.exp' z.w z.n
noncomputable abbrev JBTaylorCenterLimitSumOf (z : JBTaylorCenterLimitOf) : ℂ :=
  ∑ k ∈ Finset.range z.n, z.w ^ k / (k.factorial : ℂ)
noncomputable abbrev JBTaylorCenterLimitStartOf (z : JBTaylorCenterLimitOf) : Prop :=
  Complex.exp' z.w 0 = 0

end
section
structure JBMultilinearLiftProbeOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  B : E →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
  x : E
  y : Fin n → E
  t : PiTensorProduct ℝ (fun _ : Fin n => E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBMultilinearLiftProbeRepeatedOf (z : JBMultilinearLiftProbeOf E) : ℝ :=
  z.B.continuousMultilinearMapOption (fun _ => (z.x, z.y))
noncomputable abbrev JBMultilinearLiftProbeIteratedOf (z : JBMultilinearLiftProbeOf E) : ℝ :=
  z.B z.x z.y
noncomputable abbrev JBMultilinearLiftProbeContinuityOf (z : JBMultilinearLiftProbeOf E) : Prop :=
  Continuous z.B.continuousMultilinearMapOption
noncomputable abbrev JBMultilinearLiftProbeTensorOf (z : JBMultilinearLiftProbeOf E) : ℝ :=
  (PiTensorProduct.toDualContinuousMultilinearMap ℝ z.t) (z.B z.x)
noncomputable abbrev JBMultilinearLiftProbeLiftOf (z : JBMultilinearLiftProbeOf E) : ℝ :=
  PiTensorProduct.lift (z.B z.x).toMultilinearMap z.t
noncomputable abbrev JBMultilinearLiftProbeNormOf (z : JBMultilinearLiftProbeOf E) : Prop :=
  ‖(PiTensorProduct.toDualContinuousMultilinearMap ℝ z.t)‖ ≤ ‖z.t‖

end
section
structure JBRealSpectralTupleOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  T : E →ₗ[ℝ] E
  h : T.IsSymmetric
  x : E
  μ : Module.End.Eigenvalues T
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBRealSpectralTupleNormOf (z : JBRealSpectralTupleOf E) : ℝ :=
  let _ := z.fd
  ‖z.h.diagonalization z.x‖
noncomputable abbrev JBRealSpectralTupleBaseOf (z : JBRealSpectralTupleOf E) : ℝ :=
  ‖z.x‖
noncomputable abbrev JBRealSpectralTupleDiagonalOf (z : JBRealSpectralTupleOf E) : Prop :=
  let _ := z.fd
  z.h.diagonalization (z.T z.x) z.μ = (z.μ : ℝ) • z.h.diagonalization z.x z.μ
noncomputable abbrev JBRealSpectralTupleInverseOf (z : JBRealSpectralTupleOf E) : Prop :=
  let _ := z.fd
  z.h.diagonalization.symm (z.h.diagonalization z.x) = z.x
noncomputable abbrev JBRealSpectralTupleSumOf (z : JBRealSpectralTupleOf E) : Prop :=
  let _ := z.fd
  (∑ μ, ((z.h.diagonalization z.x μ : _) : E)) = z.x

end
section
structure JBGaugeNeighborhoodOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : AbsConvexOpenSets ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBGaugeNeighborhoodBallOf (z : JBGaugeNeighborhoodOf E) : Set E :=
  (gaugeSeminormFamily ℝ E z.S).ball 0 1
noncomputable abbrev JBGaugeNeighborhoodBaseOf (z : JBGaugeNeighborhoodOf E) : Set E :=
  (z.S : Set E)
noncomputable abbrev JBGaugeNeighborhoodOpenOf (z : JBGaugeNeighborhoodOf E) : Prop :=
  IsOpen ((gaugeSeminormFamily ℝ E z.S).ball 0 1)
noncomputable abbrev JBGaugeNeighborhoodContOf (z : JBGaugeNeighborhoodOf E) : Prop :=
  Continuous (gaugeSeminormFamily ℝ E z.S)
noncomputable abbrev JBGaugeNeighborhoodFilterOf (z : JBGaugeNeighborhoodOf E) : Prop :=
  (SeminormFamily.moduleFilterBasis (fun _ : Unit => (gaugeSeminormFamily ℝ E z.S) : SeminormFamily ℝ E Unit)).toFilterBasis.filter = Filter.comap (gaugeSeminormFamily ℝ E z.S) (nhds 0)

end
section
open MeasureTheory
structure JBRealRegularTemperedOf where
  f : ℝ → ℂ
  h : f.HasTemperateGrowth
  g : SchwartzMap ℝ ℂ
  k : SchwartzMap ℝ ℂ
  c : ℂ
noncomputable abbrev JBRealRegularTemperedPairOf (z : JBRealRegularTemperedOf) : ℂ :=
  (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) z.g
noncomputable abbrev JBRealRegularTemperedBaseOf (z : JBRealRegularTemperedOf) : ℂ :=
  ∫ x, z.g x • z.f x
noncomputable abbrev JBRealRegularTemperedZeroOf (z : JBRealRegularTemperedOf) : Prop :=
  (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) 0 = 0
noncomputable abbrev JBRealRegularTemperedSumOf (z : JBRealRegularTemperedOf) : Prop :=
  (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) (z.g + z.k) = (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) z.g + (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) z.k
noncomputable abbrev JBRealRegularTemperedScaleOf (z : JBRealRegularTemperedOf) : Prop :=
  (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) (z.c • z.g) = z.c • (Function.HasTemperateGrowth.toTemperedDistribution MeasureTheory.volume z.h) z.g

end
section
open scoped ENNReal
structure JBMeasuredProductViewOf (X : Type) [MeasurableSpace X] where
  p : ℝ≥0∞
  x : X
  S : Set X
  h : MeasurableSet S
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBMeasuredProductViewPointOf (z : JBMeasuredProductViewOf X) : X :=
  WithLp.ofLp ((MeasurableEquiv.toLp z.p X) z.x)
noncomputable abbrev JBMeasuredProductViewOriginalOf (z : JBMeasuredProductViewOf X) : X :=
  z.x
noncomputable abbrev JBMeasuredProductViewInverseOf (z : JBMeasuredProductViewOf X) : Prop :=
  (MeasurableEquiv.toLp z.p X).symm ((MeasurableEquiv.toLp z.p X) z.x) = z.x
noncomputable abbrev JBMeasuredProductViewImageOf (z : JBMeasuredProductViewOf X) : Prop :=
  MeasurableSet ((MeasurableEquiv.toLp z.p X) '' z.S)
noncomputable abbrev JBMeasuredProductViewPullbackOf (z : JBMeasuredProductViewOf X) : Prop :=
  (MeasurableEquiv.toLp z.p X) ⁻¹' ((MeasurableEquiv.toLp z.p X) '' z.S) = z.S

end
section
structure JBLocallyFiniteMassOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : Function.locallyFinsupp E ℤ
  g : Function.locallyFinsupp E ℤ
  r : ℝ
  hr : 0 ≤ r
  x : E
  hx : x ∈ Metric.closedBall (0 : E) |r|
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBLocallyFiniteMassPointOf (z : JBLocallyFiniteMassOf E) : ℝ :=
  ((Function.locallyFinsuppWithin.toClosedBall z.r) z.f z.x : ℝ)
noncomputable abbrev JBLocallyFiniteMassBaseOf (z : JBLocallyFiniteMassOf E) : ℝ :=
  (z.f z.x : ℝ)
noncomputable abbrev JBLocallyFiniteMassSupportOf (z : JBLocallyFiniteMassOf E) : Prop :=
  ((Function.locallyFinsuppWithin.toClosedBall z.r) z.f).support ⊆ Metric.closedBall 0 |z.r|
noncomputable abbrev JBLocallyFiniteMassAdditionOf (z : JBLocallyFiniteMassOf E) : Prop :=
  (Function.locallyFinsuppWithin.toClosedBall z.r) (z.f + z.g) = (Function.locallyFinsuppWithin.toClosedBall z.r) z.f + (Function.locallyFinsuppWithin.toClosedBall z.r) z.g
noncomputable abbrev JBLocallyFiniteMassDifferenceOf (z : JBLocallyFiniteMassOf E) : Prop :=
  (Function.locallyFinsuppWithin.toClosedBall z.r) (z.f - z.g) = (Function.locallyFinsuppWithin.toClosedBall z.r) z.f - (Function.locallyFinsuppWithin.toClosedBall z.r) z.g

end
section
structure JBMontelCharacterOf where
  A : Type
  [nr : NormedRing A]
  [na : NormedAlgebra ℝ A]
  [cs : CompleteSpace A]
  [ms : MontelSpace ℝ A]
  φ : A →ₐ[ℝ] ℝ
  x : A
noncomputable abbrev JBMontelCharacterStrongOf (z : JBMontelCharacterOf) : ℝ :=
  let _ := z.nr
  let _ := z.na
  let _ := z.cs
  let _ := z.ms
  (AlgHom.toContinuousLinearMap z.φ) z.x
noncomputable abbrev JBMontelCharacterValueOf (z : JBMontelCharacterOf) : ℝ :=
  let _ := z.nr
  let _ := z.na
  z.φ z.x
noncomputable abbrev JBMontelCharacterMultOf (z : JBMontelCharacterOf) : Prop :=
  let _ := z.nr
  let _ := z.na
  let _ := z.cs
  let _ := z.ms
  (AlgHom.toContinuousLinearMap z.φ) (z.x * z.x) = (AlgHom.toContinuousLinearMap z.φ) z.x * (AlgHom.toContinuousLinearMap z.φ) z.x
noncomputable abbrev JBMontelCharacterCompactOf (z : JBMontelCharacterOf) : ℝ :=
  let _ := z.nr
  let _ := z.na
  let _ := z.cs
  let _ := z.ms
  (ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id ℝ) z.A ℝ) (AlgHom.toContinuousLinearMap z.φ) z.x
noncomputable abbrev JBMontelCharacterRecoveryOf (z : JBMontelCharacterOf) : Prop :=
  let _ := z.nr
  let _ := z.na
  let _ := z.cs
  let _ := z.ms
  (ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id ℝ) z.A ℝ).symm ((ContinuousLinearEquiv.toCompactConvergenceCLM (RingHom.id ℝ) z.A ℝ) (AlgHom.toContinuousLinearMap z.φ)) = (AlgHom.toContinuousLinearMap z.φ)

end
section
structure JBCommutingHilbertOperatorsOf where
  H : Type
  [ng : NormedAddCommGroup H]
  [ip : InnerProductSpace ℂ H]
  [cs : CompleteSpace H]
  M : VonNeumannAlgebra H
  T : H →L[ℂ] H
  U : H →L[ℂ] H
  ht : T ∈ M
  hu : U ∈ M.commutant
  x : H
noncomputable abbrev JBCommutingHilbertOperatorsLengthOf (z : JBCommutingHilbertOperatorsOf) : ℝ :=
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  ‖z.T (z.U z.x)‖
noncomputable abbrev JBCommutingHilbertOperatorsBaseOf (z : JBCommutingHilbertOperatorsOf) : ℝ :=
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  ‖z.U (z.T z.x)‖
noncomputable abbrev JBCommutingHilbertOperatorsCommOf (z : JBCommutingHilbertOperatorsOf) : Prop :=
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  z.T * z.U = z.U * z.T
noncomputable abbrev JBCommutingHilbertOperatorsDoubleOf (z : JBCommutingHilbertOperatorsOf) : Prop :=
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  z.M.commutant.commutant = z.M
noncomputable abbrev JBCommutingHilbertOperatorsSetOf (z : JBCommutingHilbertOperatorsOf) : Prop :=
  let _ := z.ng
  let _ := z.ip
  let _ := z.cs
  (z.M.commutant : Set (z.H →L[ℂ] z.H)) = Set.centralizer (z.M : Set (z.H →L[ℂ] z.H))

end
section
open scoped CStarAlgebra
structure JBStarMapPositivityOf where
  A : Type
  [ca : NonUnitalCStarAlgebra A]
  [po : PartialOrder A]
  [so : StarOrderedRing A]
  φ : A →⋆ₙₐ[ℂ] A
  x : A
  hx : 0 ≤ x
  n : ℕ
  M : CStarMatrix (Fin n) (Fin n) A
  hm : 0 ≤ M
noncomputable abbrev JBStarMapPositivityLengthOf (z : JBStarMapPositivityOf) : ℝ :=
  let _ := z.ca
  let _ := z.po
  let _ := z.so
  ‖(CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ) z.x‖
noncomputable abbrev JBStarMapPositivityBaseOf (z : JBStarMapPositivityOf) : ℝ :=
  let _ := z.ca
  let _ := z.po
  let _ := z.so
  ‖z.φ z.x‖
noncomputable abbrev JBStarMapPositivityPositiveOf (z : JBStarMapPositivityOf) : Prop :=
  let _ := z.ca
  let _ := z.po
  let _ := z.so
  0 ≤ (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ) z.x
noncomputable abbrev JBStarMapPositivityMatrixOf (z : JBStarMapPositivityOf) : Prop :=
  let _ := z.ca
  let _ := z.po
  let _ := z.so
  0 ≤ z.M.map (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ)
noncomputable abbrev JBStarMapPositivityLinearOf (z : JBStarMapPositivityOf) : Prop :=
  let _ := z.ca
  let _ := z.po
  let _ := z.so
  (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ) (z.x + z.x) = (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ) z.x + (CompletelyPositiveMapClass.toCompletelyPositiveLinearMap z.φ) z.x

end
section
open scoped ContinuousMapZero
structure JBUnitizedFunctionalCalculusOf where
  A : Type
  [ca : NonUnitalCStarAlgebra A]
  x : A
  h : IsStarNormal x
  f : C(quasispectrum ℂ x, ℂ)₀
noncomputable abbrev JBUnitizedFunctionalCalculusLengthOf (z : JBUnitizedFunctionalCalculusOf) : ℝ :=
  let _ := z.ca
  ‖(cfcₙAux (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h) (.id _)‖
noncomputable abbrev JBUnitizedFunctionalCalculusInputOf (z : JBUnitizedFunctionalCalculusOf) : ℝ :=
  let _ := z.ca
  ‖(z.x : Unitization ℂ z.A)‖
noncomputable abbrev JBUnitizedFunctionalCalculusInjectiveOf (z : JBUnitizedFunctionalCalculusOf) : Prop :=
  let _ := z.ca
  Function.Injective (cfcₙAux (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h)
noncomputable abbrev JBUnitizedFunctionalCalculusSpectrumOf (z : JBUnitizedFunctionalCalculusOf) : Prop :=
  let _ := z.ca
  spectrum ℂ ((cfcₙAux (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h) z.f) = Set.range z.f
noncomputable abbrev JBUnitizedFunctionalCalculusRangeOf (z : JBUnitizedFunctionalCalculusOf) : Prop :=
  let _ := z.ca
  (cfcₙAux (𝕜 := ℂ) (p₁ := IsStarNormal) (p := IsStarNormal) Unitization.isStarNormal_inr z.x z.h) z.f ∈ NonUnitalStarAlgHom.range (Unitization.inrNonUnitalStarAlgHom ℂ z.A)

end
section
structure JBOpenContinuousCompositeOf (E : Type) [TopologicalSpace E] where
  f : ContinuousOpenMap E E
  g : ContinuousOpenMap E E
  x : E
  u : E → E
  h : u = ⇑f
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBOpenContinuousCompositePointOf (z : JBOpenContinuousCompositeOf E) : E :=
  z.f.comp z.g z.x
noncomputable abbrev JBOpenContinuousCompositeBaseOf (z : JBOpenContinuousCompositeOf E) : E :=
  z.f (z.g z.x)
noncomputable abbrev JBOpenContinuousCompositeRightOf (z : JBOpenContinuousCompositeOf E) : Prop :=
  z.f.comp (ContinuousOpenMap.id E) = z.f
noncomputable abbrev JBOpenContinuousCompositeLeftOf (z : JBOpenContinuousCompositeOf E) : Prop :=
  (ContinuousOpenMap.id E).comp z.g = z.g
noncomputable abbrev JBOpenContinuousCompositeCopyOf (z : JBOpenContinuousCompositeOf E) : Prop :=
  z.f.copy z.u z.h = z.f

end
section
structure JBLinearCompletionSampleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E →L[ℝ] ℝ
  x : E
  y : UniformSpace.Completion E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBLinearCompletionSampleExtensionOf (z : JBLinearCompletionSampleOf E) : ℝ :=
  z.f.fromCompletion (UniformSpace.Completion.toComplL (S := ℝ) z.x)
noncomputable abbrev JBLinearCompletionSampleBaseOf (z : JBLinearCompletionSampleOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBLinearCompletionSampleExtensionAddOf (z : JBLinearCompletionSampleOf E) : Prop :=
  z.f.toAddMonoidHom.extension z.f.continuous z.y = z.f.fromCompletion z.y
noncomputable abbrev JBLinearCompletionSamplePointOf (z : JBLinearCompletionSampleOf E) : Prop :=
  (z.f.toAddMonoidHom.completion z.f.continuous) (UniformSpace.Completion.toCompl z.x) = UniformSpace.Completion.toCompl (z.f z.x)
noncomputable abbrev JBLinearCompletionSampleContOf (z : JBLinearCompletionSampleOf E) : Prop :=
  Continuous (z.f.toAddMonoidHom.completion z.f.continuous)

end
section
structure JBRingCompletionDataOf where
  K : Type
  [nf : NormedField K]
  f : K →+* ℂ
  hf : Continuous f
  e : K ≃+* K
  he : Continuous e
  hi : Continuous e.symm
  x : K
  hx : x ≠ 0
  y : UniformSpace.Completion K
noncomputable abbrev JBRingCompletionDataExtensionOf (z : JBRingCompletionDataOf) : ℂ :=
  let _ := z.nf
  UniformSpace.Completion.extensionHom z.f z.hf z.x
noncomputable abbrev JBRingCompletionDataBaseOf (z : JBRingCompletionDataOf) : ℂ :=
  let _ := z.nf
  z.f z.x
noncomputable abbrev JBRingCompletionDataInvOf (z : JBRingCompletionDataOf) : Prop :=
  let _ := z.nf
  UniformSpace.Completion.hatInv (z.x : UniformSpace.Completion z.K) = ((z.x⁻¹ : z.K) : UniformSpace.Completion z.K)
noncomputable abbrev JBRingCompletionDataMapOf (z : JBRingCompletionDataOf) : Prop :=
  let _ := z.nf
  (UniformSpace.Completion.mapRingEquiv z.e z.he z.hi) z.y = UniformSpace.Completion.mapRingHom z.e.toRingHom z.he z.y
noncomputable abbrev JBRingCompletionDataReturnOf (z : JBRingCompletionDataOf) : Prop :=
  let _ := z.nf
  (UniformSpace.Completion.mapRingEquiv z.e z.he z.hi).symm ((UniformSpace.Completion.mapRingEquiv z.e z.he z.hi) z.y) = z.y

end
section
structure JBWeakEvaluationPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  [weak : B.IsWeak]
  f : E →L[ℝ] E
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWeakEvaluationPairCurrentOf (z : JBWeakEvaluationPairOf E) : ℝ :=
  let _ := z.weak
  LinearMap.IsWeak.eval z.B z.y z.x
noncomputable abbrev JBWeakEvaluationPairInducedOf (z : JBWeakEvaluationPairOf E) : ℝ :=
  WeakBilin.eval z.B z.y z.x
noncomputable abbrev JBWeakEvaluationPairCurrentContOf (z : JBWeakEvaluationPairOf E) : Prop :=
  let _ := z.weak
  Continuous (LinearMap.IsWeak.eval z.B z.y)
noncomputable abbrev JBWeakEvaluationPairTransportOf (z : JBWeakEvaluationPairOf E) : Prop :=
  WeakSpace.map z.f (toWeakSpaceCLM ℝ E z.x) = toWeakSpaceCLM ℝ E (z.f z.x)
noncomputable abbrev JBWeakEvaluationPairContinuityOf (z : JBWeakEvaluationPairOf E) : Prop :=
  Continuous (WeakSpace.map z.f)

end
section
structure JBOperatorTransportDataOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : E ≃L[ℝ] E
  f : E →L[ℝ] E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBOperatorTransportDataConjugateOf (z : JBOperatorTransportDataOf E) : E :=
  z.e.conjContinuousAlgEquiv z.f z.x
noncomputable abbrev JBOperatorTransportDataBaseOf (z : JBOperatorTransportDataOf E) : E :=
  z.e (z.f (ContinuousAddEquiv.Simps.symm_apply (G := E) (H := E) z.e.toContinuousAddEquiv z.x))
noncomputable abbrev JBOperatorTransportDataAddOf (z : JBOperatorTransportDataOf E) : Prop :=
  z.e.toContinuousAddEquiv.symm (z.e.toContinuousAddEquiv z.x) = z.x
noncomputable abbrev JBOperatorTransportDataRecoverOf (z : JBOperatorTransportDataOf E) : Prop :=
  z.e.conjContinuousAlgEquiv.symm (z.e.conjContinuousAlgEquiv z.f) = z.f
noncomputable abbrev JBOperatorTransportDataSquareOf (z : JBOperatorTransportDataOf E) : Prop :=
  z.e.conjContinuousAlgEquiv (z.f * z.f) = z.e.conjContinuousAlgEquiv z.f * z.e.conjContinuousAlgEquiv z.f

end
section
structure JBAlgebraMapUnitSampleOf where
  A : Type
  [nr : NormedRing A]
  [na : NormedAlgebra ℝ A]
  f : A →A[ℝ] A
  e : A ≃ₜ* A
  x : A
  u : Aˣ
noncomputable abbrev JBAlgebraMapUnitSamplePointOf (z : JBAlgebraMapUnitSampleOf) : ℝ :=
  let _ := z.nr
  let _ := z.na
  ‖(ContinuousAlgHom.Simps.apply z.f) z.x‖
noncomputable abbrev JBAlgebraMapUnitSampleBaseOf (z : JBAlgebraMapUnitSampleOf) : ℝ :=
  let _ := z.nr
  let _ := z.na
  ‖(ContinuousAlgHom.Simps.coe z.f) z.x‖
noncomputable abbrev JBAlgebraMapUnitSampleProductOf (z : JBAlgebraMapUnitSampleOf) : Prop :=
  let _ := z.nr
  let _ := z.na
  (ContinuousAlgHom.Simps.apply z.f) (z.x * (z.u : z.A)) = (ContinuousAlgHom.Simps.coe z.f) z.x * (ContinuousAlgHom.Simps.coe z.f) (z.u : z.A)
noncomputable abbrev JBAlgebraMapUnitSampleUnitOf (z : JBAlgebraMapUnitSampleOf) : Prop :=
  let _ := z.nr
  let _ := z.na
  ((Units.mapContinuousMulEquiv z.e) z.u : z.A) = z.e (z.u : z.A)
noncomputable abbrev JBAlgebraMapUnitSampleReturnOf (z : JBAlgebraMapUnitSampleOf) : Prop :=
  let _ := z.nr
  let _ := z.na
  ContinuousMulEquiv.Simps.symm_apply (G := z.Aˣ) (H := z.Aˣ) (Units.mapContinuousMulEquiv z.e) ((Units.mapContinuousMulEquiv z.e) z.u) = z.u

end
section
structure JBQuotientTransportViewOf (E : Type) [TopologicalSpace E] where
  e : E ≃ₜ E
  r : E → E → Prop
  s : E → E → Prop
  t : E → E → Prop
  h : ∀ x y, r x y ↔ s (e x) (e y)
  eq : ∀ x y, r x y ↔ t x y
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBQuotientTransportViewPointOf (z : JBQuotientTransportViewOf E) : Set E :=
  {y : E | Quot.mk z.s y = (Homeomorph.Quot.congr z.e z.h) (Quot.mk z.r z.x)}
noncomputable abbrev JBQuotientTransportViewBaseOf (z : JBQuotientTransportViewOf E) : Set E :=
  {y : E | Quot.mk z.s y = Quot.mk z.s (z.e z.x)}
noncomputable abbrev JBQuotientTransportViewReverseOf (z : JBQuotientTransportViewOf E) : Prop :=
  (Homeomorph.Quot.congr z.e z.h).symm ((Homeomorph.Quot.congr z.e z.h) (Quot.mk z.r z.x)) = Quot.mk z.r z.x
noncomputable abbrev JBQuotientTransportViewRenameOf (z : JBQuotientTransportViewOf E) : Prop :=
  (Homeomorph.Quot.congrRight z.eq) (Quot.mk z.r z.x) = Quot.mk z.t z.x
noncomputable abbrev JBQuotientTransportViewPushOf (z : JBQuotientTransportViewOf E) : Prop :=
  (Homeomorph.Quot.congrLeft (r := z.r) z.e) (Quot.mk z.r z.x) = Quot.mk (fun v w => z.r (z.e.symm v) (z.e.symm w)) (z.e z.x)

end
section
structure JBCharacterPullbackOf (E : Type) [TopologicalSpace E] where
  [cg : CommGroup E]
  [tg : IsTopologicalGroup E]
  [lc : LocallyCompactSpace E]
  f : E →ₜ* E
  g : E →ₜ* E
  χ : PontryaginDual E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCharacterPullbackPointOf (z : JBCharacterPullbackOf E) : ℂ :=
  let _ := z.cg
  let _ := z.tg
  let _ := z.lc
  (PontryaginDual.map z.f z.χ z.x : ℂ)
noncomputable abbrev JBCharacterPullbackBaseOf (z : JBCharacterPullbackOf E) : ℂ :=
  let _ := z.cg
  let _ := z.tg
  let _ := z.lc
  (z.χ (z.f z.x) : ℂ)
noncomputable abbrev JBCharacterPullbackReverseOf (z : JBCharacterPullbackOf E) : Prop :=
  let _ := z.cg
  let _ := z.tg
  let _ := z.lc
  PontryaginDual.map (z.g.comp z.f) = (PontryaginDual.map z.f).comp (PontryaginDual.map z.g)
noncomputable abbrev JBCharacterPullbackContinuousOf (z : JBCharacterPullbackOf E) : Prop :=
  let _ := z.cg
  let _ := z.tg
  let _ := z.lc
  ContinuousAt (PontryaginDual.mapHom E E) z.f
noncomputable abbrev JBCharacterPullbackProductOf (z : JBCharacterPullbackOf E) : Prop :=
  let _ := z.cg
  let _ := z.tg
  let _ := z.lc
  (PontryaginDual.mapHom E E) (z.f * z.g) = (PontryaginDual.mapHom E E) z.f * (PontryaginDual.mapHom E E) z.g

end
section
structure JBProductUnitsViewOf where
  I : Type
  i : I
  u : (I → ℝ)ˣ
  v : AddUnits (I → ℝ)
noncomputable abbrev JBProductUnitsViewPointOf (z : JBProductUnitsViewOf) : ℝ :=
  ((ContinuousMulEquiv.piUnits (M := fun _ : z.I => ℝ)) z.u z.i : ℝ)
noncomputable abbrev JBProductUnitsViewBaseOf (z : JBProductUnitsViewOf) : ℝ :=
  (z.u : z.I → ℝ) z.i
noncomputable abbrev JBProductUnitsViewInverseOf (z : JBProductUnitsViewOf) : Prop :=
  (ContinuousMulEquiv.piUnits (M := fun _ : z.I => ℝ)).symm ((ContinuousMulEquiv.piUnits (M := fun _ : z.I => ℝ)) z.u) = z.u
noncomputable abbrev JBProductUnitsViewAddOf (z : JBProductUnitsViewOf) : Prop :=
  ((ContinuousAddEquiv.piAddUnits (M := fun _ : z.I => ℝ)) z.v z.i : ℝ) = (z.v : z.I → ℝ) z.i
noncomputable abbrev JBProductUnitsViewReturnOf (z : JBProductUnitsViewOf) : Prop :=
  (ContinuousAddEquiv.piAddUnits (M := fun _ : z.I => ℝ)).symm ((ContinuousAddEquiv.piAddUnits (M := fun _ : z.I => ℝ)) z.v) = z.v

end
section
structure JBStrictGroupRangesOf (E : Type) [TopologicalSpace E] where
  [gm : Group E]
  [ga : AddGroup E]
  f : E →* E
  g : E →+ E
  hf : Topology.IsStrictMap f
  hg : Topology.IsStrictMap g
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBStrictGroupRangesPointOf (z : JBStrictGroupRangesOf E) : E :=
  let _ := z.gm
  ((ContinuousMulEquiv.quotientKerEquivRange (f := z.f) z.hf) (QuotientGroup.mk z.x) : E)
noncomputable abbrev JBStrictGroupRangesBaseOf (z : JBStrictGroupRangesOf E) : E :=
  let _ := z.gm
  z.f z.x
noncomputable abbrev JBStrictGroupRangesRecoverOf (z : JBStrictGroupRangesOf E) : Prop :=
  let _ := z.gm
  (ContinuousMulEquiv.quotientKerEquivRange (f := z.f) z.hf).symm ((ContinuousMulEquiv.quotientKerEquivRange (f := z.f) z.hf) (QuotientGroup.mk z.x)) = QuotientGroup.mk z.x
noncomputable abbrev JBStrictGroupRangesAddOf (z : JBStrictGroupRangesOf E) : Prop :=
  let _ := z.ga
  ((ContinuousAddEquiv.quotientKerEquivRange (f := z.g) z.hg) (QuotientAddGroup.mk z.x) : E) = z.g z.x
noncomputable abbrev JBStrictGroupRangesReturnOf (z : JBStrictGroupRangesOf E) : Prop :=
  let _ := z.ga
  (ContinuousAddEquiv.quotientKerEquivRange (f := z.g) z.hg).symm ((ContinuousAddEquiv.quotientKerEquivRange (f := z.g) z.hg) (QuotientAddGroup.mk z.x)) = QuotientAddGroup.mk z.x

end
section
structure JBNestedGroupTopologyOf (E : Type) [TopologicalSpace E] where
  [gm : Group E]
  [ga : AddGroup E]
  H : Subgroup E
  K : Subgroup E
  A : AddSubgroup E
  B : AddSubgroup E
  hm : H ≤ K
  ha : A ≤ B
  x : H
  y : A
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBNestedGroupTopologyPointOf (z : JBNestedGroupTopologyOf E) : E :=
  let _ := z.gm
  (((Subgroup.subgroupOfContinuousMulEquivOfLe z.hm).symm z.x : z.K) : E)
noncomputable abbrev JBNestedGroupTopologyBaseOf (z : JBNestedGroupTopologyOf E) : E :=
  let _ := z.gm
  (z.x : E)
noncomputable abbrev JBNestedGroupTopologyRecoverOf (z : JBNestedGroupTopologyOf E) : Prop :=
  let _ := z.gm
  (Subgroup.subgroupOfContinuousMulEquivOfLe z.hm) ((Subgroup.subgroupOfContinuousMulEquivOfLe z.hm).symm z.x) = z.x
noncomputable abbrev JBNestedGroupTopologyAddOf (z : JBNestedGroupTopologyOf E) : Prop :=
  let _ := z.ga
  (((AddSubgroup.addSubgroupOfContinuousAddEquivOfLe z.ha).symm z.y : z.B) : E) = (z.y : E)
noncomputable abbrev JBNestedGroupTopologyReturnOf (z : JBNestedGroupTopologyOf E) : Prop :=
  let _ := z.ga
  (AddSubgroup.addSubgroupOfContinuousAddEquivOfLe z.ha) ((AddSubgroup.addSubgroupOfContinuousAddEquivOfLe z.ha).symm z.y) = z.y

end
section ClosedFamilyUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCloFamUnVQData (C : Type) where
  D : C → Type
  [d : ∀ i, CategoryTheory.Category.{0} (D i)]
  [m : ∀ i, MonoidalCategory (D i)]
  [c : ∀ i, MonoidalClosed (D i)]
  X : ∀ i, D i
  Y : ∀ i, D i
  i : C
abbrev JFCloFamUnVQInputOf (C : Type) := JFCloFamUnVQData C
open Classical in
noncomputable abbrev JFCloFamUnVQLawOf {C : Type} (S : JFCloFamUnVQInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.c; (CategoryTheory.Pi.closedUnit S.X).app S.Y S.i = (ihom.coev (S.X S.i)).app (S.Y S.i)
end ClosedFamilyUnitValues
section ClosedFamilyCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCloFamCoVQData (C : Type) where
  D : C → Type
  [d : ∀ i, CategoryTheory.Category.{0} (D i)]
  [m : ∀ i, MonoidalCategory (D i)]
  [c : ∀ i, MonoidalClosed (D i)]
  X : ∀ i, D i
  Y : ∀ i, D i
  i : C
abbrev JFCloFamCoVQInputOf (C : Type) := JFCloFamCoVQData C
open Classical in
noncomputable abbrev JFCloFamCoVQLawOf {C : Type} (S : JFCloFamCoVQInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.c; (CategoryTheory.Pi.closedCounit S.X).app S.Y S.i = (ihom.ev (S.X S.i)).app (S.Y S.i)
end ClosedFamilyCounitValues
section FamilyIdentityReindexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFamIdReVQData (C : Type) where
  D : C → Type
  [d : ∀ i, CategoryTheory.Category.{0} (D i)]
  X : ∀ i, D i
abbrev JFFamIdReVQInputOf (C : Type) := JFFamIdReVQData C
open Classical in
noncomputable abbrev JFFamIdReVQLawOf {C : Type} (S : JFFamIdReVQInputOf C) : Prop := letI := S.d; (CategoryTheory.Pi.comapId (I := C) (C := S.D)).hom.app S.X = 𝟙 S.X
end FamilyIdentityReindexValues
section FamilyIsoAssemblyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFamIsoAsVQData (C : Type) where
  D : C → Type
  [d : ∀ i, CategoryTheory.Category.{0} (D i)]
  X : ∀ i, D i
  Y : ∀ i, D i
  e : ∀ i, X i ≅ Y i
  i : C
abbrev JFFamIsoAsVQInputOf (C : Type) := JFFamIsoAsVQData C
open Classical in
noncomputable abbrev JFFamIsoAsVQLawOf {C : Type} (S : JFFamIsoAsVQInputOf C) : Prop := letI := S.d; (CategoryTheory.Pi.isoMk (C := S.D) (X := S.X) (Y := S.Y) S.e).hom S.i = (S.e S.i).hom
end FamilyIsoAssemblyValues
section PrehypercoverRefinementIndexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPreHyReInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E.Hom F
  k : E.I₁'
abbrev JFPreHyReInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPreHyReInVQData C
open Classical in
noncomputable abbrev JFPreHyReInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPreHyReInVQInputOf C) : Prop := S.f.s₁' S.k = ⟨⟨S.f.s₀ S.k.1.1, S.f.s₀ S.k.1.2⟩, S.f.s₁ S.k.2⟩
end PrehypercoverRefinementIndexValues
section PrehypercoverMulticospanEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPreHyMuEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  i : E ≅ F
abbrev JFPreHyMuEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPreHyMuEqVQData C
open Classical in
noncomputable abbrev JFPreHyMuEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPreHyMuEqVQInputOf C) : Prop := (PreOneHypercover.equivalenceMulticospanOfIso S.i).functor = S.i.hom.mapMulticospan
end PrehypercoverMulticospanEquivalenceValues
section PrehypercoverIntersectionProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPreHyInPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  [h : HasPullbacks C]
abbrev JFPreHyInPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPreHyInPrVQData C
open Classical in
noncomputable abbrev JFPreHyInPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPreHyInPrVQInputOf C) : Prop := letI := S.h; (S.E.interFst S.F).toHom = S.E.toPreZeroHypercover.interFst S.F.toPreZeroHypercover ∧ (S.E.interSnd S.F).toHom = S.E.toPreZeroHypercover.interSnd S.F.toPreZeroHypercover
end PrehypercoverIntersectionProjectionValues
section PrehypercoverDegreeZeroValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPreHyDeZeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E ⟶ F
abbrev JFPreHyDeZeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPreHyDeZeVQData C
open Classical in
noncomputable abbrev JFPreHyDeZeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPreHyDeZeVQInputOf C) : Prop := PreOneHypercover.oneToZero.map S.f = S.f.toHom
end PrehypercoverDegreeZeroValues
section PrecoverIndexEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoInEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  F : PreZeroHypercover.{0} X
  e : E ≅ F
  i : E.I₀
abbrev JFPrCoInEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoInEqVQData C
open Classical in
noncomputable abbrev JFPrCoInEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoInEqVQInputOf C) : Prop := PreZeroHypercover.equivOfIso S.e S.i = S.e.hom.s₀ S.i
end PrecoverIndexEquivalenceValues
section PrecoverIntersectionLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoInLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  F : PreZeroHypercover.{0} X
  G : PreZeroHypercover.{0} X
  [h : HasPullbacks C]
  f : G.Hom E
  g : G.Hom F
  i : G.I₀
abbrev JFPrCoInLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoInLiVQData C
open Classical in
noncomputable abbrev JFPrCoInLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoInLiVQInputOf C) : Prop := letI := S.h; (PreZeroHypercover.interLift S.f S.g).s₀ S.i = (S.f.s₀ S.i, S.g.s₀ S.i)
end PrecoverIntersectionLiftValues
section PrecoverIndexRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoInReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  I : Type
  f : I → E.I₀
  i : I
abbrev JFPrCoInReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoInReVQData C
open Classical in
noncomputable abbrev JFPrCoInReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoInReVQInputOf C) : Prop := (S.E.restrictIndexHom S.f).s₀ S.i = S.f S.i
end PrecoverIndexRestrictionValues
section PrecoverSumLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoSuLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  F : PreZeroHypercover.{0} X
  G : PreZeroHypercover.{0} X
  f : E.Hom G
  g : F.Hom G
  i : E.I₀
  j : F.I₀
abbrev JFPrCoSuLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoSuLiVQData C
open Classical in
noncomputable abbrev JFPrCoSuLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoSuLiVQInputOf C) : Prop := let t := PreZeroHypercover.sumLift S.f S.g; t.s₀ ((S.E.sumInl S.F).s₀ S.i) = S.f.s₀ S.i ∧ t.s₀ ((S.E.sumInr S.F).s₀ S.j) = S.g.s₀ S.j
end PrecoverSumLiftValues
section PrecoverPullbackSectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoPuSeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  [h : E.HasPullbacks]
  P : Cᵒᵖ ⥤ Type
  x : (E.toPreOneHypercover.multicospanIndex P).sections
abbrev JFPrCoPuSeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoPuSeVQData C
open Classical in
noncomputable abbrev JFPrCoPuSeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoPuSeVQInputOf C) : Prop := letI := S.h; (S.E.sectionsEquivOfHasPullbacks S.P S.x).val = S.x.val
end PrecoverPullbackSectionValues
section PrecoverSaturatedSectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoSaSeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  P : Cᵒᵖ ⥤ Type
  x : (E.saturate.multicospanIndex P).sections
abbrev JFPrCoSaSeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoSaSeVQData C
open Classical in
noncomputable abbrev JFPrCoSaSeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoSaSeVQInputOf C) : Prop := (S.E.sectionsSaturateEquiv S.P S.x).val = S.x.val
end PrecoverSaturatedSectionValues
section PrecoverPresieveMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoPrMeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  P : PreZeroHypercoverFamily C
  h : P E
abbrev JFPrCoPrMeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoPrMeVQData C
open Classical in
noncomputable abbrev JFPrCoPrMeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoPrMeVQInputOf C) : Prop := S.P.presieve S.E.presieve₀
end PrecoverPresieveMembership
section ZeroHypercoverIsoComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeHyIsoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : J.ZeroHypercover.{0} X
  F : J.ZeroHypercover.{0} X
  i : E.toPreZeroHypercover ≅ F.toPreZeroHypercover
abbrev JFZeHyIsoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeHyIsoCoVQData C
open Classical in
noncomputable abbrev JFZeHyIsoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHyIsoCoVQInputOf C) : Prop := (Precoverage.ZeroHypercover.isoMk (E := S.E) (F := S.F) S.i).hom = S.i.hom
end ZeroHypercoverIsoComponentValues
section ZeroHypercoverFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeHyFuVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : Precoverage C
  X : C
  E : J.ZeroHypercover.{0} X
  F : C ⥤ D
  K : Precoverage D
  h : J ≤ K.comap F
  i : E.I₀
abbrev JFZeHyFuVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeHyFuVaVQData C
open Classical in
noncomputable abbrev JFZeHyFuVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHyFuVaVQInputOf C) : Prop := letI := S.d; (Precoverage.ZeroHypercover.map S.F S.E S.h).f S.i = S.F.map (S.E.f S.i)
end ZeroHypercoverFunctorValues
section ZeroHypercoverLeftPullbackValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeHyLePuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : J.ZeroHypercover.{0} X
  [h : J.IsStableUnderBaseChange]
  [a : HasPullbacks C]
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  i : E.I₀
abbrev JFZeHyLePuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeHyLePuVQData C
open Classical in
noncomputable abbrev JFZeHyLePuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHyLePuVQInputOf C) : Prop := letI := S.h; letI := S.a; (S.E.pullbackCoverOfLeft S.f S.g).X S.i = pullback (S.E.f S.i ≫ S.f) S.g
end ZeroHypercoverLeftPullbackValues
section ZeroHypercoverPullbackArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeHyPuArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : J.ZeroHypercover.{0} X
  [h : J.IsStableUnderBaseChange]
  [a : HasPullbacks C]
  Y : C
  f : Y ⟶ X
  i : E.I₀
abbrev JFZeHyPuArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeHyPuArVQData C
open Classical in
noncomputable abbrev JFZeHyPuArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHyPuArVQInputOf C) : Prop := letI := S.h; letI := S.a; (Precoverage.ZeroHypercover.pullback₂ S.f S.E).f S.i = pullback.snd (S.E.f S.i) S.f
end ZeroHypercoverPullbackArrowValues
section ZeroHypercoverSmallRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeHySmReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : J.ZeroHypercover.{1} X
  [h : Precoverage.ZeroHypercover.Small.{0} E]
abbrev JFZeHySmReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeHySmReVQData C
open Classical in
noncomputable abbrev JFZeHySmReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHySmReVQInputOf C) : Prop := letI := S.h; (Precoverage.ZeroHypercover.restrictIndexOfSmall S.E : S.J.ZeroHypercover.{0} S.X).toPreZeroHypercover = S.E.toPreZeroHypercover.restrictIndex (Precoverage.ZeroHypercover.Small.restrictFun S.E)
end ZeroHypercoverSmallRestrictionValues
section ZeroHypercoverSingletonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeHySiVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  Y : C
  f : Y ⟶ X
  h : Presieve.singleton f ∈ J X
abbrev JFZeHySiVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeHySiVaVQData C
open Classical in
noncomputable abbrev JFZeHySiVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHySiVaVQInputOf C) : Prop := ((Precoverage.ZeroHypercover.singleton (J := S.J) S.f S.h : S.J.ZeroHypercover.{0} S.X)).f PUnit.unit = S.f
end ZeroHypercoverSingletonValues
section ImageSievePreimageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFImSiPreVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  P : Cᵒᵖ ⥤ Type
  Q : Cᵒᵖ ⥤ Type
  α : P ⟶ Q
  x : Q.obj (op X)
  Y : C
  f : Y ⟶ X
  h : Presheaf.imageSieve α x f
abbrev JFImSiPreVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFImSiPreVaVQData C
open Classical in
noncomputable abbrev JFImSiPreVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImSiPreVaVQInputOf C) : Prop := S.α.app (op S.Y) (Presheaf.localPreimage S.α S.x S.f S.h) = S.Q.map S.f.op S.x
end ImageSievePreimageValues
section PresievePullbackFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPreSiPuFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  P : Cᵒᵖ ⥤ Type
  R : Sieve X
  x : Presieve.FamilyOfElements P R.arrows
  Y : C
  Z : C
  f : Y ⟶ X
  g : Z ⟶ Y
  h : R.pullback f g
abbrev JFPreSiPuFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPreSiPuFaVQData C
open Classical in
noncomputable abbrev JFPreSiPuFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPreSiPuFaVQInputOf C) : Prop := Presieve.FamilyOfElements.pullback (S := S.R) S.f S.x S.g S.h = S.x (S.g ≫ S.f) S.h
end PresievePullbackFamilyValues
section YonedaSheafConditionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoShCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  P : Cᵒᵖ ⥤ Type
  R : Sieve X
abbrev JFYoShCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoShCoVaVQData C
open Classical in
noncomputable abbrev JFYoShCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoShCoVaVQInputOf C) : Prop := Presieve.IsSheafFor S.P S.R.arrows ↔ Presieve.YonedaSheafCondition S.P S.R
end YonedaSheafConditionValues
section PresieveCategoryArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPreSiCaArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  R : Presieve X
  f : Y ⟶ X
  h : R f
abbrev JFPreSiCaArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPreSiCaArVQData C
open Classical in
noncomputable abbrev JFPreSiCaArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPreSiCaArVQInputOf C) : Prop := (S.R.categoryMk S.f S.h).obj.hom = S.f
end PresieveCategoryArrowValues
section GeneratedSieveFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGeSiFaVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  P : Cᵒᵖ ⥤ Type
  R : Presieve X
  x : Presieve.FamilyOfElements P R
  h : x.Compatible
abbrev JFGeSiFaVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGeSiFaVaVQData C
open Classical in
noncomputable abbrev JFGeSiFaVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGeSiFaVaVQInputOf C) : Prop := (Presieve.compatibleEquivGenerateSieveCompatible (P := S.P) (R := S.R) ⟨S.x, S.h⟩).val = S.x.sieveExtend
end GeneratedSieveFamilyValues
section RepresentableCoconeFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCoFaVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  R : Presieve X
  s : Cocone (Presieve.diagram R)
  f : Y ⟶ X
  h : R f
abbrev JFReCoFaVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCoFaVaVQData C
open Classical in
noncomputable abbrev JFReCoFaVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCoFaVaVQInputOf C) : Prop := Presieve.yonedaFamilyOfElements_fromCocone S.R S.s S.f S.h = S.s.ι.app (S.R.categoryMk S.f S.h)
end RepresentableCoconeFamilyValues
section RightFractionConversionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiFrCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  [h : W.HasLeftCalculusOfFractions]
  X : C
  Y : C
  f : W.RightFraction X Y
abbrev JFRiFrCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiFrCoVaVQData C
open Classical in
noncomputable abbrev JFRiFrCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiFrCoVaVQInputOf C) : Prop := letI := S.h; S.f.f ≫ S.f.leftFraction.s = S.f.s ≫ S.f.leftFraction.f
end RightFractionConversionValues
section MorphismPropertyQuotientValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoPrQuVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  R : HomRel C
  [a : HomRel.IsStableUnderPrecomp R]
  [b : HomRel.IsStableUnderPostcomp R]
  [h : W.HasQuotient R]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFMoPrQuVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoPrQuVaVQData C
open Classical in
noncomputable abbrev JFMoPrQuVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoPrQuVaVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.h; S.W.quotient S.R ((CategoryTheory.Quotient.functor S.R).map S.f) ↔ S.W S.f
end MorphismPropertyQuotientValues
section HorizontalNaturalIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHorNaIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : C ⥤ D
  H : D ⥤ E
  I : D ⥤ E
  i : F ≅ G
  j : H ≅ I
abbrev JFHorNaIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHorNaIsoVQData C
open Classical in
noncomputable abbrev JFHorNaIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHorNaIsoVQInputOf C) : Prop := letI := S.d; letI := S.e; (NatIso.hcomp S.i S.j).hom = NatTrans.hcomp S.i.hom S.j.hom
end HorizontalNaturalIsoValues
section ElementsProjectionNaturalityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFElPrNaVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  α : F ⟶ G
  X : F.Elements
abbrev JFElPrNaVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFElPrNaVaVQData C
open Classical in
noncomputable abbrev JFElPrNaVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElPrNaVaVQInputOf C) : Prop := S.α.mapElementsCompπIso.hom.app S.X = 𝟙 S.X.1
end ElementsProjectionNaturalityValues
section ElementsCostructuredNaturalityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFElCoNaVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  α : F ⟶ G
  X : F.Elementsᵒᵖ
abbrev JFElCoNaVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFElCoNaVaVQData C
open Classical in
noncomputable abbrev JFElCoNaVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElCoNaVaVQInputOf C) : Prop := (S.α.mapElementsOpCompToCostructuredArrowIso.hom.app S.X).left = 𝟙 _
end ElementsCostructuredNaturalityValues
section QuotientNaturalIsoLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuNaIsoLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : HomRel C
  F : CategoryTheory.Quotient R ⥤ D
  G : CategoryTheory.Quotient R ⥤ D
  i : CategoryTheory.Quotient.functor R ⋙ F ≅ CategoryTheory.Quotient.functor R ⋙ G
abbrev JFQuNaIsoLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuNaIsoLiVQData C
open Classical in
noncomputable abbrev JFQuNaIsoLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuNaIsoLiVQInputOf C) : Prop := letI := S.d; (CategoryTheory.Quotient.natIsoLift S.R S.i).hom = CategoryTheory.Quotient.natTransLift S.R S.i.hom
end QuotientNaturalIsoLiftValues
section QuiverMorphismRebundlingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuMoReVaVQInputOf where
  V : Type
  [v : Quiver.{0} V]
  W : Type
  [w : Quiver.{0} W]
  F : Prefunctor V W
open Classical in
noncomputable abbrev JFQuMoReVaVQLawOf (S : JFQuMoReVaVQInputOf) : Prop := letI := S.v; letI := S.w; Prefunctor.ofQuivHom S.F.toQuivHom = S.F
end QuiverMorphismRebundlingValues
section QuiverIsoEdgeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuIsoEdVaVQInputOf where
  V : Quiv.{0,0}
  W : Quiv.{0,0}
  i : V ≅ W
  X : V
  Y : V
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFQuIsoEdVaVQLawOf (S : JFQuIsoEdVaVQInputOf) : Prop := Quiv.equivOfIso S.i S.X = S.i.hom.obj S.X ∧ Quiv.homEquivOfIso S.i S.f = S.i.hom.map S.f
end QuiverIsoEdgeValues
section FreeQuiverLiftVertexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrQuLiVeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [q : Quiver.{0} V]
  F : Prefunctor V C
  X : V
abbrev JFFrQuLiVeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrQuLiVeVQData C
open Classical in
noncomputable abbrev JFFrQuLiVeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrQuLiVeVQInputOf C) : Prop := letI := S.q; (Quiv.lift S.F).obj S.X = S.F.obj S.X
end FreeQuiverLiftVertexValues
section QuiverFreeAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuFrAdjVQInputOf where
  V : Quiv.{0,0}
  X : V
  Y : V
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFQuFrAdjVQLawOf (S : JFQuFrAdjVQInputOf) : Prop := (Quiv.adj.unit.app S.V).map S.f = Quiver.Hom.toPath S.f
end QuiverFreeAdjunctionValues
section CartesianLiftProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCarLiPrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  a : F.obj ⟨op X⟩
  Y : C
  f : Y ⟶ X
abbrev JFCarLiPrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCarLiPrVaVQData C
open Classical in
noncomputable abbrev JFCarLiPrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCarLiPrVaVQInputOf C) : Prop := (Pseudofunctor.CoGrothendieck.cartesianLift (F := S.F) S.a S.f).base = S.f
end CartesianLiftProjectionValues
section CartesianLiftFactorProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCarLiFaPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  a : F.obj ⟨op X⟩
  Y : C
  f : Y ⟶ X
  B : Pseudofunctor.CoGrothendieck F
  g : B.base ⟶ Y
  t : B ⟶ ⟨X, a⟩
  [h : Functor.IsHomLift (Pseudofunctor.CoGrothendieck.forget F) (g ≫ f) t]
abbrev JFCarLiFaPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCarLiFaPrVQData C
open Classical in
noncomputable abbrev JFCarLiFaPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCarLiFaPrVQInputOf C) : Prop := letI := S.h; (Pseudofunctor.CoGrothendieck.homCartesianLift (F := S.F) (a := S.a) S.f S.g S.t).base = S.g
end CartesianLiftFactorProjectionValues
section GrothendieckFiberInclusionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGroFiInCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  a : F.obj ⟨op X⟩
abbrev JFGroFiInCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGroFiInCoVQData C
open Classical in
noncomputable abbrev JFGroFiInCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroFiInCoVQInputOf C) : Prop := (Pseudofunctor.CoGrothendieck.compIso S.F S.X).hom.app S.a = 𝟙 S.X
end GrothendieckFiberInclusionComponents
section DescentTransitionIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDesTrIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  X : C
  I : Type
  Y : I → C
  f : ∀ i, Y i ⟶ X
  D : F.DescentData f
  Z : C
  q : Z ⟶ X
  i : I
  j : I
  g : Z ⟶ Y i
  h : Z ⟶ Y j
  u : g ≫ f i = q
  w : h ≫ f j = q
abbrev JFDesTrIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDesTrIsoVQData C
open Classical in
noncomputable abbrev JFDesTrIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDesTrIsoVQInputOf C) : Prop := (S.D.iso S.q S.g S.h S.u S.w).hom = S.D.hom S.q S.g S.h S.u S.w
end DescentTransitionIsoValues
section PseudoObjectPropertyInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPseObPrInVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  F : Pseudofunctor C Cat.{0,0}
  P : F.ObjectProperty
  [h : P.IsClosedUnderMapObj]
  X : C
abbrev JFPseObPrInVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPseObPrInVQData C
open Classical in
noncomputable abbrev JFPseObPrInVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPseObPrInVQInputOf C) : Prop := letI := S.h; (S.P.ι.app S.X).toFunctor = (S.P.prop (X := S.X)).ι
end PseudoObjectPropertyInclusionValues
section PseudoStrongModificationRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
structure JFPsStMiReVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : Pseudofunctor.StrongTrans F G
  θ : Pseudofunctor.StrongTrans F G
  Γ : Pseudofunctor.StrongTrans.Modification η θ
abbrev JFPsStMiReVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsStMiReVQData C
open Classical in
noncomputable abbrev JFPsStMiReVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsStMiReVQInputOf C) : Prop := letI := S.d; Pseudofunctor.StrongTrans.Modification.mkOfOplax (η := S.η) (θ := S.θ) (Pseudofunctor.StrongTrans.Modification.toOplax S.Γ) = S.Γ ∧ (Pseudofunctor.StrongTrans.Modification.equivOplax (η := S.η) (θ := S.θ)).symm S.Γ = Pseudofunctor.StrongTrans.Modification.toOplax S.Γ
end PseudoStrongModificationRecovery
section PseudofunctorAdjunctionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsAdjUnVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  a : Bicategory.Adjunction f g
abbrev JFPsAdjUnVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsAdjUnVQData C
open Classical in
noncomputable abbrev JFPsAdjUnVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsAdjUnVQInputOf C) : Prop := letI := S.d; (S.F.mapAdjunction S.a).unit = (S.F.mapId S.X).inv ≫ S.F.map₂ S.a.unit ≫ (S.F.mapComp S.f S.g).hom
end PseudofunctorAdjunctionUnitValues
section CoalgebraDescentComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoaDeCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) (Bicategory.Adj Cat.{0,0})
  X : C
  Y : C
  f : Y ⟶ X
  A : (F.obj ⟨op X⟩).obj
abbrev JFCoaDeCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoaDeCoVQData C
open Classical in
noncomputable abbrev JFCoaDeCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoaDeCoVQInputOf C) : Prop := (S.F.toDescentDataAsCoalgebraCompCoalgebraEquivalenceFunctorIso Unit S.f).hom.app S.A = 𝟙 _
end CoalgebraDescentComparisonValues
section SheafMorphismEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShMoEqVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  F : Sheaf J A
  G : Sheaf J A
  f : F ⟶ G
abbrev JFShMoEqVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShMoEqVaVQData C
open Classical in
noncomputable abbrev JFShMoEqVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShMoEqVaVQInputOf C) : Prop := letI := S.a; Sheaf.homEquiv S.f = S.f.hom
end SheafMorphismEquivalenceValues
section SliceSheafPushforwardValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlShPuVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  P : Sheaf J A
  X : C
  Y : C
  f : X ⟶ Y
  U : Over X
abbrev JFSlShPuVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlShPuVaVQData C
open Classical in
noncomputable abbrev JFSlShPuVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlShPuVaVQInputOf C) : Prop := letI := S.a; (S.P.pushforwardOverMapIso S.f).hom.hom.app (op S.U) = 𝟙 _
end SliceSheafPushforwardValues
section GlobalSectionRepresentabilityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeReVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasWeakSheafify J (Type 0)]
  [g : HasGlobalSectionsFunctor J (Type 0)]
  P : Sheaf J (Type 0)
  Q : Sheaf J (Type 0)
  f : P ⟶ Q
  x : (Sheaf.Γ J (Type 0)).obj P
abbrev JFGlSeReVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeReVaVQData C
open Classical in
noncomputable abbrev JFGlSeReVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeReVaVQInputOf C) : Prop := letI := S.h; letI := S.g; Sheaf.ΓObjEquivHom S.J S.Q Unit ((Sheaf.Γ S.J _).map S.f S.x) = Sheaf.ΓObjEquivHom S.J S.P Unit S.x ≫ S.f
end GlobalSectionRepresentabilityValues
section GlobalSectionFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeFaVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasWeakSheafify J (Type 0)]
  [g : HasGlobalSectionsFunctor J (Type 0)]
  P : Sheaf J (Type 0)
  Q : Sheaf J (Type 0)
  f : P ⟶ Q
  x : (Sheaf.Γ J (Type 0)).obj P
abbrev JFGlSeFaVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeFaVaVQData C
open Classical in
noncomputable abbrev JFGlSeFaVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeFaVaVQInputOf C) : Prop := letI := S.h; letI := S.g; Sheaf.ΓObjEquivSections S.J S.Q ((Sheaf.Γ S.J _).map S.f S.x) = (Functor.sectionsFunctor _).map S.f.hom (Sheaf.ΓObjEquivSections S.J S.P S.x)
end GlobalSectionFamilyValues
section SieveInclusionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiInArVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  U : Sieve X
  V : Sieve X
  h : U ≤ V
  Y : C
  f : Y ⟶ X
  g : U f
abbrev JFSiInArVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiInArVaVQData C
open Classical in
noncomputable abbrev JFSiInArVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiInArVaVQInputOf C) : Prop := ((Sieve.natTransOfLe S.h).app (op S.Y) ⟨S.f, S.g⟩).val = S.f ∧ ((Sieve.uliftNatTransOfLe.{0} S.h).app (op S.Y) (ULift.up ⟨S.f,S.g⟩)).down.val = S.f
end SieveInclusionArrowValues
section LiftedSubfunctorSieveMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiSuSiMeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  R : Cᵒᵖ ⥤ Type
  f : R ⟶ uliftYoneda.{0}.obj X
  Y : C
  t : R.obj (op Y)
abbrev JFLiSuSiMeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiSuSiMeVQData C
open Classical in
noncomputable abbrev JFLiSuSiMeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiSuSiMeVQInputOf C) : Prop := Sieve.sieveOfUliftSubfunctor S.f (S.f.app (op S.Y) S.t).down
end LiftedSubfunctorSieveMembership
section ShiftFamilyEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaEvVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : AddMonoid A]
  [u : HasShift D A]
  F : SingleFunctors C D A
  G : SingleFunctors C D A
  f : F ⟶ G
  i : A
abbrev JFShFaEvVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaEvVaVQData C
open Classical in
noncomputable abbrev JFShFaEvVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaEvVaVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.u; (SingleFunctors.evaluation C S.D S.i).map S.f = S.f.hom S.i
end ShiftFamilyEvaluationValues
section ShiftFamilyIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaIsoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : AddMonoid A]
  [u : HasShift D A]
  F : SingleFunctors C D A
  G : SingleFunctors C D A
  e : ∀ i, F.functor i ≅ G.functor i
  h : ∀ n i j (p : n + i = j), (F.shiftIso n i j p).hom ≫ (e i).hom = Functor.whiskerRight (e j).hom (shiftFunctor D n) ≫ (G.shiftIso n i j p).hom
  i : A
abbrev JFShFaIsoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaIsoVaVQData C
open Classical in
noncomputable abbrev JFShFaIsoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaIsoVaVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.u; (SingleFunctors.isoMk (F := S.F) (G := S.G) S.e S.h).hom.hom S.i = (S.e S.i).hom
end ShiftFamilyIsoValues
section ShiftFamilyPostcompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaPoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  A : Type
  [a : AddMonoid A]
  [u : HasShift D A]
  [v : HasShift E A]
  G : D ⥤ E
  [g : G.CommShift A]
  F : SingleFunctors C D A
  H : SingleFunctors C D A
  f : F ⟶ H
  i : A
abbrev JFShFaPoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaPoVaVQData C
open Classical in
noncomputable abbrev JFShFaPoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaPoVaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.u; letI := S.v; letI := S.g; ((SingleFunctors.postcompFunctor C S.A S.G).map S.f).hom S.i = Functor.whiskerRight (S.f.hom S.i) S.G
end ShiftFamilyPostcompositionValues
section ShiftFamilyAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaAsVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  A : Type
  [a : AddMonoid A]
  [u : HasShift D A]
  [v : HasShift E A]
  G : D ⥤ E
  [g : G.CommShift A]
  [b' : HasShift B A]
  F : SingleFunctors C D A
  H : E ⥤ B
  [h : H.CommShift A]
  i : A
abbrev JFShFaAsVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaAsVaVQData C
open Classical in
noncomputable abbrev JFShFaAsVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaAsVaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; letI := S.a; letI := S.u; letI := S.v; letI := S.g; letI := S.b'; letI := S.h; (S.F.postcompPostcompIso S.G S.H).hom.hom S.i = (Functor.associator (S.F.functor S.i) S.G S.H).hom
end ShiftFamilyAssociatorValues
section ShiftFamilyPostcompositionIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaPoIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  A : Type
  [a : AddMonoid A]
  [u : HasShift D A]
  [v : HasShift E A]
  G : D ⥤ E
  [g : G.CommShift A]
  F : SingleFunctors C D A
  H : D ⥤ E
  [h : H.CommShift A]
  e' : G ≅ H
  [t : NatTrans.CommShift e'.hom A]
  i : A
abbrev JFShFaPoIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaPoIsoVQData C
open Classical in
noncomputable abbrev JFShFaPoIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaPoIsoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.u; letI := S.v; letI := S.g; letI := S.h; letI := S.t; (S.F.postcompIsoOfIso S.e').hom.hom S.i = Functor.whiskerLeft (S.F.functor S.i) S.e'.hom
end ShiftFamilyPostcompositionIsoValues
section ShiftFamilyLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaLiVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  A : Type
  [a : AddMonoid A]
  [u : HasShift D A]
  [v : HasShift E A]
  G : D ⥤ E
  [g : G.CommShift A]
  [l : G.Full]
  [t : G.Faithful]
  F : SingleFunctors C E A
  P : A → C ⥤ D
  h : ∀ i, P i ⋙ G ≅ F.functor i
  i : A
abbrev JFShFaLiVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaLiVaVQData C
open Classical in
noncomputable abbrev JFShFaLiVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaLiVaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.u; letI := S.v; letI := S.g; letI := S.l; letI := S.t; (SingleFunctors.liftPostcompIso (F := S.F) (G := S.G) (Φ := S.P) S.h).hom.hom S.i = (S.h S.i).hom
end ShiftFamilyLiftValues
section DifferenceFunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDifFuArVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Group G]
  f : C → G
  X : C
  Y : C
  t : X ⟶ Y
abbrev JFDifFuArVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDifFuArVaVQData C
open Classical in
noncomputable abbrev JFDifFuArVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDifFuArVaVQInputOf C) : Prop := letI := S.g; (SingleObj.differenceFunctor S.f).map S.t = S.f S.Y * (S.f S.X)⁻¹
end DifferenceFunctorArrowValues
section SingleObjectMapHomValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiObMaHoVQInputOf where
  M : Type
  [m : Monoid M]
  N : Type
  [n : Monoid N]
  f : M →* N
  x : M
open Classical in
noncomputable abbrev JFSiObMaHoVQLawOf (S : JFSiObMaHoVQInputOf) : Prop := letI := S.m; letI := S.n; (SingleObj.mapHom S.M S.N S.f).map (X := SingleObj.star S.M) (Y := SingleObj.star S.M) S.x = S.f S.x
end SingleObjectMapHomValues
section SingleObjectTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiObTrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Type
  [m : Monoid M]
  F : SingleObj M ⥤ C
  G : SingleObj M ⥤ C
  u : F.obj (SingleObj.star M) ⟶ G.obj (SingleObj.star M)
  h : ∀ a : M, F.map a ≫ u = u ≫ G.map a
abbrev JFSiObTrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiObTrVaVQData C
open Classical in
noncomputable abbrev JFSiObTrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiObTrVaVQInputOf C) : Prop := letI := S.m; (SingleObj.natTrans (F := S.F) (G := S.G) S.u S.h).app (SingleObj.star S.M) = S.u
end SingleObjectTransformationValues
section SquareCornerEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqCrEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Square C
  Y : Square C
  f : X ⟶ Y
abbrev JFSqCrEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqCrEvVQData C
open Classical in
noncomputable abbrev JFSqCrEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqCrEvVQInputOf C) : Prop := (Square.evaluation₁ (C := C)).map S.f = S.f.τ₁ ∧ (Square.evaluation₂ (C := C)).map S.f = S.f.τ₂ ∧ (Square.evaluation₃ (C := C)).map S.f = S.f.τ₃ ∧ (Square.evaluation₄ (C := C)).map S.f = S.f.τ₄
end SquareCornerEvaluationValues
section SquareFunctorMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqFuMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  α : F ⟶ G
  X : Square C
abbrev JFSqFuMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqFuMaVQData C
open Classical in
noncomputable abbrev JFSqFuMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqFuMaVQInputOf C) : Prop := letI := S.d; (((Square.mapFunctor (C := C) (D := S.D)).map S.α).app S.X).τ₁ = S.α.app S.X.X₁
end SquareFunctorMapValues
section StrictPseudofunctorUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrPsUnVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  [u : Bicategory.Strict C]
  [v : Bicategory.Strict D]
  F : StrictPseudofunctor C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFStrPsUnVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStrPsUnVQData C
open Classical in
noncomputable abbrev JFStrPsUnVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStrPsUnVQInputOf C) : Prop := letI := S.d; letI := S.u; letI := S.v; S.F.toFunctor.map S.f = S.F.map S.f
end StrictPseudofunctorUnderlyingValues
section StrictlyUnitaryIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStUnIdVaVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : StrictlyUnitaryLaxFunctor C D
  X : C
abbrev JFStUnIdVaVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStUnIdVaVQData C
open Classical in
noncomputable abbrev JFStUnIdVaVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStUnIdVaVQInputOf C) : Prop := letI := S.d; (S.F.mapIdIso S.X).hom = S.F.mapId S.X
end StrictlyUnitaryIdentityValues
section StructuredArrowCostructuredValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStArCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  A : (StructuredArrow (op X) F.op)ᵒᵖ
abbrev JFStArCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStArCoVaVQData C
open Classical in
noncomputable abbrev JFStArCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArCoVaVQInputOf C) : Prop := letI := S.d; ((StructuredArrow.toCostructuredArrow' S.F S.X).obj S.A).hom = S.A.unop.hom.unop
end StructuredArrowCostructuredValues
section SubfunctorSectionFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFuSeFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  G : Subfunctor F
  X : Cᵒᵖ
  x : F.obj X
  Y : C
  f : Y ⟶ X.unop
  h : G.sieveOfSection x f
abbrev JFSuFuSeFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFuSeFaVQData C
open Classical in
noncomputable abbrev JFSuFuSeFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFuSeFaVQInputOf C) : Prop := (S.G.familyOfElementsOfSection S.x S.f S.h).val = S.F.map S.f.op S.x
end SubfunctorSectionFamilyValues
section SubfunctorPreimageArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFuPrArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  U : Subfunctor G
  α : F ⟶ G
  X : C
  x : (U.preimage α).toFunctor.obj X
abbrev JFSuFuPrArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFuPrArVQData C
open Classical in
noncomputable abbrev JFSuFuPrArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFuPrArVQInputOf C) : Prop := ((S.U.fromPreimage S.α).app S.X S.x).val = S.α.app S.X S.x.val
end SubfunctorPreimageArrowValues
section SubfunctorOrderIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFuOrIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  U : Subfunctor F
abbrev JFSuFuOrIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFuOrIsoVQData C
open Classical in
noncomputable abbrev JFSuFuOrIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFuOrIsoVQInputOf C) : Prop := Subfunctor.orderIsoSubobject S.F S.U = Subobject.mk S.U.ι
end SubfunctorOrderIsoValues
section SumFunctorLeftComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFuLeCvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⊕ D ⥤ E
  X : C
abbrev JFSuFuLeCvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFuLeCvVQData C
open Classical in
noncomputable abbrev JFSuFuLeCvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFuLeCvVQInputOf C) : Prop := letI := S.d; letI := S.e; ((CategoryTheory.Sum.functorEquivFunctorCompFstIso (A := C) (A' := S.D) (B := S.E)).hom.app S.F).app S.X = 𝟙 _
end SumFunctorLeftComparisonValues
section SumFunctorRightComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFuRiCvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⊕ D ⥤ E
  X : D
abbrev JFSuFuRiCvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFuRiCvVQData C
open Classical in
noncomputable abbrev JFSuFuRiCvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFuRiCvVQInputOf C) : Prop := letI := S.d; letI := S.e; ((CategoryTheory.Sum.functorEquivFunctorCompSndIso (A := C) (A' := S.D) (B := S.E)).hom.app S.F).app S.X = 𝟙 _
end SumFunctorRightComparisonValues
section InverseSumFunctorLeftComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInvSuFuLeCvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  G : D ⥤ E
  X : C
abbrev JFInvSuFuLeCvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInvSuFuLeCvVQData C
open Classical in
noncomputable abbrev JFInvSuFuLeCvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInvSuFuLeCvVQInputOf C) : Prop := letI := S.d; letI := S.e; ((CategoryTheory.Sum.functorEquivInverseCompWhiskeringLeftInlIso (A := C) (A' := S.D) (B := S.E)).hom.app (S.F,S.G)).app S.X = 𝟙 _
end InverseSumFunctorLeftComparisonValues
section InverseSumFunctorRightComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInvSuFuRiCvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  G : D ⥤ E
  X : D
abbrev JFInvSuFuRiCvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInvSuFuRiCvVQData C
open Classical in
noncomputable abbrev JFInvSuFuRiCvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInvSuFuRiCvVQInputOf C) : Prop := letI := S.d; letI := S.e; ((CategoryTheory.Sum.functorEquivInverseCompWhiskeringLeftInrIso (A := C) (A' := S.D) (B := S.E)).hom.app (S.F,S.G)).app S.X = 𝟙 _
end InverseSumFunctorRightComparisonValues
section TwoSquareLeftWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwoSqLeWhVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  T : C ⥤ D
  L : C ⥤ B
  R : D ⥤ E
  H : B ⥤ E
  w : TwoSquare T L R H
  L' : C ⥤ B
  α : L ⟶ L'
abbrev JFTwoSqLeWhVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwoSqLeWhVQData C
open Classical in
noncomputable abbrev JFTwoSqLeWhVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwoSqLeWhVQInputOf C) : Prop := letI := S.d; letI := S.b; letI := S.e; (S.w.whiskerLeft S.α).natTrans = S.w.natTrans ≫ Functor.whiskerRight S.α S.H
end TwoSquareLeftWhiskerValues
section TwoSquareRightWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwoSqRiWhVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  T : C ⥤ D
  L : C ⥤ B
  R : D ⥤ E
  H : B ⥤ E
  w : TwoSquare T L R H
  R' : D ⥤ E
  α : R' ⟶ R
abbrev JFTwoSqRiWhVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwoSqRiWhVQData C
open Classical in
noncomputable abbrev JFTwoSqRiWhVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwoSqRiWhVQInputOf C) : Prop := letI := S.d; letI := S.b; letI := S.e; (S.w.whiskerRight S.α).natTrans = Functor.whiskerLeft S.T S.α ≫ S.w.natTrans
end TwoSquareRightWhiskerValues
section ThinSkeletonBifunctorRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkBiFuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D ⥤ E
  X : C
  Y : D
abbrev JFThSkBiFuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkBiFuVQData C
open Classical in
noncomputable abbrev JFThSkBiFuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkBiFuVQInputOf C) : Prop := letI := S.d; letI := S.e; ((ThinSkeleton.map₂ S.F).obj ((toThinSkeleton C).obj S.X)).obj ((toThinSkeleton S.D).obj S.Y) = (toThinSkeleton S.E).obj ((S.F.obj S.X).obj S.Y)
end ThinSkeletonBifunctorRepresentatives
section SkeletonComparisonTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkeCoTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSkeCoTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkeCoTrVQData C
open Classical in
noncomputable abbrev JFSkeCoTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkeCoTrVQInputOf C) : Prop := let i := fromSkeletonToSkeletonIso S.X; let j := fromSkeletonToSkeletonIso S.Y; i.inv ≫ (i.hom ≫ S.f ≫ j.inv) ≫ j.hom = S.f
end SkeletonComparisonTransportValues
section HomUniverseLiftRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHomUnLiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFHomUnLiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHomUnLiReVQData C
open Classical in
noncomputable abbrev JFHomUnLiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHomUnLiReVQInputOf C) : Prop := (ULiftHom.down : ULiftHom.{1} C ⥤ C).map ((ULiftHom.up : C ⥤ ULiftHom.{1} C).map S.f) = S.f
end HomUniverseLiftRecovery
section CosliceInitialFactorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSlInFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Under X
  T : C
  h : IsInitial T
abbrev JFCoSlInFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSlInFaVQData C
open Classical in
noncomputable abbrev JFCoSlInFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSlInFaVQInputOf C) : Prop := (Under.forgetMapInitial S.X S.h).hom.app S.Y = 𝟙 S.Y.right
end CosliceInitialFactorValues
section CosliceFunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSlFuArVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  U : Under Y
abbrev JFCoSlFuArVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSlFuArVaVQData C
open Classical in
noncomputable abbrev JFCoSlFuArVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSlFuArVaVQInputOf C) : Prop := (((Under.mapFunctor C).map S.f.op).toFunctor.obj S.U).hom = S.f ≫ S.U.hom
end CosliceFunctorArrowValues
section TerminalExtensionInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeExInVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  h : IsTerminal Z
  X : C
abbrev JFTeExInVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeExInVaVQData C
open Classical in
noncomputable abbrev JFTeExInVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeExInVaVQInputOf C) : Prop := letI := S.d; (WithTerminal.inclLiftToTerminal S.F S.h).hom.app S.X = 𝟙 (S.F.obj S.X)
end TerminalExtensionInclusionValues
section InitialExtensionInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInExInVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  h : IsInitial Z
  X : C
abbrev JFInExInVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInExInVaVQData C
open Classical in
noncomputable abbrev JFInExInVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInExInVaVQInputOf C) : Prop := letI := S.d; (WithInitial.inclLiftToInitial S.F S.h).hom.app S.X = 𝟙 (S.F.obj S.X)
end InitialExtensionInclusionValues
section TerminalExtensionUniquenessValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeExUnVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  h : IsTerminal Z
  G : WithTerminal C ⥤ D
  i : WithTerminal.incl ⋙ G ≅ F
  e : G.obj WithTerminal.star ≅ Z
abbrev JFTeExUnVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeExUnVaVQData C
open Classical in
noncomputable abbrev JFTeExUnVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeExUnVaVQInputOf C) : Prop := letI := S.d; (WithTerminal.liftToTerminalUnique S.F S.h S.G S.i S.e).hom.app WithTerminal.star = S.e.hom
end TerminalExtensionUniquenessValues
section InitialExtensionUniquenessValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInExUnVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  h : IsInitial Z
  G : WithInitial C ⥤ D
  i : WithInitial.incl ⋙ G ≅ F
  e : G.obj WithInitial.star ≅ Z
abbrev JFInExUnVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInExUnVaVQData C
open Classical in
noncomputable abbrev JFInExUnVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInExUnVaVQInputOf C) : Prop := letI := S.d; (WithInitial.liftToInitialUnique S.F S.h S.G S.i S.e).hom.app WithInitial.star = S.e.hom
end InitialExtensionUniquenessValues
section TerminalExtensionTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeExTrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  α : F ⟶ G
  X : C
abbrev JFTeExTrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeExTrVaVQData C
open Classical in
noncomputable abbrev JFTeExTrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeExTrVaVQInputOf C) : Prop := letI := S.d; (WithTerminal.map₂ S.α).app (WithTerminal.of S.X) = S.α.app S.X
end TerminalExtensionTransformationValues
section InitialExtensionTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInExTrVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  α : F ⟶ G
  X : C
abbrev JFInExTrVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInExTrVaVQData C
open Classical in
noncomputable abbrev JFInExTrVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInExTrVaVQInputOf C) : Prop := letI := S.d; (WithInitial.map₂ S.α).app (WithInitial.of S.X) = S.α.app S.X
end InitialExtensionTransformationValues
section TerminalStarComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeStCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithTerminal C
abbrev JFTeStCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeStCoVaVQData C
open Classical in
noncomputable abbrev JFTeStCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeStCoVaVQInputOf C) : Prop := WithTerminal.starTerminal.from S.X ≫ (WithTerminal.starIsoTerminal (C := C)).hom = terminal.from S.X
end TerminalStarComparisonValues
section InitialStarComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInStCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : WithInitial C
abbrev JFInStCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInStCoVaVQData C
open Classical in
noncomputable abbrev JFInStCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInStCoVaVQInputOf C) : Prop := (WithInitial.starIsoInitial (C := C)).inv ≫ WithInitial.starInitial.to S.X = initial.to S.X
end InitialStarComparisonValues
section TerminalSliceCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeSlCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  X : C
  K : J ⥤ Over X
  F : C ⥤ D
abbrev JFTeSlCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeSlCoVaVQData C
open Classical in
noncomputable abbrev JFTeSlCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeSlCoVaVQInputOf C) : Prop := letI := S.d; letI := S.j; (WithTerminal.liftFromOverComp (K := S.K) (F := S.F)).hom.app WithTerminal.star = 𝟙 (S.F.obj S.X)
end TerminalSliceCompositionValues
section InitialSliceCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInSlCoVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  X : C
  K : J ⥤ Under X
  F : C ⥤ D
abbrev JFInSlCoVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInSlCoVaVQData C
open Classical in
noncomputable abbrev JFInSlCoVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSlCoVaVQInputOf C) : Prop := letI := S.d; letI := S.j; (WithInitial.liftFromUnderComp (K := S.K) (F := S.F)).hom.app WithInitial.star = 𝟙 (S.F.obj S.X)
end InitialSliceCompositionValues
section TerminalSliceLimitTransfer
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeSlLiTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  K : D ⥤ Over X
  t : Cone K
  h : IsLimit t
abbrev JFTeSlLiTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeSlLiTrVQData C
open Classical in
noncomputable abbrev JFTeSlLiTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeSlLiTrVQInputOf C) : Prop := letI := S.d; let e := WithTerminal.isLimitEquiv (t := S.t); e (e.symm S.h) = S.h
end TerminalSliceLimitTransfer
section InitialSliceColimitTransfer
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInSlLiTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  K : D ⥤ Under X
  t : Cocone K
  h : IsColimit t
abbrev JFInSlLiTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInSlLiTrVQData C
open Classical in
noncomputable abbrev JFInSlLiTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSlLiTrVQInputOf C) : Prop := letI := S.d; let e := WithInitial.isColimitEquiv (t := S.t); e (e.symm S.h) = S.h
end InitialSliceColimitTransfer
section AdjoinedTerminalShapeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdTeShVaQData (C : Type) where
  i : C
abbrev JFAdTeShVaQInputOf (C : Type) := JFAdTeShVaQData C
open Classical in
noncomputable abbrev JFAdTeShVaQLawOf {C : Type} (S : JFAdTeShVaQInputOf C) : Prop := (WithTerminal.widePullbackShapeEquiv (J := C)).functor.obj (.some S.i) = WithTerminal.of (Discrete.mk S.i)
end AdjoinedTerminalShapeValues
section YonedaTransformationEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoTrEvVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  f : F ⟶ G
  x : F.obj (op X)
abbrev JFYoTrEvVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoTrEvVaQData C
open Classical in
noncomputable abbrev JFYoTrEvVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoTrEvVaQInputOf C) : Prop := ((yonedaEvaluation C).map (X := (op S.X, S.F)) (Y := (op S.X, S.G)) (𝟙 _, S.f) ⟨S.x⟩).down = S.f.app (op S.X) S.x
end YonedaTransformationEvaluations
section CoyonedaTransformationEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoTrEvVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  F : C ⥤ Type
  G : C ⥤ Type
  f : F ⟶ G
  x : F.obj (X)
abbrev JFCoTrEvVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoTrEvVaQData C
open Classical in
noncomputable abbrev JFCoTrEvVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoTrEvVaQInputOf C) : Prop := ((coyonedaEvaluation C).map (X := (S.X, S.F)) (Y := (S.X, S.G)) (𝟙 _, S.f) ⟨S.x⟩).down = S.f.app (S.X) S.x
end CoyonedaTransformationEvaluations
section YonedaUniverseLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoUnLiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFYoUnLiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoUnLiVaQData C
open Classical in
noncomputable abbrev JFYoUnLiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoUnLiVaQInputOf C) : Prop := (((uliftYonedaIsoYoneda.{0,0,0} (C := C)).hom.app S.Y).app (op S.X)) ⟨S.f⟩ = S.f
end YonedaUniverseLiftValues
section CoyonedaUniverseLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoUnLiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFCoUnLiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoUnLiVaQData C
open Classical in
noncomputable abbrev JFCoUnLiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoUnLiVaQInputOf C) : Prop := (((uliftCoyonedaIsoCoyoneda.{0,0,0} (C := C)).hom.app (op S.X)).app S.Y) ⟨S.f⟩ = S.f
end CoyonedaUniverseLiftValues
section SectionYonedaComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeYoCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  s : F.sections
  X : C
abbrev JFSeYoCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeYoCoVaQData C
open Classical in
noncomputable abbrev JFSeYoCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeYoCoVaQInputOf C) : Prop := (((sectionsFunctorNatIsoCoyoneda (C := C) Unit).hom.app S.F S.s).app S.X ()) = S.s.val S.X
end SectionYonedaComponentValues
section SkeletonRepresentativeIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkReIsVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSkReIsVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkReIsVaQData C
open Classical in
noncomputable abbrev JFSkReIsVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkReIsVaQInputOf C) : Prop := S.f ≫ (fromSkeletonToSkeletonIso S.Y).inv ≫ (fromSkeletonToSkeletonIso S.Y).hom = S.f
end SkeletonRepresentativeIsoValues
section OppositeIsoForwardValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpIsFoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ≅ Y
abbrev JFOpIsFoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpIsFoVaQData C
open Classical in
noncomputable abbrev JFOpIsFoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpIsFoVaQInputOf C) : Prop := (isoOpEquiv S.X S.Y S.f).hom = S.f.hom.unop
end OppositeIsoForwardValues
section PathQuotientArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaQuArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFPaQuArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaQuArVaQData C
open Classical in
noncomputable abbrev JFPaQuArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaQuArVaQInputOf C) : Prop := (quotientPathsTo C).map ((toQuotientPaths C).map S.f) = S.f
end PathQuotientArrowValues
section SheafSectionEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShSeEvVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  F : Sheaf J D
  X : C
abbrev JFShSeEvVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShSeEvVaQData C
open Classical in
noncomputable abbrev JFShSeEvVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShSeEvVaQInputOf C) : Prop := letI := S.d; (sheafSectionsNatIsoEvaluation S.J S.D (X := S.X)).hom.app S.F = 𝟙 (S.F.obj.obj (op S.X))
end SheafSectionEvaluationValues
section FullSheafPreimageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuShPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  F : Sheaf J D
  G : Sheaf J D
  f : F ⟶ G
abbrev JFFuShPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuShPrVaQData C
open Classical in
noncomputable abbrev JFFuShPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuShPrVaQInputOf C) : Prop := letI := S.d; (fullyFaithfulSheafToPresheaf S.J S.D).preimage ((sheafToPresheaf S.J S.D).map S.f) = S.f
end FullSheafPreimageValues
section SheafificationComponentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFiCoIdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : HasWeakSheafify J D]
  F : Sheaf J D
abbrev JFShFiCoIdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFiCoIdVQData C
open Classical in
noncomputable abbrev JFShFiCoIdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFiCoIdVQInputOf C) : Prop := letI := S.d; letI := S.h; (sheafificationNatIso S.J S.D).hom.app S.F = (sheafificationIso S.F).hom
end SheafificationComponentIdentities
section TypeSiteYonedaComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTySiYoCoVQInputOf where
  F : Sheaf typesGrothendieckTopology.{0} (Type 0)
  X : Type
  s : F.obj.obj (op X)
  x : X
open Classical in
noncomputable abbrev JFTySiYoCoVQLawOf (S : JFTySiYoCoVQInputOf) : Prop := (let f : S.X ⟶ S.F.obj.obj (op PUnit) := (equivYoneda' S.F).hom.hom.app (op S.X) S.s; f S.x) = S.F.obj.map (↾fun _ : PUnit => S.x).op S.s
end TypeSiteYonedaComponentValues
section SheafHomSliceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShHoSlVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  X : C
  F : Sheaf J D
  G : Sheaf J D
abbrev JFShHoSlVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShHoSlVaQData C
open Classical in
noncomputable abbrev JFShHoSlVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShHoSlVaQInputOf C) : Prop := letI := S.d; (sheafHom S.F S.G).obj.obj (op S.X) = ((S.J.overPullback S.D S.X).obj S.F ⟶ (S.J.overPullback S.D S.X).obj S.G)
end SheafHomSliceValues
section CartesianPairEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaPaEvVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : C ⥤ D
  G : E ⥤ J
  X : C
  Y : E
abbrev JFCaPaEvVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaPaEvVaQData C
open Classical in
noncomputable abbrev JFCaPaEvVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaPaEvVaQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.j; (prodFunctor.obj (S.F,S.G)).obj (S.X,S.Y) = (S.F.obj S.X,S.G.obj S.Y)
end CartesianPairEvaluationValues
section LeftWhiskerEvaluationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeWhEvCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : C
  F : C ⥤ D
  G : D ⥤ E
abbrev JFLeWhEvCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeWhEvCoVQData C
open Classical in
noncomputable abbrev JFLeWhEvCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeWhEvCoVQInputOf C) : Prop := letI := S.d; letI := S.e; (whiskeringLeftCompEvaluation (C := S.E) S.F S.X).hom.app S.G = 𝟙 (S.G.obj (S.F.obj S.X))
end LeftWhiskerEvaluationComponentValues
section RightWhiskerEvaluationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiWhEvCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : C
  F : C ⥤ D
  G : D ⥤ E
abbrev JFRiWhEvCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiWhEvCoVQData C
open Classical in
noncomputable abbrev JFRiWhEvCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiWhEvCoVQInputOf C) : Prop := letI := S.d; letI := S.e; (whiskeringRightCompEvaluation (A := C) S.G S.X).hom.app S.F = 𝟙 (S.G.obj (S.F.obj S.X))
end RightWhiskerEvaluationComponentValues
section LeftEvaluationAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeEvAdVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : ∀ a b : C, HasProductsOfShape (a ⟶ b) D]
  X : C
  Y : D
abbrev JFLeEvAdVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeEvAdVaQData C
open Classical in
noncomputable abbrev JFLeEvAdVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeEvAdVaQInputOf C) : Prop := letI := S.d; letI := S.h; (evaluationAdjunctionLeft S.D S.X).counit.app S.Y = Pi.π (fun _ : S.X ⟶ S.X => S.Y) (𝟙 S.X)
end LeftEvaluationAdjunctionValues
section RightEvaluationAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiEvAdVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : ∀ a b : C, HasCoproductsOfShape (a ⟶ b) D]
  X : C
  Y : D
abbrev JFRiEvAdVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiEvAdVaQData C
open Classical in
noncomputable abbrev JFRiEvAdVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiEvAdVaQInputOf C) : Prop := letI := S.d; letI := S.h; (evaluationAdjunctionRight S.D S.X).unit.app S.Y = Sigma.ι (fun _ : S.X ⟶ S.X => S.Y) (𝟙 S.X)
end RightEvaluationAdjunctionValues
section ShrunkYonedaComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShYoCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFShYoCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShYoCoVaQData C
open Classical in
noncomputable abbrev JFShYoCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYoCoVaQInputOf C) : Prop := (((shrinkYonedaIsoYoneda (C := C)).hom.app S.Y).app (op S.X)) (shrinkYonedaObjObjEquiv.symm S.f) = S.f
end ShrunkYonedaComponentValues
section ShrunkCoyonedaComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCoCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFShCoCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCoCoVaQData C
open Classical in
noncomputable abbrev JFShCoCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCoCoVaQInputOf C) : Prop := (((shrinkCoyonedaIsoCoyoneda (C := C)).hom.app (op S.X)).app S.Y) (shrinkCoyonedaObjObjEquiv.symm S.f) = S.f
end ShrunkCoyonedaComponentValues
section SumAssociationLeOuValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuAsLeOuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : C ⊕ D
abbrev JFSuAsLeOuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuAsLeOuVQData C
open Classical in
noncomputable abbrev JFSuAsLeOuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuAsLeOuVQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.sum.inlCompAssociator C S.D S.E).hom.app S.X = 𝟙 _
end SumAssociationLeOuValues
section SumAssociationFiValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuAsFiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : C
abbrev JFSuAsFiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuAsFiVQData C
open Classical in
noncomputable abbrev JFSuAsFiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuAsFiVQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.sum.inlCompInlCompAssociator C S.D S.E).hom.app S.X = 𝟙 _
end SumAssociationFiValues
section SumAssociationLaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuAsLaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : E
abbrev JFSuAsLaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuAsLaVQData C
open Classical in
noncomputable abbrev JFSuAsLaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuAsLaVQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.sum.inrCompAssociator C S.D S.E).hom.app S.X = 𝟙 _
end SumAssociationLaValues
section SumAssociationMiValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuAsMiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : D
abbrev JFSuAsMiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuAsMiVQData C
open Classical in
noncomputable abbrev JFSuAsMiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuAsMiVQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.sum.inrCompInlCompAssociator C S.D S.E).hom.app S.X = 𝟙 _
end SumAssociationMiValues
section SumAssociationRiIvValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuAsRiIvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : D ⊕ E
abbrev JFSuAsRiIvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuAsRiIvVQData C
open Classical in
noncomputable abbrev JFSuAsRiIvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuAsRiIvVQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.sum.inrCompInverseAssociator C S.D S.E).hom.app S.X = 𝟙 _
end SumAssociationRiIvValues
section ProductAssemblyAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrAsAsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : C ⥤ D
  G : C ⥤ E
  H : C ⥤ J
  X : C
abbrev JFPrAsAsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrAsAsVQData C
open Classical in
noncomputable abbrev JFPrAsAsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrAsAsVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.j; ((CategoryTheory.prod.prodFunctorToFunctorProdAssociator S.D S.E S.J C).hom.app ((S.F,S.G),S.H)).app S.X = 𝟙 _
end ProductAssemblyAssociatorValues
section ProductProjectionAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrPrAsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : C ⥤ (D × E) × J
abbrev JFPrPrAsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrPrAsVQData C
open Classical in
noncomputable abbrev JFPrPrAsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrPrAsVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.j; (CategoryTheory.prod.functorProdToProdFunctorAssociator S.D S.E S.J C).hom.app S.F = 𝟙 _
end ProductProjectionAssociatorValues
section EndomorphismUnitForwardValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnUnFoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  f : (CategoryTheory.End X)ˣ
abbrev JFEnUnFoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnUnFoVQData C
open Classical in
noncomputable abbrev JFEnUnFoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnUnFoVQInputOf C) : Prop := (Aut.unitsEndEquivAut S.X S.f).hom = S.f.val
end EndomorphismUnitForwardValues
section FstDoubledPointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFstDoPoVQInputOf where
  X : Pointed.{0}
  x : X
open Classical in
noncomputable abbrev JFFstDoPoVQLawOf (S : JFFstDoPoVQInputOf) : Prop := (pointedToBipointedCompBipointedToPointedFst.hom.app S.X).toFun S.x = S.x
end FstDoubledPointValues
section SndDoubledPointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSndDoPoVQInputOf where
  X : Pointed.{0}
  x : X
open Classical in
noncomputable abbrev JFSndDoPoVQLawOf (S : JFSndDoPoVQInputOf) : Prop := (pointedToBipointedCompBipointedToPointedSnd.hom.app S.X).toFun S.x = S.x
end SndDoubledPointValues
section BipointedCompositeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCoVaFrQInputOf where
  X : Bipointed.{0}
  Y : Bipointed.{0}
  Z : Bipointed.{0}
  f : Bipointed.Hom X Y
  g : Bipointed.Hom Y Z
  x : X
open Classical in
noncomputable abbrev JFBiCoVaFrQLawOf (S : JFBiCoVaFrQInputOf) : Prop := (Bipointed.Hom.comp S.f S.g).toFun S.x = S.g.toFun (S.f.toFun S.x)
end BipointedCompositeValues
section BipointedIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiIdVaFrQData (C : Type) where
  x : C
  y : C
  z : C
abbrev JFBiIdVaFrQInputOf (C : Type) := JFBiIdVaFrQData C
open Classical in
noncomputable abbrev JFBiIdVaFrQLawOf {C : Type} (S : JFBiIdVaFrQInputOf C) : Prop := (Bipointed.Hom.id (Bipointed.of (S.x,S.y))).toFun S.z = S.z
end BipointedIdentityValues
section EquivalenceIsoEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqIsEvVaQData (C : Type) where
  Y : Type
  e : C ≃ Y
  x : C
abbrev JFEqIsEvVaQInputOf (C : Type) := JFEqIsEvVaQData C
open Classical in
noncomputable abbrev JFEqIsEvVaQLawOf {C : Type} (S : JFEqIsEvVaQInputOf C) : Prop := (equivIsoIso.hom S.e).hom S.x = S.e S.x
end EquivalenceIsoEvaluationValues
section PartialPointInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaPoInVaQData (C : Type) where
  x : C
abbrev JFPaPoInVaQInputOf (C : Type) := JFPaPoInVaQData C
open Classical in
noncomputable abbrev JFPaPoInVaQLawOf {C : Type} (S : JFPaPoInVaQInputOf C) : Prop := (typeToPartialFunIsoPartialFunToPointed.hom.app C).toFun (some S.x) = some S.x
end PartialPointInclusionValues
section MonoidUnitCategoryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoUnCaVaQData (C : Type) where
  [m : Monoid C]
  u : Cˣ
abbrev JFMoUnCaVaQInputOf (C : Type) := JFMoUnCaVaQData C
open Classical in
noncomputable abbrev JFMoUnCaVaQLawOf {C : Type} (S : JFMoUnCaVaQInputOf C) : Prop := letI := S.m; (Units.toAut C S.u).hom = SingleObj.toEnd C S.u.val
end MonoidUnitCategoryValues
section OrderFunctorObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrFuObVaQData (C : Type) where
  [p : Preorder C]
  Y : Type
  [q : Preorder Y]
  f : C →o Y
  x : C
abbrev JFOrFuObVaQInputOf (C : Type) := JFOrFuObVaQData C
open Classical in
noncomputable abbrev JFOrFuObVaQLawOf {C : Type} (S : JFOrFuObVaQInputOf C) : Prop := letI := S.p; letI := S.q; (OrderHom.equivFunctor S.f).obj S.x = S.f S.x
end OrderFunctorObjectValues
section MonoidFunctorSingleObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoFuSiObVQInputOf where
  M : MonCat.{0}
  N : MonCat.{0}
  f : M ⟶ N
  x : M
open Classical in
noncomputable abbrev JFMoFuSiObVQLawOf (S : JFMoFuSiObVQInputOf) : Prop := (MonCat.toCat.map S.f).toFunctor.map (SingleObj.toEnd S.M S.x) = SingleObj.toEnd S.N (S.f S.x)
end MonoidFunctorSingleObjectValues
section FreeGroupoidLiftObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGrLiObVQData (C : Type) [Leanify.Types.SmallQuiver C] where
  D : Type
  [d : Groupoid.{0} D]
  F : C ⥤q D
  x : C
abbrev JFFrGrLiObVQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrGrLiObVQData C
open Classical in
noncomputable abbrev JFFrGrLiObVQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrGrLiObVQInputOf C) : Prop := letI := S.d; (Quiver.FreeGroupoid.lift S.F).obj ((Quiver.FreeGroupoid.of C).obj S.x) = S.F.obj S.x
end FreeGroupoidLiftObjectValues
section FreeGroupoidFunctorObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGrFuObVQData (C : Type) [Leanify.Types.SmallQuiver C] where
  D : Type
  [d : Quiver.{0} D]
  F : C ⥤q D
  x : C
abbrev JFFrGrFuObVQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrGrFuObVQData C
open Classical in
noncomputable abbrev JFFrGrFuObVQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrGrFuObVQInputOf C) : Prop := letI := S.d; (Quiver.freeGroupoidFunctor S.F).obj ((Quiver.FreeGroupoid.of C).obj S.x) = (Quiver.FreeGroupoid.of S.D).obj (S.F.obj S.x)
end FreeGroupoidFunctorObjectValues
section FiberObjectProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiObPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : C ⥤ D
  [h : HasFibers.{0,0,0,0,0,0} p]
  X : D
  a : C
  e : p.obj a = X
abbrev JFFiObPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiObPrVaQData C
open Classical in
noncomputable abbrev JFFiObPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiObPrVaQInputOf C) : Prop := letI := S.d; letI := S.h; S.p.obj ((HasFibers.ι (p := S.p) S.X).obj (HasFibers.Fib.mk S.e)) = S.X
end FiberObjectProjectionValues
section FiberIsoProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiIsPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : C ⥤ D
  [h : HasFibers.{0,0,0,0,0,0} p]
  X : D
  a : HasFibers.Fib p X
  b : HasFibers.Fib p X
  e : (HasFibers.ι (p := p) X).obj a ≅ (HasFibers.ι (p := p) X).obj b
  l : Functor.IsHomLift p (𝟙 X) e.hom
abbrev JFFiIsPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiIsPrVaQData C
open Classical in
noncomputable abbrev JFFiIsPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiIsPrVaQInputOf C) : Prop := letI := S.d; letI := S.h; (HasFibers.ι (p := S.p) S.X).map (HasFibers.Fib.isoMk (a := S.a) (b := S.b) S.e S.l).hom = S.e.hom
end FiberIsoProjectionValues
section FiberPullbackProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiPuPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : C ⥤ D
  [h : HasFibers.{0,0,0,0,0,0} p]
  X : D
  [q : Functor.IsPreFibered p]
  Y : D
  f : X ⟶ Y
  a : C
  e : p.obj a = Y
abbrev JFFiPuPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiPuPrVaQData C
open Classical in
noncomputable abbrev JFFiPuPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiPuPrVaQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.q; S.p.obj ((HasFibers.ι (p := S.p) S.X).obj (HasFibers.mkPullback S.f S.e)) = S.X
end FiberPullbackProjectionValues
section ChosenAdjunctionTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChAdTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [h : F.IsLeftAdjoint]
  X : C
abbrev JFChAdTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChAdTrVaQData C
open Classical in
noncomputable abbrev JFChAdTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChAdTrVaQInputOf C) : Prop := letI := S.d; letI := S.h; let a := Adjunction.ofIsLeftAdjoint S.F; S.F.map (a.unit.app S.X) ≫ a.counit.app (S.F.obj S.X) = 𝟙 _
end ChosenAdjunctionTriangleValues
section CodiscreteCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDiCuVaQData (C : Type) where
  x : Codiscrete C
abbrev JFCoDiCuVaQInputOf (C : Type) := JFCoDiCuVaQData C
open Classical in
noncomputable abbrev JFCoDiCuVaQLawOf {C : Type} (S : JFCoDiCuVaQInputOf C) : Prop := Codiscrete.adj.counit.app C S.x = S.x.as
end CodiscreteCounitValues
section StructuredAdjointTranspositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStAdTrVaJeQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : D ⥤ C
  [h : ∀ X, HasInitial (StructuredArrow X G)]
  A : C
  B : D
  f : (⊥_ StructuredArrow A G).right ⟶ B
abbrev JFStAdTrVaJeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStAdTrVaJeQData C
open Classical in
noncomputable abbrev JFStAdTrVaJeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStAdTrVaJeQInputOf C) : Prop := letI := S.d; letI := S.h; (leftAdjointOfStructuredArrowInitialsAux S.G S.A S.B) S.f = (⊥_ StructuredArrow S.A S.G).hom ≫ S.G.map S.f
end StructuredAdjointTranspositionValues
section CostructuredAdjointTranspositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoAdTrVaJeQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : D ⥤ C
  [h : ∀ X, HasTerminal (CostructuredArrow G X)]
  A : C
  B : D
  f : B ⟶ (⊤_ CostructuredArrow G A).left
abbrev JFCoAdTrVaJeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoAdTrVaJeQData C
open Classical in
noncomputable abbrev JFCoAdTrVaJeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoAdTrVaJeQInputOf C) : Prop := letI := S.d; letI := S.h; (rightAdjointOfCostructuredArrowTerminalsAux S.G S.B S.A).symm S.f = S.G.map S.f ≫ (⊤_ CostructuredArrow S.G S.A).hom
end CostructuredAdjointTranspositionValues
section DifferentialZeroShiftArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiZeShArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddCommGroupWithOne A]
  [z : HasZeroMorphisms C]
  [h : HasShift C A]
  X : DifferentialObject A C
abbrev JFDiZeShArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiZeShArVQData C
open Classical in
noncomputable abbrev JFDiZeShArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiZeShArVQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.h; ((DifferentialObject.shiftZero (S := S.A) C).hom.app S.X).f = (shiftFunctorZero C S.A).hom.app S.X.obj
end DifferentialZeroShiftArrowValues
section DifferentialAddShiftArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiAdShArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddCommGroupWithOne A]
  [z : HasZeroMorphisms C]
  [h : HasShift C A]
  X : DifferentialObject A C
  m : A
  n : A
abbrev JFDiAdShArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiAdShArVQData C
open Classical in
noncomputable abbrev JFDiAdShArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiAdShArVQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.h; ((DifferentialObject.shiftFunctorAdd (S := S.A) C S.m S.n).hom.app S.X).f = (shiftAdd S.X.obj S.m S.n).hom
end DifferentialAddShiftArrowValues
section SheafYonedaHomComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShYoHoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : J.Subcanonical]
  X : C
  F : Sheaf J (Type 0)
  f : J.yoneda.obj X ⟶ F
abbrev JFShYoHoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShYoHoCoVQData C
open Classical in
noncomputable abbrev JFShYoHoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYoHoCoVQInputOf C) : Prop := letI := S.h; (((S.J.yonedaOpCompCoyoneda.hom.app (op S.X)).app S.F) S.f).down = S.J.yonedaEquiv S.f
end SheafYonedaHomComponentValues
section FreeBicategoryGeneratorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrBiGeVaQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFFrBiGeVaQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiGeVaQData C
open Classical in
noncomputable abbrev JFFrBiGeVaQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiGeVaQInputOf C) : Prop := (FreeBicategory.of (B := C)).map S.f = FreeBicategory.Hom.of S.f
end FreeBicategoryGeneratorValues
section FreeBicategoryIdentityLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrBiIdLiVQData (C : Type) [Leanify.Types.SmallQuiver C] where
  B : Type
  [b : Bicategory.{0,0} B]
  F : C ⥤q B
  X : FreeBicategory C
  Y : FreeBicategory C
  f : X ⟶ Y
abbrev JFFrBiIdLiVQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiIdLiVQData C
open Classical in
noncomputable abbrev JFFrBiIdLiVQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiIdLiVQInputOf C) : Prop := letI := S.b; FreeBicategory.liftHom₂ S.F (.id S.f) = 𝟙 (FreeBicategory.liftHom S.F S.f)
end FreeBicategoryIdentityLiftValues
section FiniteActionComplementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiAcCmVaQData (C : Type) where
  [g : Group C]
  X : Action FintypeCat.{0} C
  Y : Action FintypeCat.{0} C
  f : X ⟶ Y
abbrev JFFiAcCmVaQInputOf (C : Type) := JFFiAcCmVaQData C
open Classical in
noncomputable abbrev JFFiAcCmVaQLawOf {C : Type} (S : JFFiAcCmVaQInputOf C) : Prop := letI := S.g; (FintypeCat.Action.imageComplement C S.f).V = FintypeCat.imageComplement S.f.hom
end FiniteActionComplementValues
section FiniteActionComplementInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiAcCmInQData (C : Type) where
  [g : Group C]
  X : Action FintypeCat.{0} C
  Y : Action FintypeCat.{0} C
  f : X ⟶ Y
abbrev JFFiAcCmInQInputOf (C : Type) := JFFiAcCmInQData C
open Classical in
noncomputable abbrev JFFiAcCmInQLawOf {C : Type} (S : JFFiAcCmInQInputOf C) : Prop := letI := S.g; (FintypeCat.Action.imageComplementIncl C S.f).hom = FintypeCat.imageComplementIncl S.f.hom
end FiniteActionComplementInclusions
section FactorisationInitialLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFaInLeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  d : Factorisation f
abbrev JFFaInLeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFaInLeVaQData C
open Classical in
noncomputable abbrev JFFaInLeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFaInLeVaQInputOf C) : Prop := (Factorisation.initialHom S.d).h = S.d.ι
end FactorisationInitialLegValues
section FactorisationTerminalLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFaTeLeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  d : Factorisation f
abbrev JFFaTeLeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFaTeLeVaQData C
open Classical in
noncomputable abbrev JFFaTeLeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFaTeLeVaQInputOf C) : Prop := (Factorisation.terminalHom S.d).h = S.d.π
end FactorisationTerminalLegValues
section DinaturalPostComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiNaPoCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ C ⥤ D
  G : Cᵒᵖ ⥤ C ⥤ D
  H : Cᵒᵖ ⥤ C ⥤ D
  f : DinatTrans F G
  g : G ⟶ H
  X : C
abbrev JFDiNaPoCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiNaPoCoVaQData C
open Classical in
noncomputable abbrev JFDiNaPoCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiNaPoCoVaQInputOf C) : Prop := letI := S.d; (DinatTrans.compNatTrans S.f S.g).app S.X = S.f.app S.X ≫ (S.g.app (op S.X)).app S.X
end DinaturalPostComponentValues
section DinaturalPreComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiNaPrCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ C ⥤ D
  G : Cᵒᵖ ⥤ C ⥤ D
  H : Cᵒᵖ ⥤ C ⥤ D
  f : F ⟶ G
  g : DinatTrans G H
  X : C
abbrev JFDiNaPrCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiNaPrCoVaQData C
open Classical in
noncomputable abbrev JFDiNaPrCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiNaPrCoVaQInputOf C) : Prop := letI := S.d; (DinatTrans.precompNatTrans S.g S.f).app S.X = (S.f.app (op S.X)).app S.X ≫ S.g.app S.X
end DinaturalPreComponentValues
section DifferentialObjectUnderlyingIdentityMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiObUnIdMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoidWithOne A]
  [z : HasZeroMorphisms C]
  [h : HasShift C A]
  X : DifferentialObject A C
abbrev JFDiObUnIdMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiObUnIdMaQData C
open Classical in
noncomputable abbrev JFDiObUnIdMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiObUnIdMaQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.h; (DifferentialObject.forget S.A C).map (DifferentialObject.Hom.id S.X) = 𝟙 S.X.obj
end DifferentialObjectUnderlyingIdentityMaps
section DifferentialObjectUnderlyingCompositeMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiObUnCoMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoidWithOne A]
  [z : HasZeroMorphisms C]
  [h : HasShift C A]
  X : DifferentialObject A C
  Y : DifferentialObject A C
  Z : DifferentialObject A C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFDiObUnCoMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiObUnCoMaQData C
open Classical in
noncomputable abbrev JFDiObUnCoMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiObUnCoMaQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.h; (DifferentialObject.Hom.comp S.f S.g).f = S.f.f ≫ S.g.f
end DifferentialObjectUnderlyingCompositeMaps
section EndofunctorAlgebraUnderlyingIdentityMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnAlUnIdMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  X : Endofunctor.Algebra F
abbrev JFEnAlUnIdMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnAlUnIdMaQData C
open Classical in
noncomputable abbrev JFEnAlUnIdMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnAlUnIdMaQInputOf C) : Prop := (Endofunctor.Algebra.Hom.id S.X).f = 𝟙 S.X.a
end EndofunctorAlgebraUnderlyingIdentityMaps
section EndofunctorAlgebraUnderlyingCompositeMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnAlUnCoMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  X : Endofunctor.Algebra F
  Y : Endofunctor.Algebra F
  Z : Endofunctor.Algebra F
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFEnAlUnCoMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnAlUnCoMaQData C
open Classical in
noncomputable abbrev JFEnAlUnCoMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnAlUnCoMaQInputOf C) : Prop := (Endofunctor.Algebra.Hom.comp S.f S.g).f = S.f.f ≫ S.g.f
end EndofunctorAlgebraUnderlyingCompositeMaps
section EndofunctorCoalgebraUnderlyingIdentityMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnCoUnIdMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  X : Endofunctor.Coalgebra F
abbrev JFEnCoUnIdMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnCoUnIdMaQData C
open Classical in
noncomputable abbrev JFEnCoUnIdMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnCoUnIdMaQInputOf C) : Prop := (Endofunctor.Coalgebra.Hom.id S.X).f = 𝟙 S.X.V
end EndofunctorCoalgebraUnderlyingIdentityMaps
section EndofunctorCoalgebraUnderlyingCompositeMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnCoUnCoMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  X : Endofunctor.Coalgebra F
  Y : Endofunctor.Coalgebra F
  Z : Endofunctor.Coalgebra F
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFEnCoUnCoMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnCoUnCoMaQData C
open Classical in
noncomputable abbrev JFEnCoUnCoMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnCoUnCoMaQInputOf C) : Prop := (Endofunctor.Coalgebra.Hom.comp S.f S.g).f = S.f.f ≫ S.g.f
end EndofunctorCoalgebraUnderlyingCompositeMaps
section ComposableZeroMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoZeMaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 0
  G : ComposableArrows C 0
  f : F.obj' 0 ⟶ G.obj' 0
abbrev JFCoZeMaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoZeMaVaQData C
open Classical in
noncomputable abbrev JFCoZeMaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoZeMaVaQInputOf C) : Prop := (ComposableArrows.homMk₀ (F := S.F) (G := S.G) S.f).app 0 = S.f
end ComposableZeroMapValues
section FourArrowFinalMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoArFiMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X0 : C
  X1 : C
  X2 : C
  X3 : C
  X4 : C
  f0 : X0 ⟶ X1
  f1 : X1 ⟶ X2
  f2 : X2 ⟶ X3
  f3 : X3 ⟶ X4
abbrev JFFoArFiMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoArFiMaQData C
open Classical in
noncomputable abbrev JFFoArFiMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoArFiMaQInputOf C) : Prop := ((ComposableArrows.mk₄ S.f0 S.f1 S.f2 S.f3).arrow 3).map' 0 1 = S.f3
end FourArrowFinalMapValues
section FiveArrowFinalMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiArFiMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X0 : C
  X1 : C
  X2 : C
  X3 : C
  X4 : C
  X5 : C
  f0 : X0 ⟶ X1
  f1 : X1 ⟶ X2
  f2 : X2 ⟶ X3
  f3 : X3 ⟶ X4
  f4 : X4 ⟶ X5
abbrev JFFiArFiMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiArFiMaQData C
open Classical in
noncomputable abbrev JFFiArFiMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiArFiMaQInputOf C) : Prop := ((ComposableArrows.mk₅ S.f0 S.f1 S.f2 S.f3 S.f4).arrow 4).map' 0 1 = S.f4
end FiveArrowFinalMapValues
section CommaPointLeftObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmPoLeObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Discrete PUnit.{1}
  G : Discrete PUnit.{1} ⥤ Discrete PUnit.{1}
  X : Comma F G
abbrev JFCmPoLeObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmPoLeObVQData C
open Classical in
noncomputable abbrev JFCmPoLeObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmPoLeObVQInputOf C) : Prop := (Comma.toPUnitIdEquiv S.F S.G).functor.obj S.X = S.X.left
end CommaPointLeftObjectValues
section CommaPointRightObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmPoRiObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Discrete PUnit.{1} ⥤ Discrete PUnit.{1}
  G : C ⥤ Discrete PUnit.{1}
  X : Comma F G
abbrev JFCmPoRiObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmPoRiObVQData C
open Classical in
noncomputable abbrev JFCmPoRiObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmPoRiObVQInputOf C) : Prop := (Comma.toIdPUnitEquiv S.F S.G).functor.obj S.X = S.X.right
end CommaPointRightObjectValues
section CostructuredPreFunctorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPrFuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
  X : E
  f : CostructuredArrow (F ⋙ G) X
abbrev JFCoPrFuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPrFuCoVQData C
open Classical in
noncomputable abbrev JFCoPrFuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrFuCoVQInputOf C) : Prop := letI := S.d; letI := S.e; (((CostructuredArrow.preFunctor S.F S.G).app S.X).toFunctor.obj S.f).left = S.F.obj S.f.left
end CostructuredPreFunctorComponents
section BasedLeftWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaLeWhVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : BasedCategory.{0,0} C
  Y : BasedCategory.{0,0} C
  Z : BasedCategory.{0,0} C
  F : BasedFunctor X Y
  G : BasedFunctor Y Z
  H : BasedFunctor Y Z
  t : BasedNatTrans G H
abbrev JFBaLeWhVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaLeWhVaQData C
open Classical in
noncomputable abbrev JFBaLeWhVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaLeWhVaQInputOf C) : Prop := (BasedCategory.whiskerLeft S.F S.t).toNatTrans = Functor.whiskerLeft S.F.toFunctor S.t.toNatTrans
end BasedLeftWhiskerValues
section BasedRightWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaRiWhVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : BasedCategory.{0,0} C
  Y : BasedCategory.{0,0} C
  Z : BasedCategory.{0,0} C
  F : BasedFunctor X Y
  G : BasedFunctor X Y
  H : BasedFunctor Y Z
  t : BasedNatTrans F G
abbrev JFBaRiWhVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaRiWhVaQData C
open Classical in
noncomputable abbrev JFBaRiWhVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaRiWhVaQInputOf C) : Prop := (BasedCategory.whiskerRight S.t S.H).toNatTrans = Functor.whiskerRight S.t.toNatTrans S.H.toFunctor
end BasedRightWhiskerValues
section LeftExtensionWhiskerUnderlyingMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExWhUnMaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  x : Bicategory.LeftExtension f g
  y : Bicategory.LeftExtension f g
  u : x ⟶ y
  E : C
  h : D ⟶ E
abbrev JFLeExWhUnMaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExWhUnMaQData C
open Classical in
noncomputable abbrev JFLeExWhUnMaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExWhUnMaQInputOf C) : Prop := (Bicategory.LeftExtension.whiskerHom S.u S.h).right = Bicategory.whiskerRight S.u.right S.h
end LeftExtensionWhiskerUnderlyingMaps
section LeftExtensionIdentityCancellationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExIdCaVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  x : Bicategory.LeftExtension f g
  y : Bicategory.LeftExtension f (g ≫ 𝟙 D)
  u : y ⟶ x.whisker (𝟙 D)
abbrev JFLeExIdCaVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExIdCaVaQData C
open Classical in
noncomputable abbrev JFLeExIdCaVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExIdCaVaQInputOf C) : Prop := (Bicategory.LeftExtension.whiskerIdCancel S.y S.u).right = S.u.right ≫ (Bicategory.rightUnitor _).hom
end LeftExtensionIdentityCancellationValues
section LeftExtensionConstructedUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExCoUnVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  h : B ⟶ D
  u : g ⟶ f ≫ h
abbrev JFLeExCoUnVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExCoUnVaQData C
open Classical in
noncomputable abbrev JFLeExCoUnVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExCoUnVaQInputOf C) : Prop := (Bicategory.LeftExtension.mk (f := S.f) (g := S.g) S.h S.u).unit = S.u
end LeftExtensionConstructedUnits
section LeftLiftWhiskerUnderlyingMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiWhUnMaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  x : Bicategory.LeftLift f g
  y : Bicategory.LeftLift f g
  u : x ⟶ y
  E : C
  h : E ⟶ D
abbrev JFLeLiWhUnMaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiWhUnMaQData C
open Classical in
noncomputable abbrev JFLeLiWhUnMaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiWhUnMaQInputOf C) : Prop := (Bicategory.LeftLift.whiskerHom S.u S.h).right = Bicategory.whiskerLeft S.h S.u.right
end LeftLiftWhiskerUnderlyingMaps
section LeftLiftIdentityCancellationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiIdCaVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  x : Bicategory.LeftLift f g
  y : Bicategory.LeftLift f (𝟙 D ≫ g)
  u : y ⟶ x.whisker (𝟙 D)
abbrev JFLeLiIdCaVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiIdCaVaQData C
open Classical in
noncomputable abbrev JFLeLiIdCaVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiIdCaVaQInputOf C) : Prop := (Bicategory.LeftLift.whiskerIdCancel S.y S.u).right = S.u.right ≫ (Bicategory.leftUnitor _).hom
end LeftLiftIdentityCancellationValues
section LeftLiftConstructedUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiCoUnVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  h : D ⟶ B
  u : g ⟶ h ≫ f
abbrev JFLeLiCoUnVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiCoUnVaQData C
open Classical in
noncomputable abbrev JFLeLiCoUnVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiCoUnVaQInputOf C) : Prop := (Bicategory.LeftLift.mk (f := S.f) (g := S.g) S.h S.u).unit = S.u
end LeftLiftConstructedUnits
section RightLiftWhiskerUnderlyingMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiWhUnMaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  x : Bicategory.RightLift f g
  y : Bicategory.RightLift f g
  u : x ⟶ y
  E : C
  h : E ⟶ D
abbrev JFRiLiWhUnMaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiWhUnMaQData C
open Classical in
noncomputable abbrev JFRiLiWhUnMaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiWhUnMaQInputOf C) : Prop := (Bicategory.RightLift.whiskerHom S.u S.h).left = Bicategory.whiskerLeft S.h S.u.left
end RightLiftWhiskerUnderlyingMaps
section RightLiftIdentityCancellationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiIdCaVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  x : Bicategory.RightLift f g
  y : Bicategory.RightLift f (𝟙 D ≫ g)
  u : x.whisker (𝟙 D) ⟶ y
abbrev JFRiLiIdCaVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiIdCaVaQData C
open Classical in
noncomputable abbrev JFRiLiIdCaVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiIdCaVaQInputOf C) : Prop := (Bicategory.RightLift.whiskerIdCancel S.y S.u).left = (Bicategory.leftUnitor _).inv ≫ S.u.left
end RightLiftIdentityCancellationValues
section LeftBiadjointTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeBiAdTrVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  [h : Bicategory.IsRightAdjoint f]
abbrev JFLeBiAdTrVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeBiAdTrVaQData C
open Classical in
noncomputable abbrev JFLeBiAdTrVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeBiAdTrVaQInputOf C) : Prop := letI := S.h; let adj := Bicategory.Adjunction.ofIsRightAdjoint S.f; Bicategory.leftZigzag adj.unit adj.counit = (Bicategory.leftUnitor (Bicategory.leftAdjoint S.f)).hom ≫ (Bicategory.rightUnitor (Bicategory.leftAdjoint S.f)).inv
end LeftBiadjointTriangleValues
section RightBiadjointTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiBiAdTrVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  [h : Bicategory.IsLeftAdjoint f]
abbrev JFRiBiAdTrVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiBiAdTrVaQData C
open Classical in
noncomputable abbrev JFRiBiAdTrVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiBiAdTrVaQInputOf C) : Prop := letI := S.h; let adj := Bicategory.Adjunction.ofIsLeftAdjoint S.f; Bicategory.rightZigzag adj.unit adj.counit = (Bicategory.rightUnitor (Bicategory.rightAdjoint S.f)).hom ≫ (Bicategory.leftUnitor (Bicategory.rightAdjoint S.f)).inv
end RightBiadjointTriangleValues
section AdjustedCounitTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdCoTrVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  u : 𝟙 X ≅ f ≫ g
  e : g ≫ f ≅ 𝟙 Y
abbrev JFAdCoTrVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFAdCoTrVaQData C
open Classical in
noncomputable abbrev JFAdCoTrVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFAdCoTrVaQInputOf C) : Prop := Bicategory.leftZigzagIso S.u (Bicategory.adjointifyCounit S.u S.e) = Bicategory.leftUnitor S.f ≪≫ (Bicategory.rightUnitor S.f).symm
end AdjustedCounitTriangleValues
section KanExtensionUniversalArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaExUnArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  [h : Bicategory.HasLeftKanExtension f g]
  t : Bicategory.LeftExtension f g
abbrev JFKaExUnArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFKaExUnArVQData C
open Classical in
noncomputable abbrev JFKaExUnArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKaExUnArVQInputOf C) : Prop := letI := S.h; (Bicategory.lanIsKan S.f S.g).desc S.t = Bicategory.lanDesc S.t
end KanExtensionUniversalArrowValues
section KanLiftUniversalArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaLiUnArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  [h : Bicategory.HasLeftKanLift f g]
  t : Bicategory.LeftLift f g
abbrev JFKaLiUnArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFKaLiUnArVQData C
open Classical in
noncomputable abbrev JFKaLiUnArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFKaLiUnArVQInputOf C) : Prop := letI := S.h; (Bicategory.lanLiftIsKan S.f S.g).desc S.t = Bicategory.lanLiftDesc S.t
end KanLiftUniversalArrowValues
section EndFunctorMorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuEndMoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  f : CategoryTheory.End X
abbrev JFFuEndMoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuEndMoVaQData C
open Classical in
noncomputable abbrev JFFuEndMoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuEndMoVaQInputOf C) : Prop := letI := S.d; (S.F.mapEnd S.X S.f) = S.F.map S.f
end EndFunctorMorphismValues
section AutFunctorMorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuAutMoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  f : CategoryTheory.Aut X
abbrev JFFuAutMoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuAutMoVaQData C
open Classical in
noncomputable abbrev JFFuAutMoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuAutMoVaQInputOf C) : Prop := letI := S.d; (S.F.mapAut S.X S.f).hom = S.F.map S.f.hom
end AutFunctorMorphismValues
section RepresentableInitialElementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReInElVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : C
  h : F.RepresentableBy X
abbrev JFReInElVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReInElVaQData C
open Classical in
noncomputable abbrev JFReInElVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReInElVaQInputOf C) : Prop := (Functor.Elements.initialOfRepresentableBy S.h).val = S.h.homEquiv (𝟙 S.X)
end RepresentableInitialElementValues
section CorepresentableInitialElementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoInElVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  h : F.CorepresentableBy X
abbrev JFCoInElVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoInElVaQData C
open Classical in
noncomputable abbrev JFCoInElVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoInElVaQInputOf C) : Prop := (Functor.Elements.initialOfCorepresentableBy S.h).val = S.h.homEquiv (𝟙 S.X)
end CorepresentableInitialElementValues
section RepresentableUniversalLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReUnLiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  [h : F.IsRepresentable]
  X : C
  f : X ⟶ F.reprX
abbrev JFReUnLiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReUnLiReVQData C
open Classical in
noncomputable abbrev JFReUnLiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReUnLiReVQInputOf C) : Prop := letI := S.h; S.F.uliftYonedaReprXIso.hom.app (op S.X) ⟨S.f⟩ = S.F.map S.f.op S.F.reprx
end RepresentableUniversalLiftValues
section CorepresentableUniversalLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoUnLiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  [h : F.IsCorepresentable]
  X : C
  f : F.coreprX ⟶ X
abbrev JFCoUnLiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoUnLiReVQData C
open Classical in
noncomputable abbrev JFCoUnLiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoUnLiReVQInputOf C) : Prop := letI := S.h; S.F.uliftCoyonedaCoreprXIso.hom.app S.X ⟨S.f⟩ = S.F.map S.f S.F.coreprx
end CorepresentableUniversalLiftValues
section CorepresentingMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoReMaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  [h : F.IsCorepresentable]
  X : C
  f : F.coreprX ⟶ X
abbrev JFCoReMaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoReMaVaQData C
open Classical in
noncomputable abbrev JFCoReMaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoReMaVaQInputOf C) : Prop := letI := S.h; S.F.coreprW.hom.app S.X S.f = S.F.map S.f S.F.coreprx
end CorepresentingMapValues
section LocallyDiscreteOplaxObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoDiOpObVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
abbrev JFLoDiOpObVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoDiOpObVaQData C
open Classical in
noncomputable abbrev JFLoDiOpObVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoDiOpObVaQInputOf C) : Prop := letI := S.d; S.F.toOplaxFunctor.obj (.mk S.X) = .mk (S.F.obj S.X)
end LocallyDiscreteOplaxObjectValues
section GrothendieckPreEquivalenceObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrPrEqObVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Cat.{0,0}
  G : D ≌ C
  X : Grothendieck (G.functor ⋙ F)
abbrev JFGrPrEqObVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrPrEqObVaQData C
open Classical in
noncomputable abbrev JFGrPrEqObVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrPrEqObVaQInputOf C) : Prop := letI := S.d; ((Grothendieck.preEquivalence S.F S.G).functor.obj S.X).base = S.G.functor.obj S.X.base
end GrothendieckPreEquivalenceObjects
section FunctorHomIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuHoIdVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : C ⥤ Type
  X : C
  x : A.obj X
  F : C ⥤ D
abbrev JFFuHoIdVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuHoIdVaQData C
open Classical in
noncomputable abbrev JFFuHoIdVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuHoIdVaQInputOf C) : Prop := letI := S.d; (Functor.HomObj.id (F := S.F) S.A).app S.X S.x = 𝟙 (S.F.obj S.X)
end FunctorHomIdentityValues
section FunctorHomCompositeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuHoCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : C ⥤ Type
  X : C
  x : A.obj X
  F : C ⥤ D
  G : C ⥤ D
  H : C ⥤ D
  f : Functor.HomObj F G A
  g : Functor.HomObj G H A
abbrev JFFuHoCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuHoCoVaQData C
open Classical in
noncomputable abbrev JFFuHoCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuHoCoVaQInputOf C) : Prop := letI := S.d; (Functor.HomObj.comp S.f S.g).app S.X S.x = S.f.app S.X S.x ≫ S.g.app S.X S.x
end FunctorHomCompositeValues
section FreeBicategoryPathRoundTrips
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrBiPaRoQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : C
  Y : C
  p : Quiver.Path X Y
abbrev JFFrBiPaRoQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiPaRoQData C
open Classical in
noncomputable abbrev JFFrBiPaRoQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiPaRoQInputOf C) : Prop := letI : Category (FreeBicategory.Hom S.X S.Y) := FreeBicategory.homCategory (B := C) S.X S.Y; ((FreeBicategory.normalize C).map ((FreeBicategory.inclusionPath S.X S.Y).obj (.mk S.p))).as = S.p
end FreeBicategoryPathRoundTrips
section TrivialHypercoverUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrHyUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
abbrev JFTrHyUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrHyUnVaQData C
open Classical in
noncomputable abbrev JFTrHyUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrHyUnVaQInputOf C) : Prop := (GrothendieckTopology.OneHypercover.trivial.{0} S.J S.X).toPreOneHypercover = PreOneHypercover.trivial S.X
end TrivialHypercoverUnderlyingValues
section CoverHypercoverUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCvHyUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
abbrev JFCvHyUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCvHyUnVaQData C
open Classical in
noncomputable abbrev JFCvHyUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvHyUnVaQInputOf C) : Prop := S.V.oneHypercover.toPreOneHypercover = S.V.preOneHypercover
end CoverHypercoverUnderlyingValues
section TruncationHypercoverUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTuHyUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  E : GrothendieckTopology.OneHypercover.{0} J X
abbrev JFTuHyUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTuHyUnVaQData C
open Classical in
noncomputable abbrev JFTuHyUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTuHyUnVaQInputOf C) : Prop := S.E.toZeroHypercover.toPreZeroHypercover = S.E.toPreZeroHypercover
end TruncationHypercoverUnderlyingValues
section IntersectionHypercoverUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInHyUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  E : GrothendieckTopology.OneHypercover.{0} J X
  F : GrothendieckTopology.OneHypercover.{0} J X
  [h : HasPullbacks C]
abbrev JFInHyUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInHyUnVaQData C
open Classical in
noncomputable abbrev JFInHyUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInHyUnVaQInputOf C) : Prop := letI := S.h; (S.E.inter S.F).toPreOneHypercover = S.E.toPreOneHypercover.inter S.F.toPreOneHypercover
end IntersectionHypercoverUnderlyingValues
section CylinderHypercoverUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCyHyUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  E : GrothendieckTopology.OneHypercover.{0} J X
  F : GrothendieckTopology.OneHypercover.{0} J X
  [h : HasPullbacks C]
  f : E.Hom F
  g : E.Hom F
abbrev JFCyHyUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCyHyUnVaQData C
open Classical in
noncomputable abbrev JFCyHyUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyHyUnVaQInputOf C) : Prop := letI := S.h; (GrothendieckTopology.OneHypercover.cylinder (E := S.E) (F := S.F) S.f S.g).toPreOneHypercover = PreOneHypercover.cylinder S.f S.g
end CylinderHypercoverUnderlyingValues
section AssemblyHypercoverUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAsHyUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  E : PreOneHypercover.{0} X
  [h : E.HasPullbacks]
  u : E.sieve₀ ∈ J X
  v : ∀ i j, E.sieve₁' i j ∈ J _
abbrev JFAsHyUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAsHyUnVaQData C
open Classical in
noncomputable abbrev JFAsHyUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAsHyUnVaQInputOf C) : Prop := letI := S.h; (GrothendieckTopology.OneHypercover.mk' (J := S.J) S.E S.u S.v).toPreOneHypercover = S.E
end AssemblyHypercoverUnderlyingValues
section SkyscraperPointSheafValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkPoShVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  p : GrothendieckTopology.Point.{0} J
  [h : HasProducts.{0} D]
  Y : D
abbrev JFSkPoShVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkPoShVaQData C
open Classical in
noncomputable abbrev JFSkPoShVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkPoShVaQInputOf C) : Prop := letI := S.d; letI := S.h; (S.p.skyscraperSheaf S.Y).obj = S.p.skyscraperPresheaf S.Y
end SkyscraperPointSheafValues
section PointSheafificationFiberValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoShFiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  p : GrothendieckTopology.Point.{0} J
  [h : HasProducts.{0} D]
  [u : HasColimitsOfSize.{0,0} D]
  [v : HasWeakSheafify J D]
  F : Cᵒᵖ ⥤ D
abbrev JFPoShFiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoShFiVaQData C
open Classical in
noncomputable abbrev JFPoShFiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoShFiVaQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.u; letI := S.v; (S.p.presheafToSheafCompSheafFiberIso S.D).inv.app S.F = S.p.presheafFiber.map (toSheafify S.J S.F)
end PointSheafificationFiberValues
section LeftResolutionUnderlyingIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeReUnIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  V : MorphismProperty D
  p : LocalizerMorphism W V
  X : D
  R : p.LeftResolution X
abbrev JFLeReUnIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeReUnIdQData C
open Classical in
noncomputable abbrev JFLeReUnIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeReUnIdQInputOf C) : Prop := letI := S.d; (LocalizerMorphism.LeftResolution.Hom.id S.R).f = 𝟙 S.R.X₁
end LeftResolutionUnderlyingIdentity
section LeftResolutionUnderlyingComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeReUnCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  V : MorphismProperty D
  p : LocalizerMorphism W V
  X : D
  R : p.LeftResolution X
  T : p.LeftResolution X
  U : p.LeftResolution X
  f : R ⟶ T
  g : T ⟶ U
abbrev JFLeReUnCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeReUnCoQData C
open Classical in
noncomputable abbrev JFLeReUnCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeReUnCoQInputOf C) : Prop := letI := S.d; (LocalizerMorphism.LeftResolution.Hom.comp S.f S.g).f = S.f.f ≫ S.g.f
end LeftResolutionUnderlyingComposition
section RightResolutionUnderlyingIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiReUnIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  V : MorphismProperty D
  p : LocalizerMorphism W V
  X : D
  R : p.RightResolution X
abbrev JFRiReUnIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiReUnIdQData C
open Classical in
noncomputable abbrev JFRiReUnIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiReUnIdQInputOf C) : Prop := letI := S.d; (LocalizerMorphism.RightResolution.Hom.id S.R).f = 𝟙 S.R.X₁
end RightResolutionUnderlyingIdentity
section RightResolutionUnderlyingComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiReUnCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  V : MorphismProperty D
  p : LocalizerMorphism W V
  X : D
  R : p.RightResolution X
  T : p.RightResolution X
  U : p.RightResolution X
  f : R ⟶ T
  g : T ⟶ U
abbrev JFRiReUnCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiReUnCoQData C
open Classical in
noncomputable abbrev JFRiReUnCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiReUnCoQInputOf C) : Prop := letI := S.d; (LocalizerMorphism.RightResolution.Hom.comp S.f S.g).f = S.f.f ≫ S.g.f
end RightResolutionUnderlyingComposition
section LaxModificationIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaMoIdeVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.LaxTrans F G
abbrev JFLaMoIdeVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLaMoIdeVaQData C
open Classical in
noncomputable abbrev JFLaMoIdeVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLaMoIdeVaQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.Modification.id S.u).app S.X = 𝟙 (S.u.app S.X)
end LaxModificationIdentityValues
section LaxModificationVerticalCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaMoVerVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.LaxTrans F G
  v : Lax.LaxTrans F G
  w : Lax.LaxTrans F G
  f : Lax.LaxTrans.Modification u v
  g : Lax.LaxTrans.Modification v w
abbrev JFLaMoVerVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLaMoVerVaQData C
open Classical in
noncomputable abbrev JFLaMoVerVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLaMoVerVaQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.Modification.vcomp S.f S.g).app S.X = S.f.app S.X ≫ S.g.app S.X
end LaxModificationVerticalCompositionValues
section LaxModificationLeftWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaMoLefVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.LaxTrans F G
  H : LaxFunctor C D
  v : Lax.LaxTrans G H
  w : Lax.LaxTrans G H
  f : Lax.LaxTrans.Hom v w
abbrev JFLaMoLefVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLaMoLefVaQData C
open Classical in
noncomputable abbrev JFLaMoLefVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLaMoLefVaQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.whiskerLeft S.u S.f).as.app S.X = Bicategory.whiskerLeft (S.u.app S.X) (S.f.as.app S.X)
end LaxModificationLeftWhiskeringValues
section LaxModificationRightWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaMoRigVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.LaxTrans F G
  H : LaxFunctor C D
  v : Lax.LaxTrans F G
  w : Lax.LaxTrans G H
  f : Lax.LaxTrans.Hom u v
abbrev JFLaMoRigVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLaMoRigVaQData C
open Classical in
noncomputable abbrev JFLaMoRigVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLaMoRigVaQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.whiskerRight S.f S.w).as.app S.X = Bicategory.whiskerRight (S.f.as.app S.X) (S.w.app S.X)
end LaxModificationRightWhiskeringValues
section OplaxModificationIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpMoIdeVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.OplaxTrans F G
abbrev JFOpMoIdeVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpMoIdeVaQData C
open Classical in
noncomputable abbrev JFOpMoIdeVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpMoIdeVaQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.Modification.id S.u).app S.X = 𝟙 (S.u.app S.X)
end OplaxModificationIdentityValues
section OplaxModificationVerticalCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpMoVerVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.OplaxTrans F G
  v : Lax.OplaxTrans F G
  w : Lax.OplaxTrans F G
  f : Lax.OplaxTrans.Modification u v
  g : Lax.OplaxTrans.Modification v w
abbrev JFOpMoVerVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpMoVerVaQData C
open Classical in
noncomputable abbrev JFOpMoVerVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpMoVerVaQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.Modification.vcomp S.f S.g).app S.X = S.f.app S.X ≫ S.g.app S.X
end OplaxModificationVerticalCompositionValues
section OplaxModificationLeftWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpMoLefVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.OplaxTrans F G
  H : LaxFunctor C D
  v : Lax.OplaxTrans G H
  w : Lax.OplaxTrans G H
  f : Lax.OplaxTrans.Hom v w
abbrev JFOpMoLefVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpMoLefVaQData C
open Classical in
noncomputable abbrev JFOpMoLefVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpMoLefVaQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.whiskerLeft S.u S.f).as.app S.X = Bicategory.whiskerLeft (S.u.app S.X) (S.f.as.app S.X)
end OplaxModificationLeftWhiskeringValues
section OplaxModificationRightWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpMoRigVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  X : C
  u : Lax.OplaxTrans F G
  H : LaxFunctor C D
  v : Lax.OplaxTrans F G
  w : Lax.OplaxTrans G H
  f : Lax.OplaxTrans.Hom u v
abbrev JFOpMoRigVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpMoRigVaQData C
open Classical in
noncomputable abbrev JFOpMoRigVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpMoRigVaQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.whiskerRight S.f S.w).as.app S.X = Bicategory.whiskerRight (S.f.as.app S.X) (S.w.app S.X)
end OplaxModificationRightWhiskeringValues
section KaroubiInclusionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaInArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  X : Idempotents.Karoubi C
  Y : Idempotents.Karoubi C
  f : X ⟶ Y
abbrev JFKaInArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaInArVaQData C
open Classical in
noncomputable abbrev JFKaInArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaInArVaQInputOf C) : Prop := letI := S.p; Idempotents.Karoubi.inclusionHom S.X S.Y S.f = S.f.f
end KaroubiInclusionArrowValues
section KaroubiUniversalOriginalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaUnOrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : IsIdempotentComplete D]
  F : C ⥤ D
abbrev JFKaUnOrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaUnOrVaQData C
open Classical in
noncomputable abbrev JFKaUnOrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaUnOrVaQInputOf C) : Prop := letI := S.d; letI := S.h; (Idempotents.karoubiUniversal C S.D).functor.obj S.F = (Idempotents.functorExtension C S.D).obj S.F
end KaroubiUniversalOriginalValues
section KaroubiUniversalCompletedValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaUnCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : IsIdempotentComplete D]
  F : C ⥤ D
abbrev JFKaUnCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaUnCoVaQData C
open Classical in
noncomputable abbrev JFKaUnCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaUnCoVaQInputOf C) : Prop := letI := S.d; letI := S.h; (Idempotents.karoubiUniversal₂ C S.D).functor.obj S.F = (Idempotents.functorExtension₂ C S.D).obj S.F
end KaroubiUniversalCompletedValues
end Leanify.Types
