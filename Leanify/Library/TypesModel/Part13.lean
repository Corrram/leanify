import Leanify.Library.TypesModel.Base
import Leanify.Library.TypesModel.Part11

namespace Leanify.Types
variable {α β : Type}

section LocalizedBifunctorTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocBiFnTrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  C1 : Type
  D1 : Type
  [c1 : Leanify.Types.SmallCategory C1]
  [d1 : Leanify.Types.SmallCategory D1]
  L1 : C1 ⥤ D1
  W1 : MorphismProperty C1
  [a1 : L1.IsLocalization W1]
  [b1 : W1.ContainsIdentities]
  X1 : C1
  C2 : Type
  D2 : Type
  [c2 : Leanify.Types.SmallCategory C2]
  [d2 : Leanify.Types.SmallCategory D2]
  L2 : C2 ⥤ D2
  W2 : MorphismProperty C2
  [a2 : L2.IsLocalization W2]
  [b2 : W2.ContainsIdentities]
  X2 : C2
  F : C1 ⥤ C2 ⥤ C
  G : C1 ⥤ C2 ⥤ C
  H : D1 ⥤ D2 ⥤ C
  K : D1 ⥤ D2 ⥤ C
  [r : Localization.Lifting₂ L1 L2 W1 W2 F H]
  [s : Localization.Lifting₂ L1 L2 W1 W2 G K]
  t : F ⟶ G
abbrev JFLocBiFnTrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocBiFnTrVlQData C
open Classical in
noncomputable abbrev JFLocBiFnTrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocBiFnTrVlQInputOf C) : Prop := letI := S.c1; letI := S.d1; letI := S.a1; letI := S.b1; letI := S.c2; letI := S.d2; letI := S.a2; letI := S.b2; letI := S.r; letI := S.s; ((Localization.lift₂NatTrans S.L1 S.L2 S.W1 S.W2 S.F S.G S.H S.K S.t).app (S.L1.obj S.X1)).app (S.L2.obj S.X2) = (((Localization.Lifting₂.iso S.L1 S.L2 S.W1 S.W2 S.F S.H).hom).app S.X1).app S.X2 ≫ ((S.t).app S.X1).app S.X2 ≫ (((Localization.Lifting₂.iso S.L1 S.L2 S.W1 S.W2 S.G S.K).inv).app S.X1).app S.X2
end LocalizedBifunctorTransformationValues
section LocalizationInversePathValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocInvPathVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty D
  F : D ⥤ C
  h : W.IsInvertedBy F
  X : D
  Y : D
  f : X ⟶ Y
  w : W f
abbrev JFLocInvPathVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocInvPathVlQData C
open Classical in
noncomputable abbrev JFLocInvPathVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocInvPathVlQInputOf C) : letI := S.d; S.F.obj S.Y ⟶ S.F.obj S.X := letI := S.d; (Localization.Construction.liftToPathCategory S.F S.h).map (Localization.Construction.ψ₂ S.W S.f S.w)
open Classical in
noncomputable abbrev JFLocInvPathVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocInvPathVlQInputOf C) : letI := S.d; S.F.obj S.Y ⟶ S.F.obj S.X := letI := S.d; letI := S.h S.f S.w; CategoryTheory.inv (S.F.map S.f)
end LocalizationInversePathValues
section LocalizationWhiskeringComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocWhCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  L : C ⥤ D
  [h : L.IsLocalization W]
  F : D ⥤ E
  G : D ⥤ E
  t : F ⟶ G
  X : C
abbrev JFLocWhCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocWhCpQData C
open Classical in
noncomputable abbrev JFLocWhCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocWhCpQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; ((Localization.whiskeringLeftFunctor' S.L S.W S.E).map S.t).app S.X = S.t.app (S.L.obj S.X)
end LocalizationWhiskeringComponents
section StrictPseudofunctorAdjunctionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrPsAdjUnQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : StrictPseudofunctor C D
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  a : Bicategory.Adjunction f g
abbrev JFStrPsAdjUnQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStrPsAdjUnQData C
open Classical in
noncomputable abbrev JFStrPsAdjUnQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStrPsAdjUnQInputOf C) : Prop := letI := S.d; (S.F.mapAdjunction S.a).unit = eqToHom (S.F.map_id S.X).symm ≫ S.F.map₂ S.a.unit ≫ eqToHom (S.F.map_comp S.f S.g)
end StrictPseudofunctorAdjunctionUnits
section FiberwiseColimitEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFibColEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  H : Type
  [h : Leanify.Types.SmallCategory H]
  [a : ∀ c, HasColimitsOfShape (F.obj c) H]
  G : Grothendieck F ⥤ H
  X : C
abbrev JFFibColEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFibColEvQData C
open Classical in
noncomputable abbrev JFFibColEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFibColEvQInputOf C) : Prop := letI := S.h; letI := S.a; (fiberwiseColimCompEvaluationIso (F := S.F) (H := S.H) S.X).hom.app S.G = 𝟙 _
end FiberwiseColimitEvaluation
section CommaMapEquivalenceUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmMapEqUnitCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  B : Type
  V : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  [v : Leanify.Types.SmallCategory V]
  L : C ⥤ E
  R : D ⥤ E
  M : A ⥤ V
  N : B ⥤ V
  G : C ⥤ A
  H : D ⥤ B
  F : E ⥤ V
  p : G ⋙ M ⟶ L ⋙ F
  q : R ⋙ F ⟶ H ⋙ N
  [i : IsIso q]
  X : Comma M N
  Y : StructuredArrow X (Comma.map p q)
abbrev JFCmMapEqUnitCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmMapEqUnitCpQData C
open Classical in
noncomputable abbrev JFCmMapEqUnitCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmMapEqUnitCpQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.v; letI := S.i; ((StructuredArrow.commaMapEquivalenceUnitIso S.p S.q S.X).hom.app S.Y).right = 𝟙 _
end CommaMapEquivalenceUnitComponents
section CommaMapEquivalenceCounitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmMapEqCounitCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  B : Type
  V : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  [v : Leanify.Types.SmallCategory V]
  L : C ⥤ E
  R : D ⥤ E
  M : A ⥤ V
  N : B ⥤ V
  G : C ⥤ A
  H : D ⥤ B
  F : E ⥤ V
  p : G ⋙ M ⟶ L ⋙ F
  q : R ⋙ F ⟶ H ⋙ N
  [i : IsIso q]
  X : Comma M N
  Y : Comma (StructuredArrow.map₂ (𝟙 (M.obj X.left)) p) (StructuredArrow.map₂ X.hom (CategoryTheory.inv q))
abbrev JFCmMapEqCounitCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmMapEqCounitCpQData C
open Classical in
noncomputable abbrev JFCmMapEqCounitCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmMapEqCounitCpQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.v; letI := S.i; ((StructuredArrow.commaMapEquivalenceCounitIso S.p S.q S.X).hom.app S.Y).left = 𝟙 _
end CommaMapEquivalenceCounitComponents
section DenseSitePushforwardFamilies
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeSiPuFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  K : GrothendieckTopology D
  G : C ⥤ D
  [c : G.IsCoverDense K]
  [l : G.IsLocallyFull K]
  P : Dᵒᵖ ⥤ Type
  Q : Sheaf K Type
  f : G.op ⋙ P ⟶ G.op ⋙ Q.obj
  X : D
  x : P.obj (Opposite.op X)
abbrev JFDeSiPuFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeSiPuFaQData C
open Classical in
noncomputable abbrev JFDeSiPuFaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeSiPuFaQInputOf C) : Prop := letI := S.d; letI := S.c; letI := S.l; (Functor.IsCoverDense.Types.pushforwardFamily S.f S.x).Compatible
end DenseSitePushforwardFamilies
section DenseSitePresheafComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeSiPrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  K : GrothendieckTopology D
  G : C ⥤ D
  [c : G.IsCoverDense K]
  [l : G.IsLocallyFull K]
  A : Type
  [b : Leanify.Types.SmallCategory A]
  P : Sheaf K A
  Q : Sheaf K A
  i : G.op ⋙ P.obj ≅ G.op ⋙ Q.obj
abbrev JFDeSiPrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeSiPrCpQData C
open Classical in
noncomputable abbrev JFDeSiPrCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeSiPrCpQInputOf C) : Prop := letI := S.d; letI := S.c; letI := S.l; letI := S.b; Functor.whiskerLeft S.G.op (Functor.IsCoverDense.presheafIso S.i).hom = S.i.hom
end DenseSitePresheafComparisons
section DenseSubsiteSheafificationMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeSuShMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  G : C ⥤ D
  [c : G.IsDenseSubsite J K]
  [e : (G.sheafPushforwardContinuous A J K).IsEquivalence]
  [w : HasWeakSheafify J A]
  P : Dᵒᵖ ⥤ A
  Q : Sheaf K A
  R : Sheaf K A
  f : (Functor.IsDenseSubsite.sheafifyOfIsEquivalence J K G A).obj P ⟶ Q
  g : Q ⟶ R
abbrev JFDeSuShMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeSuShMaQData C
open Classical in
noncomputable abbrev JFDeSuShMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeSuShMaQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.c; letI := S.e; letI := S.w; Functor.IsDenseSubsite.sheafifyHomEquivOfIsEquivalence S.J S.K S.G (S.f ≫ S.g) = Functor.IsDenseSubsite.sheafifyHomEquivOfIsEquivalence S.J S.K S.G S.f ≫ S.g.hom
end DenseSubsiteSheafificationMaps
section CardinalFilteredParallelCocones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCdFiPaCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [r : Fact κ.IsRegular]
  [f : IsCardinalFiltered C κ]
  K : Type
  h : HasCardinalLT K κ
  X : C
  Y : C
  g : K → (X ⟶ Y)
  k : K
abbrev JFCdFiPaCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCdFiPaCoQData C
open Classical in
noncomputable abbrev JFCdFiPaCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCdFiPaCoQInputOf C) : S.X ⟶ (letI := S.r; letI := S.f; IsCardinalFiltered.coeq S.g S.h) := letI := S.r; letI := S.f; S.g S.k ≫ IsCardinalFiltered.coeqHom S.g S.h
open Classical in
noncomputable abbrev JFCdFiPaCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCdFiPaCoQInputOf C) : S.X ⟶ (letI := S.r; letI := S.f; IsCardinalFiltered.coeq S.g S.h) := letI := S.r; letI := S.f; IsCardinalFiltered.toCoeq S.g S.h
end CardinalFilteredParallelCocones
section JoinsOfEquivalencesOnObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJnEqObQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  B : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [b : Leanify.Types.SmallCategory B]
  i : C ≌ E
  j : D ≌ B
  X : C
abbrev JFJnEqObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJnEqObQData C
open Classical in
noncomputable abbrev JFJnEqObQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnEqObQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; (Join.mapPairEquiv S.i S.j).functor.obj (Join.left S.X) = Join.left (S.i.functor.obj S.X)
end JoinsOfEquivalencesOnObjects
section RefinedZeroHypercoverComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfZeHyCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  [h : J.IsStableUnderComposition]
  T : C
  E : J.ZeroHypercover.{0} T
  F : ∀ i, J.ZeroHypercover.{0} (E.X i)
  i : E.I₀
  j : (F i).I₀
abbrev JFRfZeHyCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfZeHyCoQData C
open Classical in
noncomputable abbrev JFRfZeHyCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfZeHyCoQInputOf C) : (S.F S.i).X S.j ⟶ S.T := letI := S.h; (Precoverage.ZeroHypercover.bind S.E S.F).f ⟨S.i, S.j⟩
open Classical in
noncomputable abbrev JFRfZeHyCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfZeHyCoQInputOf C) : (S.F S.i).X S.j ⟶ S.T := (S.F S.i).f S.j ≫ S.E.f S.i
end RefinedZeroHypercoverComponents
section PrecoverPullbackSymmetry
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCoPuSyQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  E : PreZeroHypercover.{0} Y
  [h : ∀ i, HasPullback f (E.f i)]
  [g : ∀ i, HasPullback (E.f i) f]
abbrev JFPrCoPuSyQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCoPuSyQData C
open Classical in
noncomputable abbrev JFPrCoPuSyQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCoPuSyQInputOf C) : Prop := letI := S.h; letI := S.g; (PreZeroHypercover.pullbackIso S.f S.E).hom.s₀ = id
end PrecoverPullbackSymmetry
section PrehypercoverIndexFunctors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHyIxFnQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E.Hom F
  i : E.I₀
abbrev JFPrHyIxFnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHyIxFnQData C
open Classical in
noncomputable abbrev JFPrHyIxFnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyIxFnQInputOf C) : Prop := (PreOneHypercover.Hom.mapMulticospan S.f).obj (.left S.i) = .left (S.f.s₀ S.i)
end PrehypercoverIndexFunctors
section PrehypercoverForkLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHyFoLQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : D
  E : PreOneHypercover.{0} X
  c : Cofan E.X
  h : IsColimit c
  e : Cofan E.Y'
  g : IsColimit e
  P : Dᵒᵖ ⥤ C
abbrev JFPrHyFoLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHyFoLQData C
open Classical in
noncomputable abbrev JFPrHyFoLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyFoLQInputOf C) : (letI := S.d; S.P.obj (Opposite.op S.X)) ⟶ (letI := S.d; S.P.obj (Opposite.op S.c.pt)) := letI := S.d; (PreOneHypercover.forkOfIsColimit S.E S.h S.g S.P).ι
open Classical in
noncomputable abbrev JFPrHyFoLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyFoLQInputOf C) : (letI := S.d; S.P.obj (Opposite.op S.X)) ⟶ (letI := S.d; S.P.obj (Opposite.op S.c.pt)) := letI := S.d; S.P.map (Cofan.IsColimit.desc S.h S.E.f).op
end PrehypercoverForkLegs
section ReflexiveLoopRelations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfLoRelQData (C : Type) where
  [r : ReflQuiver.{0} C]
  X : C
abbrev JFRfLoRelQInputOf (C : Type) := JFRfLoRelQData C
open Classical in
noncomputable abbrev JFRfLoRelQLawOf {C : Type} (S : JFRfLoRelQInputOf C) : Prop := letI := S.r; Cat.FreeReflRel C S.X S.X (Quiver.Hom.toPath (ReflQuiver.id S.X)) .nil
end ReflexiveLoopRelations
section PresheafGeneratorsUnderQuotients
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrGeQuQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  p : F ⟶ G
  [e : Epi p]
  I : Type
  X : I → Cᵒᵖ
  x : ∀ i, F.obj (X i)
  h : PresheafIsGeneratedBy F x
abbrev JFPrGeQuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrGeQuQData C
open Classical in
noncomputable abbrev JFPrGeQuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrGeQuQInputOf C) : Prop := PresheafIsGeneratedBy S.G (X := S.X) (fun i ↦ S.p.app (S.X i) (S.x i))
end PresheafGeneratorsUnderQuotients
section GaloisFiberTransports
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaFiTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [g : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [i : PreGaloisCategory.FiberFunctor F]
  A : C
  [a : PreGaloisCategory.IsGalois A]
  x : F.obj A
  y : F.obj A
abbrev JFGaFiTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaFiTrQData C
open Classical in
noncomputable abbrev JFGaFiTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaFiTrQInputOf C) : Prop := letI := S.g; letI := S.i; letI := S.a; S.F.map ((PreGaloisCategory.evaluationEquivOfIsGalois S.F S.A S.x).symm S.y).hom S.x = S.y
end GaloisFiberTransports
section PresheafOverlapComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrOvCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasPullbacks D]
  [p : HasProducts.{0} C]
  X : D
  R : Presieve X
  P : Dᵒᵖ ⥤ C
abbrev JFPrOvCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrOvCpQData C
open Classical in
noncomputable abbrev JFPrOvCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrOvCpQInputOf C) : (letI := S.d; S.P.obj (Opposite.op S.X)) ⟶ (letI := S.d; letI := S.h; letI := S.p; Presheaf.secondObj S.R S.P) := letI := S.d; letI := S.h; letI := S.p; Presheaf.forkMap S.R S.P ≫ Presheaf.firstMap S.R S.P
open Classical in
noncomputable abbrev JFPrOvCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrOvCpQInputOf C) : (letI := S.d; S.P.obj (Opposite.op S.X)) ⟶ (letI := S.d; letI := S.h; letI := S.p; Presheaf.secondObj S.R S.P) := letI := S.d; letI := S.h; letI := S.p; Presheaf.forkMap S.R S.P ≫ Presheaf.secondMap S.R S.P
end PresheafOverlapComparisons
section SheafCohomologyAdditivity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCoAdQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasSheafify J AddCommGrpCat.{0}]
  [t : HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  F : Sheaf J AddCommGrpCat.{0}
  G : Sheaf J AddCommGrpCat.{0}
  f : F ⟶ G
  g : F ⟶ G
  n : ℕ
abbrev JFShCoAdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCoAdQData C
open Classical in
noncomputable abbrev JFShCoAdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCoAdQInputOf C) : Prop := letI := S.h; letI := S.t; (Sheaf.functorH S.J S.n).map (S.f + S.g) = (Sheaf.functorH S.J S.n).map S.f + (Sheaf.functorH S.J S.n).map S.g
end SheafCohomologyAdditivity
section ConcreteMatchingFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnMaFaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  P : Cᵒᵖ ⥤ Type
  R : J.Cover X
  x : P.obj (Opposite.op X)
  i : R.Arrow
abbrev JFCnMaFaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnMaFaVlQData C
open Classical in
noncomputable abbrev JFCnMaFaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnMaFaVlQInputOf C) : Prop := Meq.mk (P := S.P) S.R S.x S.i = S.P.map S.i.f.op S.x
end ConcreteMatchingFamilyValues
section LocalSheafFactorizationMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoShFaMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [w : HasWeakSheafify J (Type)]
  m : ConcreteCategory.FunctorialSurjectiveInjectiveFactorizationData (Type)
  f : Arrow (Sheaf J (Type))
abbrev JFLoShFaMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoShFaMaQData C
open Classical in
noncomputable abbrev JFLoShFaMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoShFaMaQInputOf C) : Prop := letI := S.w; Sheaf.IsLocallySurjective ((Sheaf.functorialLocallySurjectiveInjectiveFactorization S.J S.m).i.app S.f)
end LocalSheafFactorizationMaps
section OppositeModuleEmbeddingFaithfulness
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpMoEmFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [g : IsGrothendieckAbelian.{0} C]
  D : Type
  [d : CategoryTheory.SmallCategory D]
  [n : Nonempty D]
  F : D ⥤ Cᵒᵖ
abbrev JFOpMoEmFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpMoEmFaQData C
open Classical in
noncomputable abbrev JFOpMoEmFaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpMoEmFaQInputOf C) : Prop := letI := S.a; letI := S.g; letI := S.d; (Abelian.IsGrothendieckAbelian.OppositeModuleEmbedding.embedding S.F).Faithful
end OppositeModuleEmbeddingFaithfulness
section DescentAcrossAbelianEpimorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDsAbEpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  T : C
  f : X ⟶ Y
  [e : Epi f]
  g : X ⟶ T
  h : kernel.ι f ≫ g = 0
abbrev JFDsAbEpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDsAbEpQData C
open Classical in
noncomputable abbrev JFDsAbEpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDsAbEpQInputOf C) : S.X ⟶ S.T := letI := S.a; letI := S.e; S.f ≫ Abelian.epiDesc S.f S.g S.h
open Classical in
noncomputable abbrev JFDsAbEpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDsAbEpQInputOf C) : S.X ⟶ S.T := S.g
end DescentAcrossAbelianEpimorphisms
section CoimageStrongFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoStFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFCoStFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoStFaQData C
open Classical in
noncomputable abbrev JFCoStFaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoStFaQInputOf C) : S.X ⟶ S.Y := letI := S.a; let u := Abelian.coimageStrongEpiMonoFactorisation S.f; u.e ≫ u.m
open Classical in
noncomputable abbrev JFCoStFaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoStFaQInputOf C) : S.X ⟶ S.Y := S.f
end CoimageStrongFactorizations
section PromotedFunctorArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFnArQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  [t : Bicategory.Strict D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFPrFnArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFnArQData C
open Classical in
noncomputable abbrev JFPrFnArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFnArQInputOf C) : Prop := letI := S.d; letI := S.t; S.F.toPseudofunctor'.map (⟨S.f⟩ : LocallyDiscrete.mk S.X ⟶ LocallyDiscrete.mk S.Y) = S.F.map S.f
end PromotedFunctorArrows
section LocallyDiscretePseudofunctorArrows
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local simp] Bicategory.Strict.leftUnitor_eqToIso Bicategory.Strict.rightUnitor_eqToIso Bicategory.Strict.associator_eqToIso
structure JFLoDiPsFnArQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  [h : Bicategory.IsLocallyDiscrete C]
  [c : Bicategory.Strict C]
  [t : Bicategory.Strict D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  a : f ⟶ g
abbrev JFLoDiPsFnArQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLoDiPsFnArQData C
open Classical in
noncomputable abbrev JFLoDiPsFnArQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLoDiPsFnArQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.c; letI := S.t; (pseudofunctorOfIsLocallyDiscrete S.F.obj S.F.map (fun x ↦ eqToIso (S.F.map_id x)) (fun f g ↦ eqToIso (S.F.map_comp f g))).map₂ S.a = eqToHom (congrArg S.F.map (obj_ext_of_isDiscrete S.a))
end LocallyDiscretePseudofunctorArrows
section LocallyDiscreteOplaxFunctorArrows
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local simp] Bicategory.Strict.leftUnitor_eqToIso Bicategory.Strict.rightUnitor_eqToIso Bicategory.Strict.associator_eqToIso
structure JFLoDiOpFnArQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  [h : Bicategory.IsLocallyDiscrete C]
  [c : Bicategory.Strict C]
  [t : Bicategory.Strict D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  a : f ⟶ g
abbrev JFLoDiOpFnArQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLoDiOpFnArQData C
open Classical in
noncomputable abbrev JFLoDiOpFnArQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLoDiOpFnArQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.c; letI := S.t; (oplaxFunctorOfIsLocallyDiscrete S.F.obj S.F.map (fun x ↦ eqToHom (S.F.map_id x)) (fun f g ↦ eqToHom (S.F.map_comp f g))).map₂ S.a = eqToHom (congrArg S.F.map (obj_ext_of_isDiscrete S.a))
end LocallyDiscreteOplaxFunctorArrows
section LocallyDiscretePseudofunctorCompositions
open CategoryTheory CategoryTheory.Limits Opposite
attribute [local simp] Bicategory.Strict.leftUnitor_eqToIso Bicategory.Strict.rightUnitor_eqToIso Bicategory.Strict.associator_eqToIso
structure JFLoDiPsFnCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  [t : Bicategory.Strict D]
  F : C ⥤ D
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFLoDiPsFnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoDiPsFnCpQData C
open Classical in
noncomputable abbrev JFLoDiPsFnCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoDiPsFnCpQInputOf C) : Prop := letI := S.d; letI := S.t; (LocallyDiscrete.mkPseudofunctor S.F.obj S.F.map (fun x ↦ eqToIso (S.F.map_id x)) (fun f g ↦ eqToIso (S.F.map_comp f g))).mapComp (⟨S.f⟩ : LocallyDiscrete.mk S.X ⟶ LocallyDiscrete.mk S.Y) (⟨S.g⟩ : LocallyDiscrete.mk S.Y ⟶ LocallyDiscrete.mk S.Z) = eqToIso (S.F.map_comp S.f S.g)
end LocallyDiscretePseudofunctorCompositions
section WhiskeredKanExtensionFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
open Bicategory
structure JFWhKaExFacQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : X ⟶ Y
  g : X ⟶ Z
  h : Z ⟶ W
  [a : Bicategory.HasLeftKanExtension f g]
  [b : Bicategory.Lan.CommuteWith f g h]
  t : Bicategory.LeftExtension f (g ≫ h)
abbrev JFWhKaExFacQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFWhKaExFacQData C
open Classical in
noncomputable abbrev JFWhKaExFacQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFWhKaExFacQInputOf C) : Prop := letI := S.a; letI := S.b; let H := Bicategory.Lan.CommuteWith.isKan S.f S.g S.h; ((Bicategory.lanLeftExtension S.f S.g).whisker S.h).unit ≫ S.f ◁ H.desc S.t = S.t.unit
end WhiskeredKanExtensionFactorizations
section WhiskeredKanLiftFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
open Bicategory
structure JFWhKaLiFacQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  W : C
  f : Y ⟶ X
  g : Z ⟶ X
  h : W ⟶ Z
  [a : Bicategory.HasLeftKanLift f g]
  [b : Bicategory.LanLift.CommuteWith f g h]
  t : Bicategory.LeftLift f (h ≫ g)
abbrev JFWhKaLiFacQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFWhKaLiFacQData C
open Classical in
noncomputable abbrev JFWhKaLiFacQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFWhKaLiFacQInputOf C) : Prop := letI := S.a; letI := S.b; let H := Bicategory.LanLift.CommuteWith.isKan S.f S.g S.h; ((Bicategory.lanLiftLeftLift S.f S.g).whisker S.h).unit ≫ H.desc S.t ▷ S.f = S.t.unit
end WhiskeredKanLiftFactorizations
section SingleObjectDirectedDiagrams
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSnObDiDaQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [r : Fact κ.IsRegular]
  X : C
  Y : C
abbrev JFSnObDiDaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSnObDiDaQData C
open Classical in
noncomputable abbrev JFSnObDiDaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSnObDiDaQInputOf C) : Prop := letI := S.r; ((IsCardinalFiltered.exists_cardinal_directed.Diagram.single (κ := S.κ) S.X).P S.Y ↔ S.X = S.Y)
end SingleObjectDirectedDiagrams
section DirectedTerminalExtensions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDirTeExQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [r : Fact κ.IsRegular]
  I : Type
  D : I → IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal C κ
  h : HasCardinalLT I κ
  X : C
  u : ∀ i, (D i).top ⟶ X
abbrev JFDirTeExQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDirTeExQData C
open Classical in
noncomputable abbrev JFDirTeExQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDirTeExQInputOf C) : Prop := letI := S.r; (IsCardinalFiltered.exists_cardinal_directed.D₂ S.D S.h S.u).P S.X
end DirectedTerminalExtensions
section PointwiseSheafExtensionLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtShExLiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  G : D ⥤ E
  J : GrothendieckTopology D
  K : GrothendieckTopology E
  [c : G.IsCocontinuous J K]
  F : Dᵒᵖ ⥤ C
  h : Presheaf.IsSheaf J F
  R : Eᵒᵖ ⥤ C
  a : G.op ⋙ R ⟶ F
  r : (Functor.RightExtension.mk _ a).IsPointwiseRightKanExtension
  X : E
  U : K.Cover X
  s : Multifork (U.index R)
  j : StructuredArrow (Opposite.op X) G.op
abbrev JFPtShExLiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtShExLiQData C
open Classical in
noncomputable abbrev JFPtShExLiQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtShExLiQInputOf C) : (letI := S.d; letI := S.e; letI := S.c; S.s.pt) ⟶ (letI := S.d; letI := S.e; letI := S.c; S.F.obj S.j.right) := letI := S.d; letI := S.e; letI := S.c; RanIsSheafOfIsCocontinuous.lift S.h S.r S.s ≫ S.R.map S.j.hom ≫ S.a.app S.j.right
open Classical in
noncomputable abbrev JFPtShExLiQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtShExLiQInputOf C) : (letI := S.d; letI := S.e; letI := S.c; S.s.pt) ⟶ (letI := S.d; letI := S.e; letI := S.c; S.F.obj S.j.right) := letI := S.d; letI := S.e; letI := S.c; RanIsSheafOfIsCocontinuous.liftAux S.h S.a S.s S.j.hom.unop
end PointwiseSheafExtensionLifts
section HypercoverMatchingLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyMaLiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology D
  H : J.OneHypercoverFamily.{0}
  P : Dᵒᵖ ⥤ C
  h : ∀ ⦃X : D⦄ (E : J.OneHypercover X) (_ : H E), Nonempty (IsLimit (E.multifork P))
  X : D
  R : Sieve X
  E : J.OneHypercover X
  b : H E
  l : E.sieve₀ ≤ R
  F : Multifork (GrothendieckTopology.Cover.index ⟨R, J.superset_covering l E.mem₀⟩ P)
  i : E.I₀
abbrev JFHyMaLiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyMaLiQData C
open Classical in
noncomputable abbrev JFHyMaLiQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyMaLiQInputOf C) : (letI := S.d; S.F.pt) ⟶ (letI := S.d; S.P.obj (Opposite.op (S.E.X S.i))) := letI := S.d; GrothendieckTopology.OneHypercoverFamily.IsSheafIff.lift S.h S.b S.l S.F ≫ S.P.map (S.E.f S.i).op
open Classical in
noncomputable abbrev JFHyMaLiQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyMaLiQInputOf C) : (letI := S.d; S.F.pt) ⟶ (letI := S.d; S.P.obj (Opposite.op (S.E.X S.i))) := letI := S.d; S.F.ι ⟨_, S.E.f S.i, S.l _ (Sieve.ofArrows_mk _ _ _)⟩
end HypercoverMatchingLifts
section RightExtensionCounitSquares
open CategoryTheory CategoryTheory.Limits Opposite
open Bicategory
structure JFRiExCoSqQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Z
  t : Bicategory.RightExtension f g
  u : Bicategory.RightExtension f g
  a : t ⟶ u
abbrev JFRiExCoSqQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiExCoSqQData C
open Classical in
noncomputable abbrev JFRiExCoSqQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiExCoSqQInputOf C) : Prop := S.f ◁ S.a.left ≫ Bicategory.RightExtension.counit S.u = Bicategory.RightExtension.counit S.t
end RightExtensionCounitSquares
section OpOpShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
open Pretriangulated.Opposite
structure JFOpOpShCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasShift C ℤ]
  X : C
  n : ℤ
abbrev JFOpOpShCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpOpShCpQData C
open Classical in
noncomputable abbrev JFOpOpShCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpOpShCpQInputOf C) : Prop := letI := S.h; (Pretriangulated.Opposite.OpOpCommShift.iso C S.n).hom.app S.X = ((Pretriangulated.shiftFunctorOpIso C (-S.n) S.n (neg_add_cancel S.n)).hom.app (Opposite.op S.X)).op ≫ (Pretriangulated.shiftFunctorOpIso Cᵒᵖ S.n (-S.n) (add_neg_cancel S.n)).inv.app (Opposite.op (Opposite.op S.X))
end OpOpShiftComponents
section UnopUnopShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
open Pretriangulated.Opposite
structure JFUnUnShCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasShift C ℤ]
  X : Cᵒᵖᵒᵖ
  n : ℤ
abbrev JFUnUnShCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnUnShCpQData C
open Classical in
noncomputable abbrev JFUnUnShCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnUnShCpQInputOf C) : Prop := letI := S.h; (Pretriangulated.Opposite.UnopUnopCommShift.iso C S.n).hom.app S.X = ((Pretriangulated.shiftFunctorOpIso Cᵒᵖ S.n (-S.n) (add_neg_cancel S.n)).hom.app S.X).unop.unop ≫ ((Pretriangulated.shiftFunctorOpIso C (-S.n) S.n (neg_add_cancel S.n)).inv.app S.X.unop).unop
end UnopUnopShiftComponents
section RestrictedYonedaPresheafMappings
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReYoPrMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  a : F ⟶ A
  b : G ⟶ A
  f : F ⟶ G
  h : f ≫ b = a
  X : C
  t : yoneda.obj X ⟶ A
  u : OverPresheafAux.OverArrows a t
abbrev JFReYoPrMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReYoPrMaQData C
open Classical in
noncomputable abbrev JFReYoPrMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReYoPrMaQInputOf C) : Prop := ((OverPresheafAux.restrictedYonedaObjMap₁ S.f S.h).app (Opposite.op (CostructuredArrow.mk S.t)) S.u).val = S.f.app (Opposite.op S.X) S.u.val
end RestrictedYonedaPresheafMappings
section YonedaCollectionFirstProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoClFiPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  G : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  f : F ⟶ G
  X : C
  u : OverPresheafAux.YonedaCollection F X
abbrev JFYoClFiPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoClFiPrQData C
open Classical in
noncomputable abbrev JFYoClFiPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoClFiPrQInputOf C) : Prop := OverPresheafAux.YonedaCollection.fst ((OverPresheafAux.yonedaCollectionPresheafMap₁ S.f).app (Opposite.op S.X) S.u) = S.u.fst
end YonedaCollectionFirstProjections
section RepresentableSliceYonedaComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReSlYoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  X : CostructuredArrow yoneda A
  Y : CostructuredArrow yoneda A
  f : X ⟶ Y
abbrev JFReSlYoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReSlYoCpQData C
open Classical in
noncomputable abbrev JFReSlYoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReSlYoCpQInputOf C) : Prop := let u := CostructuredArrow.toOverCompOverEquivPresheafCostructuredArrow S.A; (CostructuredArrow.toOver yoneda S.A ⋙ (overEquivPresheafCostructuredArrow S.A).functor).map S.f ≫ u.hom.app S.Y = u.hom.app S.X ≫ yoneda.map S.f
end RepresentableSliceYonedaComparisons
section ConnectedCostructuredConeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnCoCnRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  J : Type
  [d : Leanify.Types.SmallCategory D]
  [j : Leanify.Types.SmallCategory J]
  [c : IsConnected J]
  K : C ⥤ D
  B : D
  F : J ⥤ CostructuredArrow K B
  s : Cone (F ⋙ CostructuredArrow.proj K B)
abbrev JFCnCoCnRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnCoCnRcQData C
open Classical in
noncomputable abbrev JFCnCoCnRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnCoCnRcQInputOf C) : Prop := letI := S.d; letI := S.j; letI := S.c; (CostructuredArrow.proj S.K S.B).mapCone (CostructuredArrow.CreatesConnected.raiseCone S.s) = S.s
end ConnectedCostructuredConeRecovery
section BimonoidUnitUnderlyingMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiUnMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  M : Bimon C
abbrev JFBiUnMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiUnMaQData C
open Classical in
noncomputable abbrev JFBiUnMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiUnMaQInputOf C) : (letI := S.m; letI := S.b; S.M.X.X) ⟶ (letI := S.m; letI := S.b; S.M.X.X) := letI := S.m; letI := S.b; (Bimon.equivMonComonUnitIsoAppX S.M).hom.hom
open Classical in
noncomputable abbrev JFBiUnMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiUnMaQInputOf C) : (letI := S.m; letI := S.b; S.M.X.X) ⟶ (letI := S.m; letI := S.b; S.M.X.X) := letI := S.m; letI := S.b; (Bimon.equivMonComonUnitIsoAppXAux S.M).hom
end BimonoidUnitUnderlyingMaps
section BimonoidCounitUnderlyingMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCoMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  M : Mon (Comon C)
abbrev JFBiCoMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiCoMaQData C
open Classical in
noncomputable abbrev JFBiCoMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoMaQInputOf C) : (letI := S.m; letI := S.b; S.M.X.X) ⟶ (letI := S.m; letI := S.b; S.M.X.X) := letI := S.m; letI := S.b; (Bimon.equivMonComonCounitIsoAppX S.M).hom.hom
open Classical in
noncomputable abbrev JFBiCoMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoMaQInputOf C) : (letI := S.m; letI := S.b; S.M.X.X) ⟶ (letI := S.m; letI := S.b; S.M.X.X) := letI := S.m; letI := S.b; (Bimon.equivMonComonCounitIsoAppXAux S.M).hom
end BimonoidCounitUnderlyingMaps
section FrobeniusAdjunctionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrAdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : CartesianMonoidalCategory C]
  [b : CartesianMonoidalCategory D]
  F : C ⥤ D
  L : D ⥤ C
  h : L ⊣ F
  [p : PreservesLimitsOfShape (Discrete WalkingPair) L]
  [f : F.Full]
  [g : F.Faithful]
  X : C
abbrev JFFrAdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrAdCpQData C
open Classical in
noncomputable abbrev JFFrAdCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrAdCpQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; IsIso (frobeniusMorphism S.F S.h S.X).natTrans
end FrobeniusAdjunctionComponents
section TransportedMonoidalUnitMaps
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFTrMoUnMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  [n : MonoidalCategory D]
  F : D ⥤ C
  G : D ⥤ C
  [f : F.Monoidal]
  i : F ≅ G
abbrev JFTrMoUnMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrMoUnMaQData C
open Classical in
noncomputable abbrev JFTrMoUnMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrMoUnMaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; 𝟙_ C) ⟶ (letI := S.d; letI := S.m; letI := S.n; S.G.obj (𝟙_ S.D)) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; (Functor.Monoidal.coreMonoidalTransport S.i).εIso.hom
open Classical in
noncomputable abbrev JFTrMoUnMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrMoUnMaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; 𝟙_ C) ⟶ (letI := S.d; letI := S.m; letI := S.n; S.G.obj (𝟙_ S.D)) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; (Functor.Monoidal.εIso S.F).hom ≫ S.i.hom.app (𝟙_ S.D)
end TransportedMonoidalUnitMaps
section DialecticaAssociatorSources
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiAsSoQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasFiniteProducts C]
  [h : HasPullbacks C]
  X : Dial C
  Y : Dial C
  Z : Dial C
abbrev JFDiAsSoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiAsSoQData C
open Classical in
noncomputable abbrev JFDiAsSoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiAsSoQInputOf C) : (letI := S.p; letI := S.h; (S.X.src ⨯ S.Y.src) ⨯ S.Z.src) ⟶ (letI := S.p; letI := S.h; S.X.src ⨯ (S.Y.src ⨯ S.Z.src)) := letI := S.p; letI := S.h; (Dial.associatorImpl S.X S.Y S.Z).hom.f
open Classical in
noncomputable abbrev JFDiAsSoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiAsSoQInputOf C) : (letI := S.p; letI := S.h; (S.X.src ⨯ S.Y.src) ⨯ S.Z.src) ⟶ (letI := S.p; letI := S.h; S.X.src ⨯ (S.Y.src ⨯ S.Z.src)) := letI := S.p; letI := S.h; (prod.associator S.X.src S.Y.src S.Z.src).hom
end DialecticaAssociatorSources
section AdditiveScalarRestrictionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdScReMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory D]
  [z : MonoidalCategory.MonoidalLeftAction D C]
  A : D
  B : D
  [a : AddMonObj A]
  [b : AddMonObj B]
  f : A ⟶ B
  [h : IsAddMonHom f]
  X : AddMod C B
  Y : AddMod C B
  g : X ⟶ Y
abbrev JFAdScReMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdScReMaQData C
open Classical in
noncomputable abbrev JFAdScReMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdScReMaQInputOf C) : (letI := S.d; letI := S.m; letI := S.z; letI := S.a; letI := S.b; letI := S.h; S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.z; letI := S.a; letI := S.b; letI := S.h; S.Y.X) := letI := S.d; letI := S.m; letI := S.z; letI := S.a; letI := S.b; letI := S.h; ((AddMod.comap S.f).map S.g).hom
open Classical in
noncomputable abbrev JFAdScReMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdScReMaQInputOf C) : (letI := S.d; letI := S.m; letI := S.z; letI := S.a; letI := S.b; letI := S.h; S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.z; letI := S.a; letI := S.b; letI := S.h; S.Y.X) := letI := S.d; letI := S.m; letI := S.z; letI := S.a; letI := S.b; letI := S.h; S.g.hom
end AdditiveScalarRestrictionMaps
section AdditiveMonoidCounitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdMoCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  M : AddMon C
abbrev JFAdMoCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdMoCoCpQData C
open Classical in
noncomputable abbrev JFAdMoCoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdMoCoCpQInputOf C) : (letI := S.m; S.M.X) ⟶ (letI := S.m; S.M.X) := letI := S.m; ((AddMon.EquivLaxMonoidalFunctorPUnit.counitIso.{0,0,0} C).hom.app S.M).hom
open Classical in
noncomputable abbrev JFAdMoCoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdMoCoCpQInputOf C) : (letI := S.m; S.M.X) ⟶ (letI := S.m; S.M.X) := letI := S.m; (AddMon.EquivLaxMonoidalFunctorPUnit.counitIsoAux.{0,0,0} C S.M).hom
end AdditiveMonoidCounitComponents
section RestrictedSlicePullbackComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReSlPuCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [m : Q.IsMultiplicative]
  [i : Q.RespectsIso]
  [s : Q.IsStableUnderBaseChange]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  [a : P.IsStableUnderBaseChangeAlong f]
  [b : P.IsStableUnderBaseChangeAlong g]
  [p : P.HasPullbacksAlong f]
  [q : P.HasPullbacksAlong g]
  A : P.Over Q Z
abbrev JFReSlPuCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReSlPuCoQData C
open Classical in
noncomputable abbrev JFReSlPuCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReSlPuCoQInputOf C) : (letI := S.m; letI := S.i; letI := S.s; letI := S.a; letI := S.b; letI := S.p; letI := S.q; pullback S.A.hom (S.f ≫ S.g)) ⟶ (letI := S.m; letI := S.i; letI := S.s; letI := S.a; letI := S.b; letI := S.p; letI := S.q; S.A.left) := letI := S.m; letI := S.i; letI := S.s; letI := S.a; letI := S.b; letI := S.p; letI := S.q; ((MorphismProperty.Over.pullbackComp S.f S.g).hom.app S.A).left ≫ pullback.fst (pullback.snd S.A.hom S.g) S.f ≫ pullback.fst S.A.hom S.g
open Classical in
noncomputable abbrev JFReSlPuCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReSlPuCoQInputOf C) : (letI := S.m; letI := S.i; letI := S.s; letI := S.a; letI := S.b; letI := S.p; letI := S.q; pullback S.A.hom (S.f ≫ S.g)) ⟶ (letI := S.m; letI := S.i; letI := S.s; letI := S.a; letI := S.b; letI := S.p; letI := S.q; S.A.left) := letI := S.m; letI := S.i; letI := S.s; letI := S.a; letI := S.b; letI := S.p; letI := S.q; pullback.fst S.A.hom (S.f ≫ S.g)
end RestrictedSlicePullbackComposites
section ArrowSequenceSuccessorMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArSeSuMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  X : Fin (n+1) → C
  f : ∀ i : Fin n, X i.castSucc ⟶ X i.succ
  i : Fin n
abbrev JFArSeSuMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFArSeSuMaQData C
open Classical in
noncomputable abbrev JFArSeSuMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSeSuMaQInputOf C) : S.X S.i.castSucc ⟶ S.X S.i.succ := (ComposableArrows.mkOfObjOfMapSucc S.X S.f).map' S.i.val (S.i.val + 1) (hjn := S.i.isLt)
open Classical in
noncomputable abbrev JFArSeSuMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSeSuMaQInputOf C) : S.X S.i.castSucc ⟶ S.X S.i.succ := S.f S.i
end ArrowSequenceSuccessorMaps
section ArrowSequenceOneIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArSeOnIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 1
  G : ComposableArrows C 1
  a : F.obj' 0 ≅ G.obj' 0
  b : F.obj' 1 ≅ G.obj' 1
  h : F.map' 0 1 ≫ b.hom = a.hom ≫ G.map' 0 1
abbrev JFArSeOnIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFArSeOnIsQData C
open Classical in
noncomputable abbrev JFArSeOnIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSeOnIsQInputOf C) : S.F.obj' 0 ⟶ S.G.obj' 0 := ComposableArrows.app' (ComposableArrows.isoMk₁ (F := S.F) (G := S.G) S.a S.b S.h).hom 0
open Classical in
noncomputable abbrev JFArSeOnIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSeOnIsQInputOf C) : S.F.obj' 0 ⟶ S.G.obj' 0 := S.a.hom
end ArrowSequenceOneIsomorphisms
section ArrowSequenceSuccessorIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArSeSuIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : ComposableArrows C (n + 1)
  G : ComposableArrows C (n + 1)
  a : F.obj' 0 ≅ G.obj' 0
  b : F.δ₀ ≅ G.δ₀
  h : F.map' 0 1 ≫ ComposableArrows.app' b.hom 0 = a.hom ≫ G.map' 0 1
abbrev JFArSeSuIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFArSeSuIsQData C
open Classical in
noncomputable abbrev JFArSeSuIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSeSuIsQInputOf C) : S.F.obj' 0 ⟶ S.G.obj' 0 := ComposableArrows.app' (ComposableArrows.isoMkSucc (F := S.F) (G := S.G) S.a S.b S.h).hom 0
open Classical in
noncomputable abbrev JFArSeSuIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSeSuIsQInputOf C) : S.F.obj' 0 ⟶ S.G.obj' 0 := S.a.hom
end ArrowSequenceSuccessorIsomorphisms
section ReindexedArrowSequenceMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReInArSeMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  m : ℕ
  F : ComposableArrows C m
  G : ComposableArrows C m
  p : Fin (n+1) ⥤ Fin (m+1)
  a : F ⟶ G
  i : Fin (n+1)
abbrev JFReInArSeMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReInArSeMaQData C
open Classical in
noncomputable abbrev JFReInArSeMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReInArSeMaQInputOf C) : (ComposableArrows.whiskerLeft S.F S.p).obj S.i ⟶ (ComposableArrows.whiskerLeft S.G S.p).obj S.i := ((ComposableArrows.whiskerLeftFunctor S.p).map S.a).app S.i
open Classical in
noncomputable abbrev JFReInArSeMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReInArSeMaQInputOf C) : (ComposableArrows.whiskerLeft S.F S.p).obj S.i ⟶ (ComposableArrows.whiskerLeft S.G S.p).obj S.i := S.a.app (S.p.obj S.i)
end ReindexedArrowSequenceMaps
section TruncatedArrowSequenceMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrArSeMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : ComposableArrows C (n+1)
  G : ComposableArrows C (n+1)
  a : F ⟶ G
  i : Fin (n+1)
abbrev JFTrArSeMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrArSeMaQData C
open Classical in
noncomputable abbrev JFTrArSeMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrArSeMaQInputOf C) : S.F.obj S.i.castSucc ⟶ S.G.obj S.i.castSucc := (ComposableArrows.δlastFunctor.map S.a).app S.i
open Classical in
noncomputable abbrev JFTrArSeMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrArSeMaQInputOf C) : S.F.obj S.i.castSucc ⟶ S.G.obj S.i.castSucc := S.a.app S.i.castSucc
end TruncatedArrowSequenceMaps
section InitialAlgebraStructureComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInAlStQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  A : Endofunctor.Algebra F
  h : IsInitial A
abbrev JFInAlStQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInAlStQData C
open Classical in
noncomputable abbrev JFInAlStQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInAlStQInputOf C) : S.A.1 ⟶ S.A.1 := Endofunctor.Algebra.Initial.strInv S.h ≫ S.A.str
open Classical in
noncomputable abbrev JFInAlStQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInAlStQInputOf C) : S.A.1 ⟶ S.A.1 := 𝟙 S.A.1
end InitialAlgebraStructureComposites
section EndofunctorAlgebraCarrierIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlIsCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  A : Endofunctor.Algebra F
  B : Endofunctor.Algebra F
  i : A.1 ≅ B.1
  h : F.map i.hom ≫ B.str = A.str ≫ i.hom
abbrev JFAlIsCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlIsCaQData C
open Classical in
noncomputable abbrev JFAlIsCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlIsCaQInputOf C) : S.A.1 ⟶ S.B.1 := (Endofunctor.Algebra.isoMk (A₀ := S.A) (A₁ := S.B) S.i S.h).hom.f
open Classical in
noncomputable abbrev JFAlIsCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlIsCaQInputOf C) : S.A.1 ⟶ S.B.1 := S.i.hom
end EndofunctorAlgebraCarrierIsomorphisms
section TerminalCoalgebraStructureComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeCoStQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  A : Endofunctor.Coalgebra F
  h : IsTerminal A
abbrev JFTeCoStQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeCoStQData C
open Classical in
noncomputable abbrev JFTeCoStQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeCoStQInputOf C) : S.A.1 ⟶ S.A.1 := S.A.str ≫ Endofunctor.Coalgebra.Terminal.strInv S.h
open Classical in
noncomputable abbrev JFTeCoStQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeCoStQInputOf C) : S.A.1 ⟶ S.A.1 := 𝟙 S.A.1
end TerminalCoalgebraStructureComposites
section EndofunctorCoalgebraCarrierIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoIsCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  A : Endofunctor.Coalgebra F
  B : Endofunctor.Coalgebra F
  i : A.1 ≅ B.1
  h : A.str ≫ F.map i.hom = i.hom ≫ B.str
abbrev JFCoIsCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoIsCaQData C
open Classical in
noncomputable abbrev JFCoIsCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoIsCaQInputOf C) : S.A.1 ⟶ S.B.1 := (Endofunctor.Coalgebra.isoMk (V₀ := S.A) (V₁ := S.B) S.i S.h).hom.f
open Classical in
noncomputable abbrev JFCoIsCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoIsCaQInputOf C) : S.A.1 ⟶ S.B.1 := S.i.hom
end EndofunctorCoalgebraCarrierIsomorphisms
section OppositeSquareLiftRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpSqLiRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  X : C
  Y : C
  f : A ⟶ X
  i : A ⟶ B
  p : X ⟶ Y
  g : B ⟶ Y
  s : CommSq f i p g
  l : s.LiftStruct
abbrev JFOpSqLiRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSqLiRcQData C
open Classical in
noncomputable abbrev JFOpSqLiRcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqLiRcQInputOf C) : S.B ⟶ S.X := (CommSq.LiftStruct.unop (CommSq.LiftStruct.op S.l)).l
open Classical in
noncomputable abbrev JFOpSqLiRcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqLiRcQInputOf C) : S.B ⟶ S.X := S.l.l
end OppositeSquareLiftRecovery
section DifferentialObjectCarrierIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiObCaIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Type
  [a : AddMonoidWithOne T]
  [z : HasZeroMorphisms C]
  [t : HasShift C T]
  X : DifferentialObject T C
  Y : DifferentialObject T C
  i : X.obj ≅ Y.obj
  h : X.d ≫ (shiftFunctor C (1 : T)).map i.hom = i.hom ≫ Y.d
abbrev JFDiObCaIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiObCaIsQData C
open Classical in
noncomputable abbrev JFDiObCaIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiObCaIsQInputOf C) : (letI := S.a; letI := S.z; letI := S.t; S.X.obj) ⟶ (letI := S.a; letI := S.z; letI := S.t; S.Y.obj) := letI := S.a; letI := S.z; letI := S.t; (DifferentialObject.mkIso (X := S.X) (Y := S.Y) S.i S.h).hom.f
open Classical in
noncomputable abbrev JFDiObCaIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiObCaIsQInputOf C) : (letI := S.a; letI := S.z; letI := S.t; S.X.obj) ⟶ (letI := S.a; letI := S.z; letI := S.t; S.Y.obj) := letI := S.a; letI := S.z; letI := S.t; S.i.hom
end DifferentialObjectCarrierIsomorphisms
section CoreInclusionArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoInArRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Groupoid.{0} G]
  F : G ⥤ C
  X : G
  Y : G
  f : X ⟶ Y
abbrev JFCoInArRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoInArRcQData C
open Classical in
noncomputable abbrev JFCoInArRcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoInArRcQInputOf C) : (letI := S.g; S.F.obj S.X) ⟶ (letI := S.g; S.F.obj S.Y) := letI := S.g; (Core.forgetFunctorToCore.obj (Core.functorToCore S.F)).map S.f
open Classical in
noncomputable abbrev JFCoInArRcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoInArRcQInputOf C) : (letI := S.g; S.F.obj S.X) ⟶ (letI := S.g; S.F.obj S.Y) := letI := S.g; S.F.map S.f
end CoreInclusionArrowRecovery
section UniversalCostructuredArrowLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnCoArLiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : C
  f : CostructuredArrow F X
  g : CostructuredArrow F X
  h : f.IsUniversal
abbrev JFUnCoArLiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnCoArLiQData C
open Classical in
noncomputable abbrev JFUnCoArLiQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnCoArLiQInputOf C) : (letI := S.d; S.F.obj S.g.left) ⟶ S.X := letI := S.d; S.F.map (CostructuredArrow.IsUniversal.lift S.h S.g) ≫ S.f.hom
open Classical in
noncomputable abbrev JFUnCoArLiQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnCoArLiQInputOf C) : (letI := S.d; S.F.obj S.g.left) ⟶ S.X := letI := S.d; S.g.hom
end UniversalCostructuredArrowLifts
section CostructuredArrowReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArReCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  f : CostructuredArrow F X
abbrev JFCoArReCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArReCoQData C
open Classical in
noncomputable abbrev JFCoArReCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArReCoQInputOf C) : (letI := S.d; S.f.left) ⟶ (letI := S.d; S.f.left) := letI := S.d; (CostructuredArrow.eta S.f).hom.left
open Classical in
noncomputable abbrev JFCoArReCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArReCoQInputOf C) : (letI := S.d; S.f.left) ⟶ (letI := S.d; S.f.left) := letI := S.d; 𝟙 S.f.left
end CostructuredArrowReconstruction
section BeckCoalgebraForkArrows
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFBeCoFoArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeFoSmQInputOf C) : S.X.A ⟶ S.T.obj S.X.A := (Comonad.beckCoalgebraFork S.X).ι.f
open Classical in
noncomputable abbrev JFBeCoFoArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeFoSmQInputOf C) : S.X.A ⟶ S.T.obj S.X.A := (Comonad.CofreeEqualizer.ι S.X).f
end BeckCoalgebraForkArrows
section ComonadIsomorphismComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmIsCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Comonad C
  N : Comonad C
  i : (M : C ⥤ C) ≅ N
  e : ∀ X, i.hom.app X ≫ N.ε.app X = M.ε.app X
  d : ∀ X, i.hom.app X ≫ N.δ.app X = M.δ.app X ≫ i.hom.app (M.obj X) ≫ N.map (i.hom.app X)
  X : C
abbrev JFCmIsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmIsCpQData C
open Classical in
noncomputable abbrev JFCmIsCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmIsCpQInputOf C) : S.M.obj S.X ⟶ S.N.obj S.X := (ComonadIso.mk (M := S.M) (N := S.N) S.i S.e S.d).hom.toNatTrans.app S.X
open Classical in
noncomputable abbrev JFCmIsCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmIsCpQInputOf C) : S.M.obj S.X ⟶ S.N.obj S.X := S.i.hom.app S.X
end ComonadIsomorphismComponents
section OrthogonalMatrixSums
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrMaSuQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [h : HasFiniteBiproducts C]
  I : Type
  X : I → C
  o : HomOrthogonal X
  A : Type
  B : Type
  [a : Finite A]
  [b : Finite B]
  f : A → I
  g : B → I
  u : (⨁ fun x ↦ X (f x)) ⟶ ⨁ fun y ↦ X (g y)
  v : (⨁ fun x ↦ X (f x)) ⟶ ⨁ fun y ↦ X (g y)
abbrev JFOrMaSuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrMaSuQData C
open Classical in
noncomputable abbrev JFOrMaSuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrMaSuQInputOf C) : Prop := letI := S.p; letI := S.h; letI := S.a; letI := S.b; let e := HomOrthogonal.matrixDecompositionAddEquiv (f := S.f) (g := S.g) S.o; e (S.u + S.v) = e S.u + e S.v
end OrthogonalMatrixSums
section NestedColimitPresentationLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNeClPrLeQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : CategoryTheory.SmallCategory J]
  I : J → Type
  [k : ∀ j, CategoryTheory.SmallCategory (I j)]
  X : C
  P : ColimitPresentation J X
  Q : ∀ j, ColimitPresentation (I j) (P.diag.obj j)
  [f : ∀ j, IsFiltered (I j)]
  [p : ∀ j i, IsFinitelyPresentable.{0} ((Q j).diag.obj i)]
  j : J
  i : I j
abbrev JFNeClPrLeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNeClPrLeQData C
open Classical in
noncomputable abbrev JFNeClPrLeQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNeClPrLeQInputOf C) : (letI := S.h; letI := S.k; letI := S.f; letI := S.p; (S.Q S.j).diag.obj S.i) ⟶ S.X := letI := S.h; letI := S.k; letI := S.f; letI := S.p; (ColimitPresentation.bind S.P S.Q).ι.app ⟨S.j, S.i⟩
open Classical in
noncomputable abbrev JFNeClPrLeQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNeClPrLeQInputOf C) : (letI := S.h; letI := S.k; letI := S.f; letI := S.p; (S.Q S.j).diag.obj S.i) ⟶ S.X := letI := S.h; letI := S.k; letI := S.f; letI := S.p; (S.Q S.j).ι.app S.i ≫ S.P.ι.app S.j
end NestedColimitPresentationLegs
section FormalCoproductCechProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFmCoCePrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasFiniteProducts C]
  U : FormalCoproduct.{0} C
  T : C
  t : IsTerminal T
  n : SimplexCategoryᵒᵖ
  i : ToType n.unop
abbrev JFFmCoCePrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFmCoCePrQData C
open Classical in
noncomputable abbrev JFFmCoCePrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFmCoCePrQInputOf C) : Prop := letI := S.p; (FormalCoproduct.cechIsoCechNerve S.U S.t).hom.app S.n ≫ WidePullback.π (fun _ ↦ (FormalCoproduct.isTerminalIncl S.T S.t).from S.U) S.i = S.U.powerπ S.i
end FormalCoproductCechProjections
section GabrielPopescuCoproductMaps
open CategoryTheory CategoryTheory.Limits Opposite
open Abelian
structure JFGaPoCoMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [g : IsGrothendieckAbelian.{0} C]
  X : C
  Y : C
  M : ModuleCat (End X)ᵐᵒᵖ
  f : M ⟶ ModuleCat.of (End X)ᵐᵒᵖ (X ⟶ Y)
  x : M
abbrev JFGaPoCoMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaPoCoMaQData C
open Classical in
noncomputable abbrev JFGaPoCoMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaPoCoMaQInputOf C) : S.X ⟶ S.Y := letI := S.a; letI := S.g; Sigma.ι (fun (_ : S.M) ↦ S.X) S.x ≫ IsGrothendieckAbelian.GabrielPopescuAux.d S.f
open Classical in
noncomputable abbrev JFGaPoCoMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaPoCoMaQInputOf C) : S.X ⟶ S.Y := letI := S.a; letI := S.g; S.f.hom S.x
end GabrielPopescuCoproductMaps
section LiftedAdjointCoequalizerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiAdCoMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  [h : HasReflexiveCoequalizers C]
  F : D ⥤ B
  U : B ⥤ D
  R : C ⥤ B
  L : D ⥤ C
  u : F ⊣ U
  v : L ⊣ R ⋙ U
  Y : B
abbrev JFLiAdCoMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiAdCoMaQData C
open Classical in
noncomputable abbrev JFLiAdCoMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiAdCoMaQInputOf C) : (letI := S.b; letI := S.d; letI := S.h; S.L.obj (S.U.obj (S.F.obj (S.U.obj S.Y)))) ⟶ (letI := S.b; letI := S.d; letI := S.h; LiftLeftAdjoint.constructLeftAdjointObj S.R S.L S.u S.v S.Y) := letI := S.b; letI := S.d; letI := S.h; S.L.map (S.U.map (S.u.counit.app S.Y)) ≫ coequalizer.π (S.L.map (S.U.map (S.u.counit.app S.Y))) (LiftLeftAdjoint.otherMap S.R S.L S.u S.v S.Y)
open Classical in
noncomputable abbrev JFLiAdCoMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiAdCoMaQInputOf C) : (letI := S.b; letI := S.d; letI := S.h; S.L.obj (S.U.obj (S.F.obj (S.U.obj S.Y)))) ⟶ (letI := S.b; letI := S.d; letI := S.h; LiftLeftAdjoint.constructLeftAdjointObj S.R S.L S.u S.v S.Y) := letI := S.b; letI := S.d; letI := S.h; LiftLeftAdjoint.otherMap S.R S.L S.u S.v S.Y ≫ coequalizer.π (S.L.map (S.U.map (S.u.counit.app S.Y))) (LiftLeftAdjoint.otherMap S.R S.L S.u S.v S.Y)
end LiftedAdjointCoequalizerMaps
section TruncationSpectralObjectBoundaries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrSpObBoQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [z : HasZeroObject C]
  [h : HasShift C ℤ]
  [a : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [t : Pretriangulated C]
  [g : IsTriangulated C]
  u : Triangulated.TStructure C
  X : C
  i : EInt
  j : EInt
  k : EInt
  f : i ⟶ j
  g' : j ⟶ k
abbrev JFTrSpObBoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrSpObBoQData C
open Classical in
noncomputable abbrev JFTrSpObBoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrSpObBoQInputOf C) : Prop := letI := S.p; letI := S.z; letI := S.h; letI := S.a; letI := S.t; letI := S.g; (Triangulated.TStructure.spectralObject S.u S.X).δ S.f S.g' = (S.u.ω₁δ S.i S.j S.k (leOfHom S.f) (leOfHom S.g')).app S.X
end TruncationSpectralObjectBoundaries
section AdmissibleSubcategoryKernels
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdSuKeQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [z : HasZeroObject C]
  [h : HasShift C ℤ]
  [a : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [t : Pretriangulated C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [q : Preadditive D]
  F : D ⥤ C
  [u : F.Full]
  [v : F.Faithful]
  w : ∀ ⦃X Y : D⦄ ⦃n : ℤ⦄ (f : F.obj X ⟶ (shiftFunctor C n).obj (F.obj Y)), n < 0 → f = 0
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFAdSuKeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdSuKeQData C
open Classical in
noncomputable abbrev JFAdSuKeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdSuKeQInputOf C) : Prop := letI := S.p; letI := S.z; letI := S.h; letI := S.a; letI := S.t; letI := S.d; letI := S.q; Triangulated.AbelianSubcategory.admissibleMorphism S.F S.f → HasKernel S.f
end AdmissibleSubcategoryKernels
section CommutativeGroupYonedaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmGrYoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  G : CommGrp C
  H : Grp C
  K : Grp C
  f : H ⟶ K
  g : K ⟶ G.toGrp
abbrev JFCmGrYoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmGrYoVaQData C
open Classical in
noncomputable abbrev JFCmGrYoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmGrYoVaQInputOf C) : Prop := letI := S.c; letI := S.b; (yonedaCommGrpGrpObj S.G).map S.f.op S.g = S.f ≫ S.g
end CommutativeGroupYonedaValues
section InternalCommutativeGroupIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
open scoped MonObj
structure JFInCmGrIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  G : CommGrp C
  H : CommGrp C
  e : G.X ≅ H.X
  u : η[G.X] ≫ e.hom = η[H.X]
  m : μ[G.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[H.X]
abbrev JFInCmGrIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCmGrIsQData C
open Classical in
noncomputable abbrev JFInCmGrIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCmGrIsQInputOf C) : (letI := S.c; letI := S.b; S.G.X) ⟶ (letI := S.c; letI := S.b; S.H.X) := letI := S.c; letI := S.b; (CommGrp.mkIso (G := S.G) (H := S.H) S.e S.u S.m).hom.hom.hom.hom
open Classical in
noncomputable abbrev JFInCmGrIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCmGrIsQInputOf C) : (letI := S.c; letI := S.b; S.G.X) ⟶ (letI := S.c; letI := S.b; S.H.X) := letI := S.c; letI := S.b; S.e.hom
end InternalCommutativeGroupIsomorphisms
section InternalGroupMultiplicationValues
open CategoryTheory CategoryTheory.Limits Opposite
open MonObj ConcreteCategory
structure JFInGrMuVlQData (C : Type) where
  [g : CommGroup C]
  x : C
  y : C
abbrev JFInGrMuVlQInputOf (C : Type) := JFInGrMuVlQData C
open Classical in
noncomputable abbrev JFInGrMuVlQLawOf {C : Type} (S : JFInGrMuVlQInputOf C) : Prop := letI := S.g; μ[(CommGrpTypeEquivalenceCommGrp.inverse.obj (CommGrpCat.of C)).X] (S.x, S.y) = S.x * S.y
end InternalGroupMultiplicationValues
section CodiscreteFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCdFnVaQData (C : Type) where
  B : Type
  f : C → B
  x : C
abbrev JFCdFnVaQInputOf (C : Type) := JFCdFnVaQData C
open Classical in
noncomputable abbrev JFCdFnVaQLawOf {C : Type} (S : JFCdFnVaQInputOf C) : Prop := ((Codiscrete.functorToCat.map (TypeCat.ofHom S.f)).toFunctor.obj (Codiscrete.mk S.x)).as = S.f S.x
end CodiscreteFunctorValues
section BraidedFunctorUnitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmMoBrUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : LaxBraidedFunctor (Discrete PUnit.{1}) C
  Y : LaxBraidedFunctor (Discrete PUnit.{1}) C
  f : X ⟶ Y
abbrev JFCmMoBrUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmMoBrUnQData C
open Classical in
noncomputable abbrev JFCmMoBrUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmMoBrUnQInputOf C) : Prop := letI := S.m; letI := S.b; let i := CommMon.EquivLaxBraidedFunctorPUnit.unitIso.{0,0,0} C; S.f ≫ i.hom.app S.Y = i.hom.app S.X ≫ (CommMon.EquivLaxBraidedFunctorPUnit.laxBraidedToCommMon C ⋙ CommMon.EquivLaxBraidedFunctorPUnit.commMonToLaxBraided C).map S.f
end BraidedFunctorUnitNaturality
section BraidedFunctorCounitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmMoBrCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : CommMon C
  Y : CommMon C
  f : X ⟶ Y
abbrev JFCmMoBrCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmMoBrCoQData C
open Classical in
noncomputable abbrev JFCmMoBrCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmMoBrCoQInputOf C) : Prop := letI := S.m; letI := S.b; let i := CommMon.EquivLaxBraidedFunctorPUnit.counitIso.{0,0,0} C; (CommMon.EquivLaxBraidedFunctorPUnit.commMonToLaxBraided C ⋙ CommMon.EquivLaxBraidedFunctorPUnit.laxBraidedToCommMon C).map S.f ≫ i.hom.app S.Y = i.hom.app S.X ≫ S.f
end BraidedFunctorCounitNaturality

section
structure JBStoneProbeOf (X : Type) [TopologicalSpace X] where
  Y : Type
  [hY : TopologicalSpace Y]
  [hc : CompactSpace Y]
  [hs : T2Space Y]
  f : ContinuousMap X Y
  w : Y → ℝ
  x : X
  s : Set X
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBStoneProbeValueOf (z : JBStoneProbeOf X) : ℝ :=
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  z.w (stoneCechExtend z.f.continuous (stoneCechUnit z.x))
noncomputable abbrev JBStoneProbeBaseOf (z : JBStoneProbeOf X) : ℝ :=
  let _ := z.hY
  z.w (z.f z.x)
noncomputable abbrev JBStoneProbePreOf (z : JBStoneProbeOf X) : Prop :=
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  preStoneCechExtend z.f.continuous (preStoneCechUnit z.x) = z.f z.x
noncomputable abbrev JBStoneProbeBasisOf (z : JBStoneProbeOf X) : Prop :=
  {F : Ultrafilter X | z.s ∈ F} ∈ ultrafilterBasis X
noncomputable abbrev JBStoneProbePrecontOf (z : JBStoneProbeOf X) : Prop :=
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  Continuous (preStoneCechExtend z.f.continuous)
noncomputable abbrev JBStoneProbeContOf (z : JBStoneProbeOf X) : Prop :=
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  Continuous (stoneCechExtend z.f.continuous)
noncomputable abbrev JBStoneProbeExtendOf (z : JBStoneProbeOf X) : Prop :=
  let _ := z.hY
  let _ := z.hc
  let _ := z.hs
  stoneCechExtend z.f.continuous ∘ stoneCechUnit = z.f

end
section
structure JBAlexandrovChartOf (X : Type) [TopologicalSpace X] where
  discrete : AlexandrovDiscrete X
  f : ContinuousMap X X
  g : ContinuousMap X X
  x : X
  y : X
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBAlexandrovChartValueOf (z : JBAlexandrovChartOf X) : X :=
  Specialization.ofEquiv (Specialization.map z.f (Specialization.toEquiv z.x))
noncomputable abbrev JBAlexandrovChartBaseOf (z : JBAlexandrovChartOf X) : X :=
  z.f z.x
noncomputable abbrev JBAlexandrovChartCompositeOf (z : JBAlexandrovChartOf X) : Prop :=
  Specialization.map (z.g.comp z.f) = (Specialization.map z.g).comp (Specialization.map z.f)
noncomputable abbrev JBAlexandrovChartRecOf (z : JBAlexandrovChartOf X) : Prop :=
  Specialization.rec (β := fun _ : Specialization X ↦ X) z.f (Specialization.toEquiv z.x) = z.f z.x
noncomputable abbrev JBAlexandrovChartHomeoOf (z : JBAlexandrovChartOf X) : Prop :=
  let _ := z.discrete
  (homeoWithUpperSetTopologyorderIso X).symm (homeoWithUpperSetTopologyorderIso X z.x) = z.x
noncomputable abbrev JBAlexandrovChartOrderOf (z : JBAlexandrovChartOf X) : Prop :=
  let e := orderIsoSpecializationWithUpperSetTopology (Specialization X)
  e (Specialization.toEquiv z.x) ≤ e (Specialization.toEquiv z.y) ↔ Specialization.toEquiv z.x ≤ Specialization.toEquiv z.y

end
section
structure JBSubpathSeriesOf (X : Type) [TopologicalSpace X] where
  a : X
  b : X
  f : Path a b
  r : unitInterval
  s : unitInterval
  t : unitInterval
  u : unitInterval
  n : ℕ
  p : Fin (n+1) → unitInterval
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBSubpathSeriesValueOf (z : JBSubpathSeriesOf X) : X :=
  (Path.Homotopy.subpathTransSubpath z.f z.r z.s z.t) (1,z.u)
noncomputable abbrev JBSubpathSeriesBaseOf (z : JBSubpathSeriesOf X) : X :=
  z.f.subpath z.r z.t z.u
noncomputable abbrev JBSubpathSeriesInitialOf (z : JBSubpathSeriesOf X) : Prop :=
  (Path.Homotopy.subpathTransSubpath z.f z.r z.s z.t) (0,z.u) = (z.f.subpath z.r z.s).trans (z.f.subpath z.s z.t) z.u
noncomputable abbrev JBSubpathSeriesPauseOf (z : JBSubpathSeriesOf X) : Prop :=
  (Path.Homotopy.subpathTransSubpathRefl z.f z.r z.s z.t) (1,z.u) = (z.f.subpath z.r z.t).trans (Path.refl _) z.u
noncomputable abbrev JBSubpathSeriesStartOf (z : JBSubpathSeriesOf X) : Prop :=
  (Path.Homotopy.concatSubpath z.f z.p) (0,z.u) = (Path.concat (z.f ∘ z.p) (fun k : Fin z.n ↦ z.f.subpath (z.p k.castSucc) (z.p k.succ))) z.u
noncomputable abbrev JBSubpathSeriesEndOf (z : JBSubpathSeriesOf X) : Prop :=
  (Path.Homotopy.concatSubpath z.f z.p) (1,z.u) = z.f.subpath (z.p 0) (z.p (Fin.last z.n)) z.u
noncomputable abbrev JBSubpathSeriesConcatOf (z : JBSubpathSeriesOf X) : Prop :=
  (Path.Homotopy.concat (z.f ∘ z.p) (fun k : Fin z.n ↦ z.f.subpath (z.p k.castSucc) (z.p k.succ)) (fun k : Fin z.n ↦ z.f.subpath (z.p k.castSucc) (z.p k.succ)) (fun k ↦ Path.Homotopy.refl (z.f.subpath (z.p k.castSucc) (z.p k.succ)))) (1,z.u) = (Path.concat (z.f ∘ z.p) (fun k : Fin z.n ↦ z.f.subpath (z.p k.castSucc) (z.p k.succ))) z.u

end
section
structure JBOpenCompactImageOf (X : Type) [TopologicalSpace X] [T2Space X] where
  U : TopologicalSpace.CompactOpens X
  f : ContinuousMap X X
  op : IsOpenMap f
variable {X : Type} [TopologicalSpace X] [T2Space X]
noncomputable abbrev JBOpenCompactImageValueOf (z : JBOpenCompactImageOf X) : Set X :=
  TopologicalSpace.CompactOpens.Simps.coe (z.U.map z.f z.f.continuous z.op)
noncomputable abbrev JBOpenCompactImageBaseOf (z : JBOpenCompactImageOf X) : Set X :=
  z.f '' (z.U : Set X)
noncomputable abbrev JBOpenCompactImageOpenOf (z : JBOpenCompactImageOf X) : Prop :=
  ((z.U.map z.f z.f.continuous z.op).toOpens : Set X) = z.f '' (z.U : Set X)
noncomputable abbrev JBOpenCompactImageClopenOf (z : JBOpenCompactImageOf X) : Prop :=
  ((z.U.map z.f z.f.continuous z.op).toClopens : Set X) = z.f '' (z.U : Set X)
noncomputable abbrev JBOpenCompactImageCompactOf (z : JBOpenCompactImageOf X) : Prop :=
  IsCompact (z.f '' (z.U : Set X))
noncomputable abbrev JBOpenCompactImageClosedOf (z : JBOpenCompactImageOf X) : Prop :=
  IsClosed (z.f '' (z.U : Set X))
noncomputable abbrev JBOpenCompactImageSourceOf (z : JBOpenCompactImageOf X) : Prop :=
  (z.U.toOpens : Set X) = (z.U.toClopens : Set X)

end
section
structure JBUltraRadiusOf (E : Type) [NormedAddGroup E] where
  h : IsUltrametricDist E
  r : ℝ
  pos : 0 < r
variable {E : Type} [NormedAddGroup E]
noncomputable abbrev JBUltraRadiusValueOf (z : JBUltraRadiusOf E) : Set E :=
  let _ := z.h
  (IsUltrametricDist.ball_openAddSubgroup E z.pos : Set E)
noncomputable abbrev JBUltraRadiusBaseOf (z : JBUltraRadiusOf E) : Set E :=
  Metric.ball (0 : E) z.r
noncomputable abbrev JBUltraRadiusClosedOf (z : JBUltraRadiusOf E) : Prop :=
  let _ := z.h
  (IsUltrametricDist.closedBall_openAddSubgroup E z.pos : Set E) = Metric.closedBall (0 : E) z.r
noncomputable abbrev JBUltraRadiusOpenOf (z : JBUltraRadiusOf E) : Prop :=
  IsOpen (Metric.closedBall (0 : E) z.r)
noncomputable abbrev JBUltraRadiusUnitOf (z : JBUltraRadiusOf E) : Prop :=
  let _ : IsUltrametricDist (Multiplicative E) := z.h
  (IsUltrametricDist.ball_openSubgroup (Multiplicative E) z.pos : Set (Multiplicative E)) = Metric.ball (1 : Multiplicative E) z.r
noncomputable abbrev JBUltraRadiusUnitClosedOf (z : JBUltraRadiusOf E) : Prop :=
  let _ : IsUltrametricDist (Multiplicative E) := z.h
  (IsUltrametricDist.closedBall_openSubgroup (Multiplicative E) z.pos : Set (Multiplicative E)) = Metric.closedBall (1 : Multiplicative E) z.r
noncomputable abbrev JBUltraRadiusOrderOf (z : JBUltraRadiusOf E) : Prop :=
  let _ : IsUltrametricDist (Multiplicative E) := z.h
  IsUltrametricDist.ball_openSubgroup (Multiplicative E) z.pos ≤ IsUltrametricDist.closedBall_openSubgroup (Multiplicative E) z.pos

end
section
structure JBPointwiseControlOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  f : E →Lₚₜ[ℝ] E
  A : (E →L[ℝ] E) →ₗ[ℝ] (E →L[ℝ] E)
  bound : ∀ (y : E), ∃ (s : Finset E) (C : NNReal), ∀ (B : E →L[ℝ] E), ∃ (g : E) (_hb : g ∈ s), ‖(A B) y‖ ≤ C • ‖B g‖
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPointwiseControlValueOf (z : JBPointwiseControlOf E) : ℝ :=
  PointwiseConvergenceCLM.seminorm z.x z.f
noncomputable abbrev JBPointwiseControlBaseOf (z : JBPointwiseControlOf E) : ℝ :=
  ‖z.f z.x‖
noncomputable abbrev JBPointwiseControlFamilyOf (z : JBPointwiseControlOf E) : Prop :=
  PointwiseConvergenceCLM.seminormFamily (RingHom.id ℝ) E E z.x z.f = ‖z.f z.x‖
noncomputable abbrev JBPointwiseControlEvalOf (z : JBPointwiseControlOf E) : Prop :=
  PointwiseConvergenceCLM.inducingFn (RingHom.id ℝ) E E z.f z.x = z.f z.x
noncomputable abbrev JBPointwiseControlControlledOf (z : JBPointwiseControlOf E) : Prop :=
  PointwiseConvergenceCLM.mkCLM E E z.A z.bound z.f z.x = z.A z.f z.x
noncomputable abbrev JBPointwiseControlContinuousOf (z : JBPointwiseControlOf E) : Prop :=
  Continuous (PointwiseConvergenceCLM.mkCLM E E z.A z.bound)
noncomputable abbrev JBPointwiseControlSumOf (z : JBPointwiseControlOf E) : Prop :=
  PointwiseConvergenceCLM.mkCLM E E z.A z.bound (z.f + z.f) = PointwiseConvergenceCLM.mkCLM E E z.A z.bound z.f + PointwiseConvergenceCLM.mkCLM E E z.A z.bound z.f

end
section
structure JBScaleQuotientOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : {x : E // x ≠ 0}
  f : {x : E // x ≠ 0} → ℝ
  inv : ∀ (a b : {x : E // x ≠ 0}) (t : ℝ), (a : E) = t • (b : E) → f a = f b
  L : Submodule ℝ E
  dim : Module.finrank ℝ L = 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBScaleQuotientValueOf (z : JBScaleQuotientOf E) : ℝ :=
  Projectivization.lift z.f z.inv (Projectivization.mk' ℝ z.x)
noncomputable abbrev JBScaleQuotientBaseOf (z : JBScaleQuotientOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBScaleQuotientSpanOf (z : JBScaleQuotientOf E) : Prop :=
  (Projectivization.mk' ℝ z.x).submodule = Submodule.span ℝ {(z.x : E)}
noncomputable abbrev JBScaleQuotientDimensionOf (z : JBScaleQuotientOf E) : Prop :=
  Module.finrank ℝ (Projectivization.mk' ℝ z.x).submodule = 1
noncomputable abbrev JBScaleQuotientLineOf (z : JBScaleQuotientOf E) : Prop :=
  (Projectivization.mk'' z.L z.dim).submodule = z.L
noncomputable abbrev JBScaleQuotientBackOf (z : JBScaleQuotientOf E) : Prop :=
  Projectivization.mk'' (Projectivization.mk' ℝ z.x).submodule (Projectivization.mk' ℝ z.x).finrank_submodule = (Projectivization.mk' ℝ z.x)
noncomputable abbrev JBScaleQuotientEquivOf (z : JBScaleQuotientOf E) : Prop :=
  (Projectivization.equivSubmodule ℝ E).symm (Projectivization.equivSubmodule ℝ E (Projectivization.mk' ℝ z.x)) = (Projectivization.mk' ℝ z.x)

end
section
structure JBAffineFrameOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  [hI : Fintype I]
  b : AffineBasis I ℝ E
  i : I
  j : {j : I // j ≠ i}
  e : I ≃ I
  w : I → ℝ
  v : I →₀ ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineFrameValueOf (z : JBAffineFrameOf E) : E :=
  z.b.basisOf z.i z.j
noncomputable abbrev JBAffineFrameBaseOf (z : JBAffineFrameOf E) : E :=
  z.b z.j - z.b z.i
noncomputable abbrev JBAffineFrameReindexOf (z : JBAffineFrameOf E) : Prop :=
  z.b.reindex z.e z.i = z.b (z.e.symm z.i)
noncomputable abbrev JBAffineFrameIdOf (z : JBAffineFrameOf E) : Prop :=
  z.b.reindex (Equiv.refl _) = z.b
noncomputable abbrev JBAffineFrameWeightsOf (z : JBAffineFrameOf E) : Prop :=
  let _ := z.hI
  z.w ∈ fintypeAffineCoords z.I ℝ ↔ ∑ i, z.w i = 1
noncomputable abbrev JBAffineFrameSparseOf (z : JBAffineFrameOf E) : Prop :=
  z.v ∈ finsuppAffineCoords z.I ℝ ↔ Finsupp.linearCombination ℝ (1 : z.I → ℝ) z.v = 1

end
section
structure JBCylinderPointOf (X : Type) [TopologicalSpace X] where
  x : X
  f : ContinuousMap X X
  t : TopCat.I.{0}
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBCylinderPointValueOf (z : JBCylinderPointOf X) : X :=
  (TopCat.ι₀ (X := TopCat.of X) z.x).1
noncomputable abbrev JBCylinderPointBaseOf (z : JBCylinderPointOf X) : X :=
  (TopCat.ι₁ (X := TopCat.of X) z.x).1
noncomputable abbrev JBCylinderPointInitialOf (z : JBCylinderPointOf X) : Prop :=
  TopCat.I.homeomorph (TopCat.ι₀ (X := TopCat.of X) z.x).2 = 0
noncomputable abbrev JBCylinderPointFinalOf (z : JBCylinderPointOf X) : Prop :=
  TopCat.I.homeomorph (TopCat.ι₁ (X := TopCat.of X) z.x).2 = 1
noncomputable abbrev JBCylinderPointReverseOf (z : JBCylinderPointOf X) : Prop :=
  TopCat.I.homeomorph (TopCat.I.symm z.t) = unitInterval.symm (TopCat.I.homeomorph z.t)
noncomputable abbrev JBCylinderPointEndpointOf (z : JBCylinderPointOf X) : Prop :=
  TopCat.I.symm (TopCat.ι₁ (X := TopCat.of X) z.x).2 = (TopCat.ι₀ (X := TopCat.of X) z.x).2
noncomputable abbrev JBCylinderPointStartOf (z : JBCylinderPointOf X) : Prop :=
  (TopCat.ι₀ (X := TopCat.of X) (z.f z.x)).1 = z.f (TopCat.ι₀ (X := TopCat.of X) z.x).1

end
section
open _root_.CategoryTheory _root_.CategoryTheory.Limits
structure JBTopFiberOf (X : Type) [TopologicalSpace X] where
  Y : TopCat.{0}
  Z : TopCat.{0}
  f : TopCat.of X ⟶ Z
  g : Y ⟶ Z
  x : { p : X × Y // f p.1 = g p.2 }
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBTopFiberValueOf (z : JBTopFiberOf X) : X :=
  (TopCat.pullbackCone z.f z.g).fst z.x
noncomputable abbrev JBTopFiberBaseOf (z : JBTopFiberOf X) : X :=
  z.x.val.1
noncomputable abbrev JBTopFiberSecondOf (z : JBTopFiberOf X) : Prop :=
  (TopCat.pullbackCone z.f z.g).snd z.x = z.x.val.2
noncomputable abbrev JBTopFiberConditionOf (z : JBTopFiberOf X) : Prop :=
  z.f (TopCat.pullbackFst z.f z.g z.x) = z.g (TopCat.pullbackSnd z.f z.g z.x)
noncomputable abbrev JBTopFiberFstOf (z : JBTopFiberOf X) : Prop :=
  pullback.fst z.f z.g ((TopCat.pullbackIsoProdSubtype z.f z.g).inv z.x) = TopCat.pullbackFst z.f z.g z.x
noncomputable abbrev JBTopFiberSndOf (z : JBTopFiberOf X) : Prop :=
  pullback.snd z.f z.g ((TopCat.pullbackIsoProdSubtype z.f z.g).inv z.x) = TopCat.pullbackSnd z.f z.g z.x
noncomputable abbrev JBTopFiberRoundOf (z : JBTopFiberOf X) : Prop :=
  (TopCat.pullbackIsoProdSubtype z.f z.g).hom ((TopCat.pullbackIsoProdSubtype z.f z.g).inv z.x) = z.x

end
section
open _root_.Topology
structure JBTestedProductOf (X : Type) [TopologicalSpace X] where
  I : Type
  Y : I → Type
  [hY : ∀ i, TopologicalSpace (Y i)]
  [localC : ∀ i, LocallyCompactSpace (Y i)]
  [prod : ∀ i j, IsGeneratedBy Y (Y i × Y j)]
  i : I
  y : Y i
  u : ContinuousMap (Y i) X
  f : ContinuousMapGeneratedBy Y X X
  g : ContinuousMapGeneratedBy Y (X × X) X
  x : X
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBTestedProductValueOf (z : JBTestedProductOf X) : X :=
  let _ := z.hY
  let _ := z.localC
  let _ := z.prod
  ContinuousMapGeneratedBy.curryEquiv z.g z.x (z.u z.y)
noncomputable abbrev JBTestedProductBaseOf (z : JBTestedProductOf X) : X :=
  let _ := z.hY
  z.g (z.u z.y,z.x)
noncomputable abbrev JBTestedProductInvOf (z : JBTestedProductOf X) : Prop :=
  let _ := z.hY
  let _ := z.localC
  let _ := z.prod
  ContinuousMapGeneratedBy.curryEquiv.symm (ContinuousMapGeneratedBy.curryEquiv z.g) = z.g
noncomputable abbrev JBTestedProductEvalOf (z : JBTestedProductOf X) : Prop :=
  let _ := z.hY
  let _ := z.localC
  let _ := z.prod
  ContinuousMapGeneratedBy.ev (z.x,z.f) = z.f z.x
noncomputable abbrev JBTestedProductPreOf (z : JBTestedProductOf X) : Prop :=
  let _ := z.hY
  ContinuousMapGeneratedBy.precomp z.u z.f z.y = z.f (z.u z.y)
noncomputable abbrev JBTestedProductPostOf (z : JBTestedProductOf X) : Prop :=
  let _ := z.hY
  let _ := z.localC
  let _ := z.prod
  z.f.postcomp z.f = z.f.comp z.f

end
section
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped Simplicial
structure JBComponentWeightOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : X ⟶ Y
  x : X _⦋0⦌
  y : X _⦋0⦌
  e : SSet.Edge x y
  w : SSet.π₀ Y → ℝ
noncomputable abbrev JBComponentWeightValueOf (z : JBComponentWeightOf) : ℝ :=
  z.w (SSet.π₀Functor.map z.f (SSet.toπ₀NatTrans.app z.X z.x))
noncomputable abbrev JBComponentWeightBaseOf (z : JBComponentWeightOf) : ℝ :=
  z.w (SSet.π₀.mk (z.f.app _ z.x))
noncomputable abbrev JBComponentWeightEdgeOf (z : JBComponentWeightOf) : Prop :=
  SSet.π₀.mk z.x = SSet.π₀.mk z.y
noncomputable abbrev JBComponentWeightCoforkOf (z : JBComponentWeightOf) : Prop :=
  SSet.coforkπ₀Functor.π.app z.X z.x = SSet.π₀.mk z.x
noncomputable abbrev JBComponentWeightPreOf (z : JBComponentWeightOf) : Prop :=
  z.Y.IsPreconnected ↔ Subsingleton (SSet.π₀Functor.obj z.Y)
noncomputable abbrev JBComponentWeightConnOf (z : JBComponentWeightOf) : Prop :=
  z.X.IsConnected ↔ z.X.IsPreconnected ∧ z.X.Nonempty

end
section
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped Simplicial
structure JBSubcomplexFactorOf where
  X : SSet.{0}
  Y : SSet.{0}
  f : X ⟶ Y
  A : Y.Subcomplex
  B : Y.Subcomplex
  h : SSet.Subcomplex.range f ≤ A
  e : A = B
  x : X _⦋0⦌
  w : Y _⦋0⦌ → ℝ
noncomputable abbrev JBSubcomplexFactorValueOf (z : JBSubcomplexFactorOf) : ℝ :=
  z.w (((SSet.Subcomplex.lift z.f z.h).app _ z.x).val)
noncomputable abbrev JBSubcomplexFactorBaseOf (z : JBSubcomplexFactorOf) : ℝ :=
  z.w (z.f.app _ z.x)
noncomputable abbrev JBSubcomplexFactorLiftOf (z : JBSubcomplexFactorOf) : Prop :=
  SSet.Subcomplex.lift z.f z.h ≫ z.A.ι = z.f
noncomputable abbrev JBSubcomplexFactorTransferOf (z : JBSubcomplexFactorOf) : Prop :=
  (SSet.Subcomplex.eqToIso z.e).hom ≫ z.B.ι = z.A.ι
noncomputable abbrev JBSubcomplexFactorTopOf (z : JBSubcomplexFactorOf) : Prop :=
  (SSet.Subcomplex.topIso z.X).hom = SSet.Subcomplex.ι (⊤ : z.X.Subcomplex)
noncomputable abbrev JBSubcomplexFactorEmptyOf (z : JBSubcomplexFactorOf) : Prop :=
  (SSet.Subcomplex.isInitialBot (X := z.Y)).to z.Y = SSet.Subcomplex.ι (⊥ : z.Y.Subcomplex)

end
section
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.HomotopicalAlgebra
structure JBCylinderAssemblyOf where
  C : Type
  [hC : SmallCategory C]
  V : ObjectProperty C
  X : V.FullSubcategory
  R : Precylinder X.obj
  S : Precylinder X.obj
  sub : V R.I
  [binary : HasBinaryCoproduct X.obj X.obj]
  [glue : HasPushout R.i₁ S.i₀]
  F : C ⥤ C
  w : C → ℝ
noncomputable abbrev JBCylinderAssemblyValueOf (z : JBCylinderAssemblyOf) : ℝ :=
  let _ := z.hC
  z.w (z.R.map z.F).I
noncomputable abbrev JBCylinderAssemblyBaseOf (z : JBCylinderAssemblyOf) : ℝ :=
  let _ := z.hC
  z.w (z.F.obj z.R.I)
noncomputable abbrev JBCylinderAssemblySubOf (z : JBCylinderAssemblyOf) : Prop :=
  let _ := z.hC
  (z.R.toFullSubcategory (X := z.X) z.sub).I.obj = z.R.I
noncomputable abbrev JBCylinderAssemblyMapOf (z : JBCylinderAssemblyOf) : Prop :=
  let _ := z.hC
  (z.R.map z.F).i₀ = z.F.map z.R.i₀
noncomputable abbrev JBCylinderAssemblyFirstOf (z : JBCylinderAssemblyOf) : Prop :=
  let _ := z.hC
  let _ := z.binary
  coprod.inl ≫ z.R.i = z.R.i₀
noncomputable abbrev JBCylinderAssemblyLastOf (z : JBCylinderAssemblyOf) : Prop :=
  let _ := z.hC
  let _ := z.binary
  coprod.inr ≫ z.R.i = z.R.i₁
noncomputable abbrev JBCylinderAssemblyGluedOf (z : JBCylinderAssemblyOf) : Prop :=
  let _ := z.hC
  let _ := z.glue
  (z.R.trans z.S).i₀ = z.R.i₀ ≫ pushout.inl z.R.i₁ z.S.i₀

end
section
open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.HomotopicalAlgebra
structure JBPathAssemblyOf where
  C : Type
  [hC : SmallCategory C]
  V : ObjectProperty C
  X : V.FullSubcategory
  R : PrepathObject X.obj
  S : PrepathObject X.obj
  sub : V R.P
  [binary : HasBinaryProduct X.obj X.obj]
  [glue : HasPullback R.p₁ S.p₀]
  F : C ⥤ C
  w : C → ℝ
noncomputable abbrev JBPathAssemblyValueOf (z : JBPathAssemblyOf) : ℝ :=
  let _ := z.hC
  z.w (z.R.map z.F).P
noncomputable abbrev JBPathAssemblyBaseOf (z : JBPathAssemblyOf) : ℝ :=
  let _ := z.hC
  z.w (z.F.obj z.R.P)
noncomputable abbrev JBPathAssemblySubOf (z : JBPathAssemblyOf) : Prop :=
  let _ := z.hC
  (z.R.toFullSubcategory (X := z.X) z.sub).P.obj = z.R.P
noncomputable abbrev JBPathAssemblyMapOf (z : JBPathAssemblyOf) : Prop :=
  let _ := z.hC
  (z.R.map z.F).p₀ = z.F.map z.R.p₀
noncomputable abbrev JBPathAssemblyFirstOf (z : JBPathAssemblyOf) : Prop :=
  let _ := z.hC
  let _ := z.binary
  z.R.p ≫ prod.fst = z.R.p₀
noncomputable abbrev JBPathAssemblyLastOf (z : JBPathAssemblyOf) : Prop :=
  let _ := z.hC
  let _ := z.binary
  z.R.p ≫ prod.snd = z.R.p₁
noncomputable abbrev JBPathAssemblyGluedOf (z : JBPathAssemblyOf) : Prop :=
  let _ := z.hC
  let _ := z.glue
  (z.R.trans z.S).p₀ = pullback.fst z.R.p₁ z.S.p₀ ≫ z.R.p₀

end
section
open MeasureTheory
structure JBJordanDifferenceOf (X : Type) [MeasurableSpace X] where
  μ : Measure X
  ν : Measure X
  [h : IsFiniteMeasure μ]
  [k : IsFiniteMeasure ν]
  j : JordanDecomposition X
  s : Set X
  hs : MeasurableSet s
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBJordanDifferenceValueOf (z : JBJordanDifferenceOf X) : ENNReal :=
  let _ := z.h
  let _ := z.k
  (Measure.jordanDecompositionOfToSignedMeasureSub z.μ z.ν).posPart z.s
noncomputable abbrev JBJordanDifferenceBaseOf (z : JBJordanDifferenceOf X) : ENNReal :=
  (z.μ - z.ν) z.s
noncomputable abbrev JBJordanDifferenceNegativeOf (z : JBJordanDifferenceOf X) : Prop :=
  let _ := z.h
  let _ := z.k
  (Measure.jordanDecompositionOfToSignedMeasureSub z.μ z.ν).negPart = z.ν - z.μ
noncomputable abbrev JBJordanDifferenceDiffOf (z : JBJordanDifferenceOf X) : Prop :=
  let _ := z.h
  let _ := z.k
  (Measure.jordanDecompositionOfToSignedMeasureSub z.μ z.ν).toSignedMeasure = z.μ.toSignedMeasure - z.ν.toSignedMeasure
noncomputable abbrev JBJordanDifferenceUniqueOf (z : JBJordanDifferenceOf X) : Prop :=
  let _ := z.h
  let _ := z.k
  (SignedMeasure.toJordanDecompositionEquiv X) (z.μ.toSignedMeasure - z.ν.toSignedMeasure) = (Measure.jordanDecompositionOfToSignedMeasureSub z.μ z.ν)
noncomputable abbrev JBJordanDifferenceRecoverOf (z : JBJordanDifferenceOf X) : Prop :=
  (SignedMeasure.toJordanDecompositionEquiv X) z.j.toSignedMeasure = z.j
noncomputable abbrev JBJordanDifferenceInverseOf (z : JBJordanDifferenceOf X) : Prop :=
  (SignedMeasure.toJordanDecompositionEquiv X).symm z.j = z.j.toSignedMeasure

end
section
open MeasureTheory
structure JBComplexSplitOf (X : Type) [MeasurableSpace X] where
  c : ComplexMeasure X
  μ : Measure X
  h : c.HaveLebesgueDecomposition μ
  s : Set X
  hs : MeasurableSet s
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBComplexSplitValueOf (z : JBComplexSplitOf X) : ℝ :=
  (ComplexMeasure.equivSignedMeasure z.c).1 z.s
noncomputable abbrev JBComplexSplitBaseOf (z : JBComplexSplitOf X) : ℝ :=
  (z.c z.s).re
noncomputable abbrev JBComplexSplitImagOf (z : JBComplexSplitOf X) : Prop :=
  ((ComplexMeasure.equivSignedMeasureₗ (R := ℝ)) z.c).2 z.s = (z.c z.s).im
noncomputable abbrev JBComplexSplitRecoverOf (z : JBComplexSplitOf X) : Prop :=
  ComplexMeasure.equivSignedMeasure.symm ((ComplexMeasure.equivSignedMeasureₗ (R := ℝ)) z.c) = z.c
noncomputable abbrev JBComplexSplitReOf (z : JBComplexSplitOf X) : Prop :=
  (z.c.singularPart z.μ).re = z.c.re.singularPart z.μ
noncomputable abbrev JBComplexSplitIntOf (z : JBComplexSplitOf X) : Prop :=
  Integrable (z.c.rnDeriv z.μ) z.μ
noncomputable abbrev JBComplexSplitSplitOf (z : JBComplexSplitOf X) : Prop :=
  z.c.singularPart z.μ + z.μ.withDensityᵥ (z.c.rnDeriv z.μ) = z.c

end
section
open MeasureTheory
structure JBGermPairOf (X : Type) [MeasurableSpace X] where
  μ : Measure X
  f : X →ₘ[μ] ℝ
  g : X →ₘ[μ] ℝ
  w : Filter.Germ (MeasureTheory.ae μ) ℝ → ℝ
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBGermPairValueOf (z : JBGermPairOf X) : ℝ :=
  z.w ((z.f + z.g).toGerm)
noncomputable abbrev JBGermPairBaseOf (z : JBGermPairOf X) : ℝ :=
  z.w (z.f.toGerm + z.g.toGerm)
noncomputable abbrev JBGermPairAddOf (z : JBGermPairOf X) : Prop :=
  AEEqFun.toGermAddMonoidHom z.f = z.f.toGerm
noncomputable abbrev JBGermPairMulOf (z : JBGermPairOf X) : Prop :=
  AEEqFun.toGermMonoidHom (z.f * z.g) = z.f.toGerm * z.g.toGerm
noncomputable abbrev JBGermPairIdentityOf (z : JBGermPairOf X) : Prop :=
  z.f.toGerm = z.g.toGerm ↔ z.f = z.g
noncomputable abbrev JBGermPairRepresentativeOf (z : JBGermPairOf X) : Prop :=
  z.f.toGerm = (z.f : X → ℝ)

end
section
open Filter
structure JBEventualSetsOf (X : Type) [MeasurableSpace X] where
  l : Filter X
  [h : CountableInterFilter l]
  s : Set X
  t : Set X
  hs : MeasurableSet s
  ht : t =ᶠ[l] s
  f : X → ℝ
  g : X → ℝ
  hf : Measurable f
  hg : g =ᶠ[l] f
  u : ℝ → ℝ
  hu : Measurable u
  a : Set ℝ
  ha : MeasurableSet a
variable {X : Type} [m : MeasurableSpace X]
noncomputable abbrev JBEventualSetsValueOf (z : JBEventualSetsOf X) : Set X :=
  (z.u ∘ z.g) ⁻¹' z.a
noncomputable abbrev JBEventualSetsBaseOf (z : JBEventualSetsOf X) : Set X :=
  z.g ⁻¹' (z.u ⁻¹' z.a)
noncomputable abbrev JBEventualSetsSetOf (z : JBEventualSetsOf X) : Prop :=
  let _ := z.h
  EventuallyMeasurableSet m z.l z.t
noncomputable abbrev JBEventualSetsFunctionOf (z : JBEventualSetsOf X) : Prop :=
  let _ := z.h
  EventuallyMeasurable m z.l z.g
noncomputable abbrev JBEventualSetsComposeOf (z : JBEventualSetsOf X) : Prop :=
  let _ := z.h
  EventuallyMeasurable m z.l (z.u ∘ z.g)
noncomputable abbrev JBEventualSetsEventOf (z : JBEventualSetsOf X) : Prop :=
  let _ := z.h
  EventuallyMeasurableSet m z.l ((z.u ∘ z.g) ⁻¹' z.a)

end
section
open MeasureTheory ProbabilityTheory
structure JBDualMomentOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [m : MeasurableSpace E]
  [op : OpensMeasurableSpace E]
  μ : Measure E
  h : MemLp id 2 μ
  f : StrongDual ℝ E
  g : StrongDual ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBDualMomentValueOf (z : JBDualMomentOf E) : ℝ :=
  let _ := z.m
  let _ := z.op
  uncenteredCovarianceBilinDual z.μ z.f z.g
noncomputable abbrev JBDualMomentBaseOf (z : JBDualMomentOf E) : ℝ :=
  let _ := z.m
  ∫ x, z.f x * z.g x ∂z.μ
noncomputable abbrev JBDualMomentBoundOf (z : JBDualMomentOf E) : Prop :=
  let _ := z.m
  let _ := z.op
  ‖uncenteredCovarianceBilinDual z.μ z.f z.g‖ ≤ ‖z.f‖ * ‖z.g‖ * ∫ x, ‖x‖ ^ 2 ∂z.μ
noncomputable abbrev JBDualMomentLpOf (z : JBDualMomentOf E) : Prop :=
  let _ := z.m
  let _ := z.op
  StrongDual.toLp z.μ 2 z.f = MemLp.toLp z.f (z.h.continuousLinearMap_comp z.f)
noncomputable abbrev JBDualMomentLinearOf (z : JBDualMomentOf E) : Prop :=
  let _ := z.m
  let _ := z.op
  StrongDual.toLpₗ z.μ 2 z.g = StrongDual.toLp z.μ 2 z.g
noncomputable abbrev JBDualMomentSumOf (z : JBDualMomentOf E) : Prop :=
  let _ := z.m
  let _ := z.op
  StrongDual.toLp z.μ 2 (z.f + z.g) = StrongDual.toLp z.μ 2 z.f + StrongDual.toLp z.μ 2 z.g

end
section
open MeasureTheory ProbabilityTheory MeasurableSpace
structure JBPartitionStageOf (X : Type) [MeasurableSpace X] where
  s : ℕ → Set X
  h : ∀ i, MeasurableSet (s i)
  x : X
  n : ℕ
variable {X : Type} [m : MeasurableSpace X]
noncomputable abbrev JBPartitionStageValueOf (z : JBPartitionStageOf X) : Set X :=
  memPartitionSet z.s 0 z.x
noncomputable abbrev JBPartitionStageBaseOf (z : JBPartitionStageOf X) : Set X :=
  ⋃₀ memPartition z.s 0
noncomputable abbrev JBPartitionStageCellOf (z : JBPartitionStageOf X) : Prop :=
  MeasurableSet[partitionFiltration z.h z.n] (memPartitionSet z.s z.n z.x)
noncomputable abbrev JBPartitionStageStageOf (z : JBPartitionStageOf X) : Prop :=
  partitionFiltration z.h z.n = generateFrom (memPartition z.s z.n)
noncomputable abbrev JBPartitionStageTotalOf (z : JBPartitionStageOf X) : Prop :=
  (⨆ n, partitionFiltration z.h n) = generateFrom (Set.range z.s)
noncomputable abbrev JBPartitionStageCriterionOf (z : JBPartitionStageOf X) : Prop :=
  generateFrom (memPartition z.s z.n) ≤ m ↔ memPartition z.s z.n ⊆ {s | MeasurableSet[m] s}

end
section
structure JBSupportKernelOf where
  X : Type
  Y : Type
  p : PMF X
  f : ∀ x ∈ p.support, PMF Y
  g : X → PMF Y
  y : Y
noncomputable abbrev JBSupportKernelValueOf (z : JBSupportKernelOf) : ENNReal :=
  (z.p.bindOnSupport fun x _ ↦ z.g x) z.y
noncomputable abbrev JBSupportKernelBaseOf (z : JBSupportKernelOf) : ENNReal :=
  z.p.bind z.g z.y
noncomputable abbrev JBSupportKernelTotalOf (z : JBSupportKernelOf) : Prop :=
  (z.p.bindOnSupport fun x _ ↦ z.g x) = z.p.bind z.g
noncomputable abbrev JBSupportKernelUnionOf (z : JBSupportKernelOf) : Prop :=
  (z.p.bindOnSupport z.f).support = ⋃ (a : z.X) (h : a ∈ z.p.support), (z.f a h).support
noncomputable abbrev JBSupportKernelPositiveOf (z : JBSupportKernelOf) : Prop :=
  z.y ∈ (z.p.bindOnSupport z.f).support ↔ ∃ (a : z.X) (h : a ∈ z.p.support), z.y ∈ (z.f a h).support
noncomputable abbrev JBSupportKernelZeroOf (z : JBSupportKernelOf) : Prop :=
  z.p.bindOnSupport z.f z.y = 0 ↔ ∀ (a) (ha : z.p a ≠ 0), z.f a ha z.y = 0

end
section
open MeasureTheory
structure JBDualLawTestOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [m : MeasurableSpace E]
  [op : BorelSpace E]
  [sep : TopologicalSpace.SeparableSpace E]
  μ : ProbabilityMeasure E
  f : StrongDual ℝ E
  x : E
  s : Set E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBDualLawTestValueOf (z : JBDualLawTestOf E) : ENNReal :=
  let _ := z.m
  let _ := z.op
  let _ := z.sep
  ((LevyProkhorov.toMeasureEquiv ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)) z.μ) : ProbabilityMeasure E) : Measure E) z.s
noncomputable abbrev JBDualLawTestBaseOf (z : JBDualLawTestOf E) : ENNReal :=
  let _ := z.m
  (z.μ : Measure E) z.s
noncomputable abbrev JBDualLawTestHomeoOf (z : JBDualLawTestOf E) : Prop :=
  let _ := z.m
  let _ := z.op
  let _ := z.sep
  (LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)).symm ((LevyProkhorov.probabilityMeasureHomeomorph (Ω := E)) z.μ) = z.μ
noncomputable abbrev JBDualLawTestTestOf (z : JBDualLawTestOf E) : ℂ :=
  BoundedContinuousFunction.probCharDual z.f z.x
noncomputable abbrev JBDualLawTestPhaseOf (z : JBDualLawTestOf E) : ℂ :=
  Complex.exp ((z.f z.x : ℂ) * Complex.I)
noncomputable abbrev JBDualLawTestNormOf (z : JBDualLawTestOf E) : Prop :=
  ‖BoundedContinuousFunction.probCharDual z.f z.x‖ = 1

end
section
structure JBTopSumOf where
  x : ENNReal
  a : NNReal
  f : NNReal ⊕ Unit → ℝ
  hf : Measurable f
noncomputable abbrev JBTopSumValueOf (z : JBTopSumOf) : ℝ :=
  z.f (ENNReal.ennrealEquivSum z.x)
noncomputable abbrev JBTopSumBaseOf (z : JBTopSumOf) : ℝ :=
  z.f (WithTop.measurableEquivSum (ι := NNReal) z.x)
noncomputable abbrev JBTopSumFiniteOf (z : JBTopSumOf) : Prop :=
  ENNReal.ennrealEquivSum z.a = Sum.inl z.a
noncomputable abbrev JBTopSumTopOf (z : JBTopSumOf) : Prop :=
  z.f (ENNReal.ennrealEquivSum ⊤) = z.f (Sum.inr ())
noncomputable abbrev JBTopSumInverseOf (z : JBTopSumOf) : Prop :=
  ENNReal.ennrealEquivSum.symm (ENNReal.ennrealEquivSum z.x) = z.x
noncomputable abbrev JBTopSumMeasOf (z : JBTopSumOf) : Prop :=
  Measurable (z.f ∘ ENNReal.ennrealEquivSum)

end
section
structure JBListedProductOf (X : Type) [MeasurableSpace X] where
  I : Type
  [dec : DecidableEq I]
  l : List I
  nd : l.Nodup
  all : ∀ i, i ∈ l
  f : Option I → X
  j : I
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBListedProductValueOf (z : JBListedProductOf X) : X :=
  ((MeasurableEquiv.piOptionEquivProd (fun _ : Option z.I ↦ X)) z.f).2
noncomputable abbrev JBListedProductBaseOf (z : JBListedProductOf X) : X :=
  z.f none
noncomputable abbrev JBListedProductOrdOf (z : JBListedProductOf X) : Prop :=
  ((MeasurableEquiv.piOptionEquivProd (fun _ : Option z.I ↦ X)) z.f).1 z.j = z.f (some z.j)
noncomputable abbrev JBListedProductReturnOf (z : JBListedProductOf X) : Prop :=
  (MeasurableEquiv.piOptionEquivProd (fun _ : Option z.I ↦ X)).symm ((MeasurableEquiv.piOptionEquivProd (fun _ : Option z.I ↦ X)) z.f) = z.f
noncomputable abbrev JBListedProductTupleOf (z : JBListedProductOf X) : Prop :=
  let _ := z.dec
  (MeasurableEquiv.piMeasurableEquivTProd (π := fun _ : z.I ↦ X) z.nd z.all).symm ((MeasurableEquiv.piMeasurableEquivTProd (π := fun _ : z.I ↦ X) z.nd z.all) (fun i ↦ z.f (some i))) = (fun i ↦ z.f (some i))
noncomputable abbrev JBListedProductMeasOf (z : JBListedProductOf X) : Prop :=
  let _ := z.dec
  Measurable (MeasurableEquiv.piMeasurableEquivTProd (π := fun _ : z.I ↦ X) z.nd z.all)
noncomputable abbrev JBListedProductInvOf (z : JBListedProductOf X) : Prop :=
  let _ := z.dec
  Measurable (MeasurableEquiv.piMeasurableEquivTProd (π := fun _ : z.I ↦ X) z.nd z.all).symm

end
section
open MeasureTheory ProbabilityTheory
structure JBConditionalDensitySectionOf (X : Type) [MeasurableSpace X] where
  Y : Type
  [m : MeasurableSpace Y]
  [cg : MeasurableSpace.CountablyGenerated Y]
  k : Kernel X (Y × ℝ)
  [fin : IsFiniteKernel k]
  x : X
  y : Y
  s : Set Y
  hs : MeasurableSet s
  t : ℝ
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBConditionalDensitySectionValueOf (z : JBConditionalDensitySectionOf X) : ℝ :=
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  ∫ y in z.s, Kernel.condKernelCDF z.k (z.x,y) z.t ∂(Kernel.fst z.k z.x)
noncomputable abbrev JBConditionalDensitySectionBaseOf (z : JBConditionalDensitySectionOf X) : ℝ :=
  let _ := z.m
  (z.k z.x).real (z.s ×ˢ Set.Iic z.t)
noncomputable abbrev JBConditionalDensitySectionIntOf (z : JBConditionalDensitySectionOf X) : Prop :=
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  Integrable (fun y ↦ Kernel.condKernelCDF z.k (z.x,y) z.t) (Kernel.fst z.k z.x)
noncomputable abbrev JBConditionalDensitySectionMeasOf (z : JBConditionalDensitySectionOf X) : Prop :=
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  Measurable (fun q ↦ Kernel.condKernelCDF z.k q z.t)
noncomputable abbrev JBConditionalDensitySectionLowOf (z : JBConditionalDensitySectionOf X) : Prop :=
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  0 ≤ Kernel.condKernelCDF z.k (z.x,z.y) z.t
noncomputable abbrev JBConditionalDensitySectionHighOf (z : JBConditionalDensitySectionOf X) : Prop :=
  let _ := z.m
  let _ := z.cg
  let _ := z.fin
  Kernel.condKernelCDF z.k (z.x,z.y) z.t ≤ 1

end
section
structure JBCircleWindowOf where
  T : ℝ
  pos : Fact (0 < T)
  a : ℝ
  x : AddCircle T
  f : AddCircle T → ℝ
  hf : Measurable f
noncomputable abbrev JBCircleWindowValueOf (z : JBCircleWindowOf) : ℝ :=
  let _ := z.pos
  z.f ((AddCircle.measurableEquivIoc z.T z.a).symm ((AddCircle.measurableEquivIoc z.T z.a) z.x))
noncomputable abbrev JBCircleWindowBaseOf (z : JBCircleWindowOf) : ℝ :=
  let _ := z.pos
  z.f ((AddCircle.measurableEquivIco z.T z.a).symm ((AddCircle.measurableEquivIco z.T z.a) z.x))
noncomputable abbrev JBCircleWindowBoundsOf (z : JBCircleWindowOf) : Prop :=
  let _ := z.pos
  ((AddCircle.measurableEquivIoc z.T z.a) z.x).val ∈ Set.Ioc z.a (z.a + z.T)
noncomputable abbrev JBCircleWindowSecondOf (z : JBCircleWindowOf) : Prop :=
  let _ := z.pos
  ((AddCircle.measurableEquivIco z.T z.a) z.x).val ∈ Set.Ico z.a (z.a + z.T)
noncomputable abbrev JBCircleWindowRightOf (z : JBCircleWindowOf) : Prop :=
  let _ := z.pos
  Measurable (z.f ∘ (AddCircle.measurableEquivIoc z.T z.a).symm)
noncomputable abbrev JBCircleWindowLeftOf (z : JBCircleWindowOf) : Prop :=
  let _ := z.pos
  Measurable (z.f ∘ (AddCircle.measurableEquivIco z.T z.a).symm)

end
section OrthogonalReflectionSummands
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrReSuQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  [a : HasCoproduct (OrthogonalReflection.D₁.obj₁ (W := W) (Z := X))]
  [b : HasCoproduct (OrthogonalReflection.D₁.obj₂ (W := W) (Z := X))]
  d : OrthogonalReflection.D₁ W X
abbrev JFOrReSuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrReSuQData C
open Classical in
noncomputable abbrev JFOrReSuQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrReSuQInputOf C) : S.d.1.1.left ⟶ (letI := S.a; letI := S.b; ∐ (OrthogonalReflection.D₁.obj₂ (W := S.W) (Z := S.X))) := letI := S.a; letI := S.b; Sigma.ι OrthogonalReflection.D₁.obj₁ S.d ≫ OrthogonalReflection.D₁.t S.W S.X
open Classical in
noncomputable abbrev JFOrReSuQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrReSuQInputOf C) : S.d.1.1.left ⟶ (letI := S.a; letI := S.b; ∐ (OrthogonalReflection.D₁.obj₂ (W := S.W) (Z := S.X))) := letI := S.a; letI := S.b; S.d.1.1.hom ≫ Sigma.ι OrthogonalReflection.D₁.obj₂ S.d
end OrthogonalReflectionSummands
section SuccessorExtensionOldMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuExOlMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [a : LinearOrder J]
  [b : SuccOrder J]
  j : J
  h : ¬ IsMax j
  F : Set.Iic j ⥤ C
  X : C
  t : F.obj ⟨j, by simp⟩ ⟶ X
  u : J
  v : J
  i : u ≤ v
  k : v ≤ j
abbrev JFSuExOlMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuExOlMaQData C
open Classical in
noncomputable abbrev JFSuExOlMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuExOlMaQInputOf C) : Prop := letI := S.a; letI := S.b; SmallObject.SuccStruct.extendToSucc.map S.h S.F S.t S.u S.v S.i (S.k.trans (Order.le_succ S.j)) = (SmallObject.SuccStruct.extendToSucc.objIso S.F S.X ⟨S.u, S.i.trans S.k⟩).hom ≫ S.F.map (homOfLE S.i) ≫ (SmallObject.SuccStruct.extendToSucc.objIso S.F S.X ⟨S.v, S.k⟩).inv
end SuccessorExtensionOldMaps
section TransfiniteLimitLiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrLiLiCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [a : LinearOrder J]
  [b : OrderBot J]
  F : J ⥤ C
  [w : F.IsWellOrderContinuous]
  c : Cocone F
  X : C
  Y : C
  p : X ⟶ Y
  f : F.obj ⊥ ⟶ X
  g : c.pt ⟶ Y
  j : J
  h : Order.IsSuccLimit j
  s : ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙ HasLiftingProperty.transfiniteComposition.sqFunctor c p f g).sections
  i : J
  k : i < j
abbrev JFTrLiLiCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrLiLiCpQData C
open Classical in
noncomputable abbrev JFTrLiLiCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLiLiCpQInputOf C) : (letI := S.a; letI := S.b; letI := S.w; S.F.obj S.i) ⟶ S.X := letI := S.a; letI := S.b; letI := S.w; S.F.map (homOfLE S.k.le) ≫ HasLiftingProperty.transfiniteComposition.wellOrderInductionData.liftHom S.h S.s
open Classical in
noncomputable abbrev JFTrLiLiCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLiLiCpQInputOf C) : (letI := S.a; letI := S.b; letI := S.w; S.F.obj S.i) ⟶ S.X := letI := S.a; letI := S.b; letI := S.w; (S.s.1 ⟨⟨S.i, S.k⟩⟩).f'
end TransfiniteLimitLiftComponents
section IntegerShiftCommutationSigns
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInShCoSiQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [h : HasShift C ℤ]
  [a : ∀ n : ℤ, (shiftFunctor C n).Additive]
  i : ℤ
  j : ℤ
abbrev JFInShCoSiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInShCoSiQData C
open Classical in
noncomputable abbrev JFInShCoSiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInShCoSiQInputOf C) : Prop := letI := S.p; letI := S.h; letI := S.a; (CommShift₂Setup.int (D := C)).ε S.i S.j = (-1 : (CatCenter C)ˣ) ^ (S.i * S.j)
end IntegerShiftCommutationSigns
section UnderlyingBasedTransformationMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnBaTrMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : BasedCategory.{0,0} C
  Y : BasedCategory.{0,0} C
  F : BasedFunctor X Y
  G : BasedFunctor X Y
  a : BasedNatTrans F G
abbrev JFUnBaTrMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnBaTrMaQData C
open Classical in
noncomputable abbrev JFUnBaTrMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnBaTrMaQInputOf C) : Prop := (BasedNatTrans.forgetful S.X S.Y).map S.a = S.a.toNatTrans
end UnderlyingBasedTransformationMaps
section TransportEnrichmentUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFTrEnUnCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  W : Type
  [w : Leanify.Types.SmallCategory W]
  [n : MonoidalCategory W]
  F : C ⥤ W
  [l : F.LaxMonoidal]
  D : Type
  [d : EnrichedCategory C D]
  e : ∀ v : C, (𝟙_ C ⟶ v) ≃ (𝟙_ W ⟶ F.obj v)
  h : ∀ v (f : 𝟙_ C ⟶ v), e v f = Functor.LaxMonoidal.ε F ≫ F.map f
  X : TransportEnrichment F (ForgetEnrichment C D)
abbrev JFTrEnUnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrEnUnCpQData C
open Classical in
noncomputable abbrev JFTrEnUnCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrEnUnCpQInputOf C) : Prop := letI := S.m; letI := S.w; letI := S.n; letI := S.l; letI := S.d; (TransportEnrichment.forgetEnrichmentEquiv S.F S.D S.e S.h).unitIso.hom.app S.X = 𝟙 S.X
end TransportEnrichmentUnitComponents
section OppositeEnrichmentArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpEnArQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : EnrichedCategory C D]
  X : ForgetEnrichment C Dᵒᵖ
  Y : ForgetEnrichment C Dᵒᵖ
  f : X ⟶ Y
abbrev JFOpEnArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpEnArQData C
open Classical in
noncomputable abbrev JFOpEnArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpEnArQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; (forgetEnrichmentOppositeEquivalence C S.D).functor.map S.f = S.f.op
end OppositeEnrichmentArrows
section LeftKanComponentCones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLKaCpCnQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  F : B ⥤ C
  G : D ⥤ C
  f : F ⟶ L ⋙ G
  Y : D
  i : CostructuredArrow L Y
abbrev JFLKaCpCnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLKaCpCnQData C
open Classical in
noncomputable abbrev JFLKaCpCnQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLKaCpCnQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.i.left) ⟶ (letI := S.b; letI := S.d; S.G.obj S.Y) := letI := S.b; letI := S.d; (Functor.costructuredArrowMapCocone S.L S.F S.G S.f S.Y).ι.app S.i
open Classical in
noncomputable abbrev JFLKaCpCnQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLKaCpCnQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.i.left) ⟶ (letI := S.b; letI := S.d; S.G.obj S.Y) := letI := S.b; letI := S.d; S.f.app S.i.left ≫ S.G.map S.i.hom
end LeftKanComponentCones
section RightKanComponentCones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRKaCpCnQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  F : B ⥤ C
  G : D ⥤ C
  f : L ⋙ G ⟶ F
  Y : D
  i : StructuredArrow Y L
abbrev JFRKaCpCnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRKaCpCnQData C
open Classical in
noncomputable abbrev JFRKaCpCnQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRKaCpCnQInputOf C) : (letI := S.b; letI := S.d; S.G.obj S.Y) ⟶ (letI := S.b; letI := S.d; S.F.obj S.i.right) := letI := S.b; letI := S.d; (Functor.structuredArrowMapCone S.L S.F S.G S.f S.Y).π.app S.i
open Classical in
noncomputable abbrev JFRKaCpCnQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRKaCpCnQInputOf C) : (letI := S.b; letI := S.d; S.G.obj S.Y) ⟶ (letI := S.b; letI := S.d; S.F.obj S.i.right) := letI := S.b; letI := S.d; S.G.map S.i.hom ≫ S.f.app S.i.right
end RightKanComponentCones
section LeftKanUniquenessComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLKaUnCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  F : B ⥤ C
  G : D ⥤ C
  H : D ⥤ C
  f : F ⟶ L ⋙ G
  g : F ⟶ L ⋙ H
  [u : G.IsLeftKanExtension f]
  [v : H.IsLeftKanExtension g]
  X : B
abbrev JFLKaUnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLKaUnCpQData C
open Classical in
noncomputable abbrev JFLKaUnCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLKaUnCpQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.H.obj (S.L.obj S.X)) := letI := S.b; letI := S.d; letI := S.u; letI := S.v; S.f.app S.X ≫ (Functor.leftKanExtensionUnique S.G S.f S.H S.g).hom.app (S.L.obj S.X)
open Classical in
noncomputable abbrev JFLKaUnCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLKaUnCpQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.H.obj (S.L.obj S.X)) := letI := S.b; letI := S.d; S.g.app S.X
end LeftKanUniquenessComponents
section RightKanUniquenessComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRKaUnCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  F : B ⥤ C
  G : D ⥤ C
  H : D ⥤ C
  f : L ⋙ G ⟶ F
  g : L ⋙ H ⟶ F
  [u : G.IsRightKanExtension f]
  [v : H.IsRightKanExtension g]
  X : B
abbrev JFRKaUnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRKaUnCpQData C
open Classical in
noncomputable abbrev JFRKaUnCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRKaUnCpQInputOf C) : (letI := S.b; letI := S.d; S.G.obj (S.L.obj S.X)) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; letI := S.u; letI := S.v; (Functor.rightKanExtensionUnique S.G S.f S.H S.g).hom.app (S.L.obj S.X) ≫ S.g.app S.X
open Classical in
noncomputable abbrev JFRKaUnCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRKaUnCpQInputOf C) : (letI := S.b; letI := S.d; S.G.obj (S.L.obj S.X)) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; S.f.app S.X
end RightKanUniquenessComponents
section LeftKanTransportAcrossIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKaTrAcQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  F : B ⥤ C
  G : D ⥤ C
  P : B ⥤ C
  H : D ⥤ C
  i : F ≅ P
  f : F ⟶ L ⋙ G
  g : P ⟶ L ⋙ H
  [u : G.IsLeftKanExtension f]
  [v : H.IsLeftKanExtension g]
  X : B
abbrev JFLeKaTrAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKaTrAcQData C
open Classical in
noncomputable abbrev JFLeKaTrAcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKaTrAcQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.H.obj (S.L.obj S.X)) := letI := S.b; letI := S.d; letI := S.u; letI := S.v; S.f.app S.X ≫ (Functor.leftKanExtensionUniqueOfIso S.G S.f S.i S.H S.g).hom.app (S.L.obj S.X)
open Classical in
noncomputable abbrev JFLeKaTrAcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKaTrAcQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.H.obj (S.L.obj S.X)) := letI := S.b; letI := S.d; S.i.hom.app S.X ≫ S.g.app S.X
end LeftKanTransportAcrossIsomorphisms
section RightKanHomCorrespondenceComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKaHoCrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  F : B ⥤ C
  G : D ⥤ C
  H : D ⥤ C
  f : L ⋙ G ⟶ F
  [u : G.IsRightKanExtension f]
  g : H ⟶ G
  X : B
abbrev JFRiKaHoCrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKaHoCrCpQData C
open Classical in
noncomputable abbrev JFRiKaHoCrCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKaHoCrCpQInputOf C) : (letI := S.b; letI := S.d; S.H.obj (S.L.obj S.X)) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; letI := S.u; (Functor.homEquivOfIsRightKanExtension S.G S.f S.H S.g).app S.X
open Classical in
noncomputable abbrev JFRiKaHoCrCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKaHoCrCpQInputOf C) : (letI := S.b; letI := S.d; S.H.obj (S.L.obj S.X)) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; S.g.app (S.L.obj S.X) ≫ S.f.app S.X
end RightKanHomCorrespondenceComponents
section LeftFunctorSumComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnSulCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  F : B ⥤ C
  G : D ⥤ C
  X : B
abbrev JFFnSulCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnSulCpQData C
open Classical in
noncomputable abbrev JFFnSulCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnSulCpQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; (Functor.inlCompSum' S.F S.G).hom.app S.X
open Classical in
noncomputable abbrev JFFnSulCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnSulCpQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; 𝟙 (S.F.obj S.X)
end LeftFunctorSumComponents
section RightFunctorSumComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnSurCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  F : B ⥤ C
  G : D ⥤ C
  X : D
abbrev JFFnSurCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnSurCpQData C
open Classical in
noncomputable abbrev JFFnSurCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnSurCpQInputOf C) : (letI := S.b; letI := S.d; S.G.obj S.X) ⟶ (letI := S.b; letI := S.d; S.G.obj S.X) := letI := S.b; letI := S.d; (Functor.inrCompSum' S.F S.G).hom.app S.X
open Classical in
noncomputable abbrev JFFnSurCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnSurCpQInputOf C) : (letI := S.b; letI := S.d; S.G.obj S.X) ⟶ (letI := S.b; letI := S.d; S.G.obj S.X) := letI := S.b; letI := S.d; 𝟙 (S.G.obj S.X)
end RightFunctorSumComponents
section ConstantFunctorCompositionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFnCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  F : B ⥤ C
  X : B
  Y : D
abbrev JFCoFnCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFnCoCpQData C
open Classical in
noncomputable abbrev JFCoFnCoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFnCoCpQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; ((Functor.compConstIso (J := S.D) S.F).hom.app S.X).app S.Y
open Classical in
noncomputable abbrev JFCoFnCoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFnCoCpQInputOf C) : (letI := S.b; letI := S.d; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; S.F.obj S.X) := letI := S.b; letI := S.d; 𝟙 (S.F.obj S.X)
end ConstantFunctorCompositionComponents
section OppositeFunctorReturnComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFnReCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ Dᵒᵖ
  X : Cᵒᵖ
abbrev JFOpFnReCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpFnReCpQData C
open Classical in
noncomputable abbrev JFOpFnReCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpFnReCpQInputOf C) : Prop := letI := S.d; (Functor.unopOpIso S.F).hom.app S.X = 𝟙 _
end OppositeFunctorReturnComponents
section FunctorHomObjectEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnHoObEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  A : C ⥤ Type
  a : Functor.HomObj F G A
  X : C
  x : F.obj X
  y : A.obj X
abbrev JFFnHoObEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnHoObEvQData C
open Classical in
noncomputable abbrev JFFnHoObEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnHoObEvQInputOf C) : Prop := (Functor.homObjEquiv S.F S.G S.A S.a).app S.X (S.x, S.y) = S.a.app S.X S.y S.x
end FunctorHomObjectEvaluations
section RepresentingElementRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReElReQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  [h : F.IsRepresentable]
  X : C
  f : X ⟶ F.reprX
abbrev JFReElReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReElReQData C
open Classical in
noncomputable abbrev JFReElReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReElReQInputOf C) : Prop := letI := S.h; S.F.reprW.hom.app (Opposite.op S.X) S.f = S.F.map S.f.op (Functor.reprx S.F)
end RepresentingElementRestrictions
section SectionTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  s : F.sections
  X : C
  T : Type
  [u : Unique T]
  x : T
abbrev JFSeTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeTrVaQData C
open Classical in
noncomputable abbrev JFSeTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeTrVaQInputOf C) : Prop := letI := S.u; (Functor.sectionsEquivHom S.F S.T S.s).app S.X S.x = S.s.1 S.X
end SectionTransformationValues
section ObjectBijectionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFObBiReQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [h : F.IsIso]
  X : C
abbrev JFObBiReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFObBiReQData C
open Classical in
noncomputable abbrev JFObBiReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFObBiReQInputOf C) : Prop := letI := S.d; letI := S.h; (Functor.objEquiv S.F).symm (S.F.obj S.X) = S.X
end ObjectBijectionRecovery
section ColimitTypeRepresentativeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClTyReRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  c : F.CoconeTypes.{0}
  h : c.IsColimit
  X : C
  x : F.obj X
abbrev JFClTyReRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClTyReRcQData C
open Classical in
noncomputable abbrev JFClTyReRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClTyReRcQInputOf C) : Prop := (Functor.CoconeTypes.IsColimit.equiv S.h).symm (S.c.ι S.X S.x) = (Functor.coconeTypes S.F).ι S.X S.x
end ColimitTypeRepresentativeRecovery
section InducedGrpTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrTrCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : CartesianMonoidalCategory C]
  [n : CartesianMonoidalCategory D]
  F : D ⥤ C
  G : D ⥤ C
  [f : F.Monoidal]
  [g : G.Monoidal]
  a : F ⟶ G
  X : Grp D
abbrev JFGrTrCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrTrCaQData C
open Classical in
noncomputable abbrev JFGrTrCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; ((Functor.mapGrpNatTrans S.a).app S.X).hom.hom
open Classical in
noncomputable abbrev JFGrTrCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.a.app S.X.X
end InducedGrpTransformationComponents
section InducedAddGrpTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdGrTrCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : CartesianMonoidalCategory C]
  [n : CartesianMonoidalCategory D]
  F : D ⥤ C
  G : D ⥤ C
  [f : F.Monoidal]
  [g : G.Monoidal]
  a : F ⟶ G
  X : AddGrp D
abbrev JFAdGrTrCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdGrTrCaQData C
open Classical in
noncomputable abbrev JFAdGrTrCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdGrTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; ((Functor.mapAddGrpNatTrans S.a).app S.X).hom.hom
open Classical in
noncomputable abbrev JFAdGrTrCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdGrTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; S.a.app S.X.X
end InducedAddGrpTransformationComponents
section InducedAddMonTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdMoTrCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  [n : MonoidalCategory D]
  F : D ⥤ C
  G : D ⥤ C
  [f : F.LaxMonoidal]
  [g : G.LaxMonoidal]
  a : F ⟶ G
  [t : NatTrans.IsMonoidal a]
  X : AddMon D
abbrev JFAdMoTrCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdMoTrCaQData C
open Classical in
noncomputable abbrev JFAdMoTrCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdMoTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; letI := S.t; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; letI := S.t; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; letI := S.t; ((Functor.mapAddMonNatTrans S.a).app S.X).hom
open Classical in
noncomputable abbrev JFAdMoTrCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdMoTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; letI := S.t; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; letI := S.t; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.f; letI := S.g; letI := S.t; S.a.app S.X.X
end InducedAddMonTransformationComponents
section InducedCommMonTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmMoTrCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory C]
  [n : MonoidalCategory D]
  [b : BraidedCategory C]
  [c : BraidedCategory D]
  F : LaxBraidedFunctor D C
  G : LaxBraidedFunctor D C
  a : F ⟶ G
  X : CommMon D
abbrev JFCmMoTrCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmMoTrCaQData C
open Classical in
noncomputable abbrev JFCmMoTrCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmMoTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.b; letI := S.c; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.b; letI := S.c; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.b; letI := S.c; (((Functor.mapCommMonFunctor S.D C).map S.a).app S.X).hom.hom
open Classical in
noncomputable abbrev JFCmMoTrCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmMoTrCaQInputOf C) : (letI := S.d; letI := S.m; letI := S.n; letI := S.b; letI := S.c; S.F.obj S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.n; letI := S.b; letI := S.c; S.G.obj S.X.X) := letI := S.d; letI := S.m; letI := S.n; letI := S.b; letI := S.c; S.a.hom.hom.app S.X.X
end InducedCommMonTransformationComponents
section ExactWhiskeringAgreement
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExWhAgQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  F : B ⥤ₑ C
  G : C ⥤ₑ D
abbrev JFExWhAgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExWhAgQData C
open Classical in
noncomputable abbrev JFExWhAgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExWhAgQInputOf C) : Prop := letI := S.b; letI := S.d; ((ExactFunctor.whiskeringLeft S.B C S.D).obj S.F).obj S.G = ((ExactFunctor.whiskeringRight S.B C S.D).obj S.G).obj S.F
end ExactWhiskeringAgreement
section FreeGroupoidGeneratorImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGrGeImQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFFrGrGeImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGrGeImQData C
open Classical in
noncomputable abbrev JFFrGrGeImQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGrGeImQInputOf C) : Prop := letI := S.d; (FreeGroupoid.map S.F).map (FreeGroupoid.homMk S.f) = FreeGroupoid.homMk (S.F.map S.f)
end FreeGroupoidGeneratorImages
section FreeReflexiveGeneratorImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrRfGeImQData (C : Type) where
  [r : ReflQuiver.{0} C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFFrRfGeImQInputOf (C : Type) := JFFrRfGeImQData C
open Classical in
noncomputable abbrev JFFrRfGeImQLawOf {C : Type} (S : JFFrRfGeImQInputOf C) : Prop := letI := S.r; Cat.FreeRefl.morphismPropertyHomMk C (Cat.FreeRefl.homMk S.f)
end FreeReflexiveGeneratorImages
section MappedDifferentialArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaDiArQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  T : Type
  [a : AddMonoidWithOne T]
  [z : HasZeroMorphisms C]
  [w : HasZeroMorphisms D]
  [h : HasShift C T]
  [k : HasShift D T]
  F : D ⥤ C
  u : shiftFunctor D (1 : T) ⋙ F ⟶ F ⋙ shiftFunctor C (1 : T)
  p : ∀ X Y, F.map (0 : X ⟶ Y) = 0
  X : DifferentialObject T D
abbrev JFMaDiArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaDiArQData C
open Classical in
noncomputable abbrev JFMaDiArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaDiArQInputOf C) : (letI := S.d; letI := S.a; letI := S.z; letI := S.w; letI := S.h; letI := S.k; S.F.obj S.X.obj) ⟶ (letI := S.d; letI := S.a; letI := S.z; letI := S.w; letI := S.h; letI := S.k; (shiftFunctor C (1 : S.T)).obj (S.F.obj S.X.obj)) := letI := S.d; letI := S.a; letI := S.z; letI := S.w; letI := S.h; letI := S.k; ((Functor.mapDifferentialObject (D := C) S.F S.u S.p).obj S.X).d
open Classical in
noncomputable abbrev JFMaDiArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaDiArQInputOf C) : (letI := S.d; letI := S.a; letI := S.z; letI := S.w; letI := S.h; letI := S.k; S.F.obj S.X.obj) ⟶ (letI := S.d; letI := S.a; letI := S.z; letI := S.w; letI := S.h; letI := S.k; (shiftFunctor C (1 : S.T)).obj (S.F.obj S.X.obj)) := letI := S.d; letI := S.a; letI := S.z; letI := S.w; letI := S.h; letI := S.k; S.F.map S.X.d ≫ S.u.app S.X.obj
end MappedDifferentialArrows
section PrecompositionElementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrElVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ Type
  x : (F ⋙ G).Elements
abbrev JFPrElVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrElVaQData C
open Classical in
noncomputable abbrev JFPrElVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrElVaQInputOf C) : Prop := letI := S.d; ((Functor.Elements.precomp S.F S.G).obj S.x).val = S.x.val
end PrecompositionElementValues
section ShrunkYonedaElementCocones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShYoElCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  x : F.Elements
  f : x.obj ⟶ X
abbrev JFShYoElCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShYoElCoQData C
open Classical in
noncomputable abbrev JFShYoElCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYoElCoQInputOf C) : Prop := (Functor.Elements.coconeπOpCompShrinkYonedaObj S.F S.X).ι.app (Opposite.op S.x) (shrinkYonedaObjObjEquiv.symm S.f) = S.F.map S.f S.x.val
end ShrunkYonedaElementCocones
section DenseHypercoverCospanComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  G : B ⥤ D
  X : D
  U : G.PreOneHypercoverDenseData.{0} X
  P : Bᵒᵖ ⥤ C
  Q : Bᵒᵖ ⥤ C
  f : P ⟶ Q
  i : U.I₀
abbrev JFDeHyCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyCoCpQData C
open Classical in
noncomputable abbrev JFDeHyCoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyCoCpQInputOf C) : (letI := S.b; letI := S.d; S.P.obj (Opposite.op (S.U.X S.i))) ⟶ (letI := S.b; letI := S.d; S.Q.obj (Opposite.op (S.U.X S.i))) := letI := S.b; letI := S.d; (Functor.PreOneHypercoverDenseData.multicospanMap S.U S.f).app (.left S.i)
open Classical in
noncomputable abbrev JFDeHyCoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyCoCpQInputOf C) : (letI := S.b; letI := S.d; S.P.obj (Opposite.op (S.U.X S.i))) ⟶ (letI := S.b; letI := S.d; S.Q.obj (Opposite.op (S.U.X S.i))) := letI := S.b; letI := S.d; S.f.app (Opposite.op (S.U.X S.i))
end DenseHypercoverCospanComponents
section CoverDenseYonedaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDeYoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  K : GrothendieckTopology D
  G : B ⥤ D
  [c : G.IsCoverDense K]
  [l : G.IsLocallyFull K]
  P : Dᵒᵖ ⥤ C
  Q : Sheaf K C
  f : G.op ⋙ P ⟶ G.op ⋙ Q.obj
  U : Dᵒᵖ
  X : Cᵒᵖ
abbrev JFCoDeYoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDeYoVaQData C
open Classical in
noncomputable abbrev JFCoDeYoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDeYoVaQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.c; letI := S.l; ((Functor.IsCoverDense.sheafYonedaHom S.f).app S.U).app S.X = ((Functor.IsCoverDense.sheafCoyonedaHom S.f).app S.X).app S.U
end CoverDenseYonedaValues
section RefinedCoverRelationLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfCoReLeQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  U : J.Cover X
  V : J.Cover X
  f : U ⟶ V
  i : U.Arrow
  j : U.Arrow
  r : i.Relation j
abbrev JFRfCoReLeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfCoReLeQData C
open Classical in
noncomputable abbrev JFRfCoReLeQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfCoReLeQInputOf C) : S.r.Z ⟶ S.j.Y := (GrothendieckTopology.Cover.Arrow.Relation.map S.r S.f).g₂
open Classical in
noncomputable abbrev JFRfCoReLeQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfCoReLeQInputOf C) : S.r.Z ⟶ S.j.Y := (GrothendieckTopology.Cover.Relation.mk' S.r).r.g₂
end RefinedCoverRelationLegs
section CoverPrecompositionRelations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPrReQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  U : J.Cover X
  i : U.Arrow
  Z : C
  g : Z ⟶ i.Y
abbrev JFCoPrReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPrReQData C
open Classical in
noncomputable abbrev JFCoPrReQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrReQInputOf C) : S.Z ⟶ S.i.Y := (GrothendieckTopology.Cover.Arrow.precompRelation S.i S.g).g₂
open Classical in
noncomputable abbrev JFCoPrReQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrReQInputOf C) : S.Z ⟶ S.i.Y := S.g
end CoverPrecompositionRelations
section SubcanonicalHypercoverGluingComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuHyGlCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [p : J.Subcanonical]
  X : C
  Y : C
  E : J.OneHypercover.{0} X
  f : ∀ i, E.X i ⟶ Y
  h : ∀ ⦃i j : E.I₀⦄ (k : E.I₁ i j), E.p₁ k ≫ f i = E.p₂ k ≫ f j
  i : E.I₀
abbrev JFSuHyGlCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuHyGlCpQData C
open Classical in
noncomputable abbrev JFSuHyGlCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuHyGlCpQInputOf C) : S.E.X S.i ⟶ S.Y := letI := S.p; S.E.f S.i ≫ GrothendieckTopology.OneHypercover.glueMorphisms S.E S.f S.h
open Classical in
noncomputable abbrev JFSuHyGlCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuHyGlCpQInputOf C) : S.E.X S.i ⟶ S.Y := S.f S.i
end SubcanonicalHypercoverGluingComponents
section GrothendieckSievePresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrSiPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  R : ∀ X : C, Set (Sieve X)
  h : J.sieves = R
abbrev JFGrSiPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrSiPrQData C
open Classical in
noncomputable abbrev JFGrSiPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrSiPrQInputOf C) : Prop := GrothendieckTopology.copy S.J S.R S.h = S.J
end GrothendieckSievePresentations
section CoverMulticospanComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoMuCpCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  P : Bᵒᵖ ⥤ D
  F : D ⥤ C
  X : B
  J : GrothendieckTopology B
  R : J.Cover X
  i : R.Arrow
abbrev JFCoMuCpCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoMuCpCpQData C
open Classical in
noncomputable abbrev JFCoMuCpCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoMuCpCpQInputOf C) : Prop := letI := S.b; letI := S.d; (GrothendieckTopology.Cover.multicospanComp S.F S.P S.R).hom.app (.left S.i) = 𝟙 _
end CoverMulticospanComparisonComponents
section SheafPointCompositeMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShPtCoMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  [b : Leanify.Types.SmallCategory B]
  J : GrothendieckTopology B
  [c : HasColimitsOfSize.{0,0} C]
  X : J.Point.{0}
  Y : J.Point.{0}
  Z : J.Point.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFShPtCoMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShPtCoMaQData C
open Classical in
noncomputable abbrev JFShPtCoMaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPtCoMaQInputOf C) : Prop := letI := S.b; letI := S.c; GrothendieckTopology.Point.Hom.sheafFiber (S.f ≫ S.g) (A := C) = S.g.sheafFiber ≫ S.f.sheafFiber
end SheafPointCompositeMaps
section SheafCongruenceCounits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCgCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology B
  K : GrothendieckTopology D
  e : B ≌ D
  [h : e.inverse.IsDenseSubsite K J]
  P : Sheaf K C
abbrev JFShCgCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCgCoQData C
open Classical in
noncomputable abbrev JFShCgCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCgCoQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.h; ((Equivalence.sheafCongr.counitIso S.J S.K S.e C).hom.app S.P).hom = (Functor.isoWhiskerRight S.e.op.counitIso S.P.obj).hom
end SheafCongruenceCounits
section ConstructedSheafPullbackValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoShPuVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology B
  K : GrothendieckTopology D
  G : B ⥤ D
  [h : ∀ F : Bᵒᵖ ⥤ C, G.op.HasLeftKanExtension F]
  [w : HasWeakSheafify K C]
  P : Sheaf J C
abbrev JFCoShPuVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoShPuVaQData C
open Classical in
noncomputable abbrev JFCoShPuVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoShPuVaQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.h; letI := S.w; (Functor.sheafPullbackConstruction.sheafPullback S.G C S.J S.K).obj S.P = (presheafToSheaf S.K C).obj (S.G.op.lan.obj S.P.obj)
end ConstructedSheafPullbackValues
section ContinuousPushforwardSheafificationUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPuShUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology B
  K : GrothendieckTopology D
  G : B ⥤ D
  [c : G.IsContinuous J K]
  [e : G.IsCocontinuous J K]
  [h : ∀ F : Bᵒᵖ ⥤ C, G.op.HasPointwiseRightKanExtension F]
  [u : HasWeakSheafify J C]
  [v : HasWeakSheafify K C]
  P : Dᵒᵖ ⥤ C
abbrev JFCoPuShUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPuShUnQData C
open Classical in
noncomputable abbrev JFCoPuShUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPuShUnQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.c; letI := S.e; letI := S.h; letI := S.u; letI := S.v; toSheafify S.J (S.G.op ⋙ S.P) ≫ ((Functor.pushforwardContinuousSheafificationCompatibility S.G C S.J S.K).hom.app S.P).hom = Functor.whiskerLeft _ (toSheafify S.K S.P)
end ContinuousPushforwardSheafificationUnits
section GrothendieckInclusionTransformationBases
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrInTrBaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : C
  Y : C
  f : X ⟶ Y
  x : F.obj X
abbrev JFGrInTrBaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrInTrBaQData C
open Classical in
noncomputable abbrev JFGrInTrBaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrInTrBaQInputOf C) : S.X ⟶ S.Y := ((Grothendieck.ιNatTrans (F := S.F) S.f).app S.x).base
open Classical in
noncomputable abbrev JFGrInTrBaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrInTrBaQInputOf C) : S.X ⟶ S.Y := S.f
end GrothendieckInclusionTransformationBases
section GrothendieckFiberFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrFiFnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  [b : Leanify.Types.SmallCategory B]
  F : B ⥤ Cat.{0,0}
  P : ∀ X, F.obj X ⥤ C
  h : ∀ {X Y : B} (f : X ⟶ Y), P X ⟶ (F.map f).toFunctor ⋙ P Y
  i : ∀ X, h (𝟙 X) = eqToHom (by rw [F.map_id]; rfl)
  c : ∀ X Y Z (f : X ⟶ Y) (g : Y ⟶ Z), h (f ≫ g) = h f ≫ Functor.whiskerLeft (F.map f).toFunctor (h g) ≫ eqToHom (by rw [F.map_comp]; rfl)
  U : Grothendieck F
abbrev JFGrFiFnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrFiFnVaQData C
open Classical in
noncomputable abbrev JFGrFiFnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrFiFnVaQInputOf C) : Prop := letI := S.b; (Grothendieck.functorFrom (F := S.F) S.P S.h S.i S.c).obj S.U = (S.P S.U.base).obj S.U.fiber
end GrothendieckFiberFunctorValues
section ComonadicComparisonEqualizerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmCpEqMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  X : C
  A : a.toComonad.Coalgebra
  [e : HasEqualizer (G.map A.a) (a.unit.app (G.obj A.A))]
  f : (Comonad.comparison a).obj X ⟶ A
abbrev JFCmCpEqMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmCpEqMaQData C
open Classical in
noncomputable abbrev JFCmCpEqMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCpEqMaQInputOf C) : S.X ⟶ (letI := S.d; S.G.obj S.A.A) := letI := S.d; letI := S.e; Comonad.ComonadicityInternal.comparisonRightAdjointHomEquiv S.a S.A S.X S.f ≫ equalizer.ι (S.G.map S.A.a) (S.a.unit.app (S.G.obj S.A.A))
open Classical in
noncomputable abbrev JFCmCpEqMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCpEqMaQInputOf C) : S.X ⟶ (letI := S.d; S.G.obj S.A.A) := letI := S.d; S.a.homEquiv S.X S.A.A S.f.f
end ComonadicComparisonEqualizerMaps
section BicategoricalComonadRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCmRcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  t : X ⟶ X
  [h : Bicategory.Comonad t]
abbrev JFBiCmRcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiCmRcQData C
open Classical in
noncomputable abbrev JFBiCmRcQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiCmRcQInputOf C) : Prop := letI := S.h; (Bicategory.OplaxTrans.ComonadBicat.mkOfComonad S.t).hom = S.t
end BicategoricalComonadRecovery
section RightWhiskeredEnrichedTransformations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiWhEnTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  B : Type
  D : Type
  E : Type
  [b : EnrichedCategory C B]
  [d : EnrichedCategory C D]
  [e : EnrichedCategory C E]
  F : EnrichedFunctor C B D
  G : EnrichedFunctor C B D
  a : F ⟶ G
  H : EnrichedFunctor C D E
abbrev JFRiWhEnTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiWhEnTrQData C
open Classical in
noncomputable abbrev JFRiWhEnTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiWhEnTrQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; letI := S.e; (EnrichedCat.whiskerRight S.a S.H).out = (S.F.forgetComp S.H).hom ≫ Functor.whiskerRight S.a.out S.H.forget ≫ (S.G.forgetComp S.H).inv
end RightWhiskeredEnrichedTransformations
section ReverseProfunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRePrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
  Z : D
  g : F.obj Y ⟶ Z
abbrev JFRePrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRePrVaQData C
open Classical in
noncomputable abbrev JFRePrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRePrVaQInputOf C) : Prop := letI := S.d; ((Functor.toProfunctorRev S.F).obj S.Z).map S.f.op S.g = S.F.map S.f ≫ S.g
end ReverseProfunctorValues
section FunctorProductElements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnPrElQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  X : C
  x : F.obj X
  y : G.obj X
abbrev JFFnPrElQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnPrElQData C
open Classical in
noncomputable abbrev JFFnPrElQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPrElQInputOf C) : Prop := (Limits.prod.fst (X := S.F) (Y := S.G)).app S.X (FunctorToTypes.prodMk (F := S.F) (G := S.G) S.x S.y) = S.x
end FunctorProductElements
section SmallFunctorTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmFnTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type 1
  G : C ⥤ Type 1
  [u : FunctorToTypes.Small.{0} F]
  [v : FunctorToTypes.Small.{0} G]
  a : F ⟶ G
  X : C
  x : F.obj X
abbrev JFSmFnTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmFnTrVaQData C
open Classical in
noncomputable abbrev JFSmFnTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmFnTrVaQInputOf C) : Prop := letI := S.u; letI := S.v; (FunctorToTypes.shrinkMap.{0} S.a).app S.X (equivShrink.{0} _ S.x) = equivShrink.{0} _ (S.a.app S.X S.x)
end SmallFunctorTransformationValues
section ElementsOverFiberValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFElOvFiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  x : F.obj X
  u : Over X
  y : (FunctorToTypes.fromOverFunctor F x).obj u
abbrev JFElOvFiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFElOvFiVaQData C
open Classical in
noncomputable abbrev JFElOvFiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElOvFiVaQInputOf C) : Prop := let y : (FunctorToTypes.fromOverFunctor S.F S.x).obj S.u := S.y; S.F.map S.u.hom y.val = S.x
end ElementsOverFiberValues
section FreeBicategoryVerticalComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrBiVeCpQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : FreeBicategory C
  Y : FreeBicategory C
  f : X ⟶ Y
  g : X ⟶ Y
  h : X ⟶ Y
  a : FreeBicategory.Hom₂ f g
  b : FreeBicategory.Hom₂ g h
abbrev JFFrBiVeCpQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiVeCpQData C
open Classical in
noncomputable abbrev JFFrBiVeCpQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiVeCpQInputOf C) : Prop := FreeBicategory.Hom₂.mk (.vcomp S.a S.b) = FreeBicategory.Hom₂.mk S.a ≫ FreeBicategory.Hom₂.mk S.b
end FreeBicategoryVerticalComposites
section InducedCategoryCarrierMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCaCaMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  F : D → C
  X : D
  Y : D
  i : F X ≅ F Y
abbrev JFInCaCaMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCaCaMaQData C
open Classical in
noncomputable abbrev JFInCaCaMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCaCaMaQInputOf C) : S.F S.X ⟶ S.F S.Y := (InducedCategory.isoMk (X := (S.X : InducedCategory C S.F)) (Y := (S.Y : InducedCategory C S.F)) S.i).hom.hom
open Classical in
noncomputable abbrev JFInCaCaMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCaCaMaQInputOf C) : S.F S.X ⟶ S.F S.Y := S.i.hom
end InducedCategoryCarrierMaps
section InducedCategoryIsoFunctorArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCaIsFnArQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  e : D ≃ C
  X : InducedCategory C e
  Y : InducedCategory C e
  f : X ⟶ Y
abbrev JFInCaIsFnArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCaIsFnArQData C
open Classical in
noncomputable abbrev JFInCaIsFnArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCaIsFnArQInputOf C) : S.e S.X ⟶ S.e S.Y := (InducedCategory.isoCat S.e).functor.map S.f
open Classical in
noncomputable abbrev JFInCaIsFnArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCaIsFnArQInputOf C) : S.e S.X ⟶ S.e S.Y := S.f.hom
end InducedCategoryIsoFunctorArrows
section IsomorphismTransportComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIsTrCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  A : C
  B : C
  i : X ≅ Y
  f : X ≅ A
  g : Y ≅ B
abbrev JFIsTrCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIsTrCoCpQData C
open Classical in
noncomputable abbrev JFIsTrCoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIsTrCoCpQInputOf C) : S.A ⟶ S.B := (Iso.isoCongr S.f S.g S.i).hom
open Classical in
noncomputable abbrev JFIsTrCoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIsTrCoCpQInputOf C) : S.A ⟶ S.B := S.f.inv ≫ S.i.hom ≫ S.g.hom
end IsomorphismTransportComponents
section TransportedHomSetMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrHoSeMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  A : C
  B : C
  i : X ⟶ Y
  f : X ≅ A
  g : Y ≅ B
abbrev JFTrHoSeMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrHoSeMaQData C
open Classical in
noncomputable abbrev JFTrHoSeMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrHoSeMaQInputOf C) : S.A ⟶ S.B := Iso.homFromEquiv S.f (Iso.homToEquiv S.g S.i)
open Classical in
noncomputable abbrev JFTrHoSeMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrHoSeMaQInputOf C) : S.A ⟶ S.B := Iso.homToEquiv S.g (Iso.homFromEquiv S.f S.i)
end TransportedHomSetMaps
section InjectiveExtensionComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInExCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  J : C
  [h : Injective J]
  f : X ⟶ Y
  [m : Mono f]
  g : X ⟶ J
abbrev JFInExCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInExCoQData C
open Classical in
noncomputable abbrev JFInExCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInExCoQInputOf C) : S.X ⟶ S.J := letI := S.h; letI := S.m; S.f ≫ Injective.factorThru S.g S.f
open Classical in
noncomputable abbrev JFInExCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInExCoQInputOf C) : S.X ⟶ S.J := S.g
end InjectiveExtensionComposites
section InjectiveSyzygyComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInSyCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  [h : EnoughInjectives C]
  X : C
  Y : C
  f : X ⟶ Y
  [c : HasCokernel f]
abbrev JFInSyCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInSyCoQData C
open Classical in
noncomputable abbrev JFInSyCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSyCoQInputOf C) : S.X ⟶ (letI := S.z; letI := S.h; letI := S.c; Injective.syzygies S.f) := letI := S.z; letI := S.h; letI := S.c; S.f ≫ Injective.d S.f
open Classical in
noncomputable abbrev JFInSyCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSyCoQInputOf C) : S.X ⟶ (letI := S.z; letI := S.h; letI := S.c; Injective.syzygies S.f) := letI := S.z; letI := S.h; letI := S.c; 0
end InjectiveSyzygyComposites
section TrivialInjectiveResolutionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrInReUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroObject C]
  [h : HasZeroMorphisms C]
  X : C
  [i : Injective X]
abbrev JFTrInReUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrInReUnQData C
open Classical in
noncomputable abbrev JFTrInReUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrInReUnQInputOf C) : Prop := letI := S.z; letI := S.h; letI := S.i; (InjectiveResolution.self S.X).ι = 𝟙 _
end TrivialInjectiveResolutionUnits
section InjectiveResolutionFirstHomotopyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInReFiHoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  I : InjectiveResolution X
  J : InjectiveResolution Y
  f : I.cocomplex ⟶ J.cocomplex
  h : I.ι ≫ f = 0
abbrev JFInReFiHoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInReFiHoCpQData C
open Classical in
noncomputable abbrev JFInReFiHoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInReFiHoCpQInputOf C) : (letI := S.a; S.I.cocomplex.X 1) ⟶ (letI := S.a; S.J.cocomplex.X 1) := letI := S.a; S.I.cocomplex.d 1 2 ≫ InjectiveResolution.descHomotopyZeroOne (I := S.I) (J := S.J) S.f S.h
open Classical in
noncomputable abbrev JFInReFiHoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInReFiHoCpQInputOf C) : (letI := S.a; S.I.cocomplex.X 1) ⟶ (letI := S.a; S.J.cocomplex.X 1) := letI := S.a; S.f.f 1 - InjectiveResolution.descHomotopyZeroZero (I := S.I) (J := S.J) S.f S.h ≫ S.J.cocomplex.d 0 1
end InjectiveResolutionFirstHomotopyComponents
section InjectiveResolutionSuccessorHomotopyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInReSuHoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  I : InjectiveResolution X
  J : InjectiveResolution Y
  f : I.cocomplex ⟶ J.cocomplex
  n : ℕ
  g : I.cocomplex.X (n+1) ⟶ J.cocomplex.X n
  k : I.cocomplex.X (n+2) ⟶ J.cocomplex.X (n+1)
  h : f.f (n+1) = I.cocomplex.d (n+1) (n+2) ≫ k + g ≫ J.cocomplex.d n (n+1)
abbrev JFInReSuHoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInReSuHoCpQData C
open Classical in
noncomputable abbrev JFInReSuHoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInReSuHoCpQInputOf C) : (letI := S.a; S.I.cocomplex.X (S.n+2)) ⟶ (letI := S.a; S.J.cocomplex.X (S.n+2)) := letI := S.a; S.I.cocomplex.d (S.n+2) (S.n+3) ≫ InjectiveResolution.descHomotopyZeroSucc (I := S.I) (J := S.J) S.f S.n S.g S.k S.h
open Classical in
noncomputable abbrev JFInReSuHoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInReSuHoCpQInputOf C) : (letI := S.a; S.I.cocomplex.X (S.n+2)) ⟶ (letI := S.a; S.J.cocomplex.X (S.n+2)) := letI := S.a; S.f.f (S.n+2) - S.k ≫ S.J.cocomplex.d (S.n+1) (S.n+2)
end InjectiveResolutionSuccessorHomotopyComponents
section IteratedKaroubiUnitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFItKaUnNaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Idempotents.Karoubi C
  Y : Idempotents.Karoubi C
  f : X ⟶ Y
abbrev JFItKaUnNaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItKaUnNaQData C
open Classical in
noncomputable abbrev JFItKaUnNaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItKaUnNaQInputOf C) : Prop := let u := Idempotents.KaroubiKaroubi.unitIso C; S.f ≫ u.hom.app S.Y = u.hom.app S.X ≫ (Idempotents.toKaroubi _ ⋙ Idempotents.KaroubiKaroubi.inverse C).map S.f
end IteratedKaroubiUnitNaturality
section IteratedKaroubiCounitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFItKaCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Idempotents.Karoubi (Idempotents.Karoubi C)
abbrev JFItKaCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItKaCoCpQData C
open Classical in
noncomputable abbrev JFItKaCoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItKaCoCpQInputOf C) : S.X.X.X ⟶ S.X.X.X := ((Idempotents.KaroubiKaroubi.counitIso C).hom.app S.X).f.f
open Classical in
noncomputable abbrev JFItKaCoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItKaCoCpQInputOf C) : S.X.X.X ⟶ S.X.X.X := S.X.p.f
end IteratedKaroubiCounitComponents
section KaroubiExtensionRestrictionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaReCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ Idempotents.Karoubi C
  X : D
abbrev JFKaReCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaReCpQData C
open Classical in
noncomputable abbrev JFKaReCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaReCpQInputOf C) : (letI := S.d; (S.F.obj S.X).X) ⟶ (letI := S.d; (S.F.obj S.X).X) := letI := S.d; (((Idempotents.functorExtension₁CompWhiskeringLeftToKaroubiIso S.D C).hom.app S.F).app S.X).f
open Classical in
noncomputable abbrev JFKaReCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaReCpQInputOf C) : (letI := S.d; (S.F.obj S.X).X) ⟶ (letI := S.d; (S.F.obj S.X).X) := letI := S.d; (S.F.obj S.X).p
end KaroubiExtensionRestrictionComponents
section KaroubiExtensionCounitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Idempotents.Karoubi D ⥤ Idempotents.Karoubi C
  X : Idempotents.Karoubi D
abbrev JFKaCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaCoCpQData C
open Classical in
noncomputable abbrev JFKaCoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaCoCpQInputOf C) : (letI := S.d; (S.F.obj ((Idempotents.toKaroubi S.D).obj S.X.X)).X) ⟶ (letI := S.d; (S.F.obj S.X).X) := letI := S.d; (((Idempotents.KaroubiUniversal₁.counitIso S.D C).hom.app S.F).app S.X).f
open Classical in
noncomputable abbrev JFKaCoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaCoCpQInputOf C) : (letI := S.d; (S.F.obj ((Idempotents.toKaroubi S.D).obj S.X.X)).X) ⟶ (letI := S.d; (S.F.obj S.X).X) := letI := S.d; (S.F.map (Idempotents.Karoubi.decompId_p S.X)).f
end KaroubiExtensionCounitComponents
section RightDerivedComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiDeCpVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  W : MorphismProperty B
  [l : L.IsLocalization W]
  F : B ⥤ C
  G : B ⥤ C
  R : D ⥤ C
  T : D ⥤ C
  u : F ⟶ L ⋙ R
  v : G ⟶ L ⋙ T
  [r : R.IsRightDerivedFunctor u W]
  [t : T.IsRightDerivedFunctor v W]
  i : F ≅ G
  X : B
abbrev JFRiDeCpVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiDeCpVaQData C
open Classical in
noncomputable abbrev JFRiDeCpVaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiDeCpVaQInputOf C) : (letI := S.b; letI := S.d; letI := S.l; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; letI := S.l; S.T.obj (S.L.obj S.X)) := letI := S.b; letI := S.d; letI := S.l; letI := S.r; letI := S.t; S.u.app S.X ≫ (Functor.rightDerivedNatIso S.R S.T S.u S.v S.W S.i).hom.app (S.L.obj S.X)
open Classical in
noncomputable abbrev JFRiDeCpVaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiDeCpVaQInputOf C) : (letI := S.b; letI := S.d; letI := S.l; S.F.obj S.X) ⟶ (letI := S.b; letI := S.d; letI := S.l; S.T.obj (S.L.obj S.X)) := letI := S.b; letI := S.d; letI := S.l; S.i.hom.app S.X ≫ S.v.app S.X
end RightDerivedComparisonValues
section TotalLeftDerivedCounitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFToLeDeCoNaQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  D : Type
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  L : B ⥤ D
  W : MorphismProperty B
  [l : L.IsLocalization W]
  F : B ⥤ C
  [h : F.HasLeftDerivedFunctor W]
  X : B
  Y : B
  g : X ⟶ Y
abbrev JFToLeDeCoNaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFToLeDeCoNaQData C
open Classical in
noncomputable abbrev JFToLeDeCoNaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFToLeDeCoNaQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.l; letI := S.h; let a := S.F.totalLeftDerivedCounit S.L S.W; (Functor.totalLeftDerived S.F S.L S.W).map (S.L.map S.g) ≫ a.app S.Y = a.app S.X ≫ S.F.map S.g
end TotalLeftDerivedCounitNaturality
section GradedTrifunctorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrTrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  D : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  F : A ⥤ B ⥤ D ⥤ C
  G : A ⥤ B ⥤ D ⥤ C
  f : F ⟶ G
  I : Type
  J : Type
  K : Type
  X : GradedObject I A
  Y : GradedObject J B
  Z : GradedObject K D
  i : I
  j : J
  k : K
abbrev JFGrTrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrTrCpQData C
open Classical in
noncomputable abbrev JFGrTrCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrTrCpQInputOf C) : (letI := S.a; letI := S.b; letI := S.d; ((S.F.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k)) ⟶ (letI := S.a; letI := S.b; letI := S.d; ((S.G.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k)) := letI := S.a; letI := S.b; letI := S.d; (((GradedObject.mapTrifunctorMapNatTrans S.f S.I S.J S.K).app S.X).app S.Y).app S.Z (S.i, S.j, S.k)
open Classical in
noncomputable abbrev JFGrTrCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrTrCpQInputOf C) : (letI := S.a; letI := S.b; letI := S.d; ((S.F.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k)) ⟶ (letI := S.a; letI := S.b; letI := S.d; ((S.G.obj (S.X S.i)).obj (S.Y S.j)).obj (S.Z S.k)) := letI := S.a; letI := S.b; letI := S.d; ((S.f.app (S.X S.i)).app (S.Y S.j)).app (S.Z S.k)
end GradedTrifunctorComponents
section FourfoldGradedTensorInclusions
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory GradedObject.Monoidal
structure JFFoGrTeInQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  I : Type
  [a : AddMonoid I]
  X : GradedObject I C
  Y : GradedObject I C
  Z : GradedObject I C
  W : GradedObject I C
  [p : GradedObject.HasTensor Z W]
  [q : GradedObject.HasTensor Y (tensorObj Z W)]
  [r : GradedObject.HasTensor X (tensorObj Y (tensorObj Z W))]
  i : I
  j : I
  k : I
  l : I
  n : I
  h : i + j + k + l = n
abbrev JFFoGrTeInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoGrTeInQData C
open Classical in
noncomputable abbrev JFFoGrTeInQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoGrTeInQInputOf C) : (letI := S.m; letI := S.a; letI := S.p; letI := S.q; letI := S.r; S.X S.i ⊗ S.Y S.j ⊗ S.Z S.k ⊗ S.W S.l) ⟶ (letI := S.m; letI := S.a; letI := S.p; letI := S.q; letI := S.r; tensorObj S.X (tensorObj S.Y (tensorObj S.Z S.W)) S.n) := letI := S.m; letI := S.a; letI := S.p; letI := S.q; letI := S.r; ιTensorObj₄ S.X S.Y S.Z S.W S.i S.j S.k S.l S.n S.h
open Classical in
noncomputable abbrev JFFoGrTeInQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoGrTeInQInputOf C) : (letI := S.m; letI := S.a; letI := S.p; letI := S.q; letI := S.r; S.X S.i ⊗ S.Y S.j ⊗ S.Z S.k ⊗ S.W S.l) ⟶ (letI := S.m; letI := S.a; letI := S.p; letI := S.q; letI := S.r; tensorObj S.X (tensorObj S.Y (tensorObj S.Z S.W)) S.n) := letI := S.m; letI := S.a; letI := S.p; letI := S.q; letI := S.r; (S.X S.i ◁ ιTensorObj₃ S.Y S.Z S.W S.j S.k S.l _ rfl) ≫ ιTensorObj S.X (tensorObj S.Y (tensorObj S.Z S.W)) S.i (S.j + S.k + S.l) S.n (by rw [← S.h, ← add_assoc, ← add_assoc])
end FourfoldGradedTensorInclusions
section BinaryBiconeForkLegs
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFBiBiFoQFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFDPrBiOf C) : S.2.1 ⟶ S.2.2.pt := S.2.2.fstKernelFork.ι
open Classical in
noncomputable abbrev JFBiBiFoQSecondOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFDPrBiOf C) : S.1 ⟶ S.2.2.pt := S.2.2.sndKernelFork.ι
open Classical in
noncomputable abbrev JFBiBiFoQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFDPrBiOf C) : S.2.2.pt ⟶ S.2.1 := S.2.2.inlCokernelCofork.π
open Classical in
noncomputable abbrev JFBiBiFoQRightOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] (S : JFDPrBiOf C) : S.2.2.pt ⟶ S.1 := S.2.2.inrCokernelCofork.π
end BinaryBiconeForkLegs
section IndexedBiconeBilimitTransfers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIxBcBlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  X : C
  Y : C
  B : BinaryBicone X Y
  h : B.IsBilimit
abbrev JFIxBcBlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIxBcBlQData C
open Classical in
noncomputable abbrev JFIxBcBlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIxBcBlQInputOf C) : Prop := letI := S.z; let t : S.B.toBicone.IsBilimit := S.B.toBiconeIsBilimit.symm S.h; t.isLimit = S.B.toBiconeIsLimit.symm S.h.isLimit ∧ t.isColimit = S.B.toBiconeIsColimit.symm S.h.isColimit
end IndexedBiconeBilimitTransfers
section BinaryBiconeBilimitTransfers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiBcBlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  X : C
  Y : C
  B : Bicone (pairFunction X Y)
  h : B.IsBilimit
abbrev JFBiBcBlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiBcBlQData C
open Classical in
noncomputable abbrev JFBiBcBlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiBcBlQInputOf C) : Prop := letI := S.z; let t : S.B.toBinaryBicone.IsBilimit := S.B.toBinaryBiconeIsBilimit.symm S.h; t.isLimit = S.B.toBinaryBiconeIsLimit.symm S.h.isLimit ∧ t.isColimit = S.B.toBinaryBiconeIsColimit.symm S.h.isColimit
end BinaryBiconeBilimitTransfers
section GroupoidIsomorphismRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrIsRecQData (C : Type) where
  [g : Groupoid.{0} C]
  X : C
  Y : C
  e : X ≅ Y
abbrev JFGrIsRecQInputOf (C : Type) := JFGrIsRecQData C
open Classical in
noncomputable abbrev JFGrIsRecQLawOf {C : Type} (S : JFGrIsRecQInputOf C) : Prop := letI := S.g; (Groupoid.isoEquivHom S.X S.Y).symm S.e.hom = S.e
end GroupoidIsomorphismRecovery
section LaxLaxFunctorVerticalCompositions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxVrtQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  H : LaxFunctor C D
  u : Lax.LaxTrans F G
  v : Lax.LaxTrans G H
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLxVrtQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxVrtQData C
open Classical in
noncomputable abbrev JFLxVrtQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxVrtQInputOf C) : Prop := letI := S.d; (Lax.LaxTrans.vComp S.u S.v).app S.X = S.u.vCompApp S.v S.X ∧ (Lax.LaxTrans.vComp S.u S.v).naturality S.f = S.u.vCompNaturality S.v S.f
end LaxLaxFunctorVerticalCompositions
section OplaxLaxFunctorVerticalCompositions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOlxVrtQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  H : LaxFunctor C D
  u : Lax.OplaxTrans F G
  v : Lax.OplaxTrans G H
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFOlxVrtQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOlxVrtQData C
open Classical in
noncomputable abbrev JFOlxVrtQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOlxVrtQInputOf C) : Prop := letI := S.d; (Lax.OplaxTrans.vComp S.u S.v).app S.X = S.u.vCompApp S.v S.X ∧ (Lax.OplaxTrans.vComp S.u S.v).naturality S.f = S.u.vCompNaturality S.v S.f
end OplaxLaxFunctorVerticalCompositions
section StrongLaxFunctorVerticalCompositions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStVrtQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  G : LaxFunctor C D
  H : LaxFunctor C D
  u : Lax.StrongTrans F G
  v : Lax.StrongTrans G H
  X : C
abbrev JFStVrtQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStVrtQData C
open Classical in
noncomputable abbrev JFStVrtQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStVrtQInputOf C) : Prop := letI := S.d; (Lax.StrongTrans.vComp S.u S.v).app S.X = S.u.app S.X ≫ S.v.app S.X
end StrongLaxFunctorVerticalCompositions
section LaxFunctorCompositeIdentityMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLaFuCoIdQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLaFuCoIdQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLaFuCoIdQData C
open Classical in
noncomputable abbrev JFLaFuCoIdQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLaFuCoIdQInputOf C) : Prop := letI := S.d; (LaxFunctor.comp (LaxFunctor.id C) S.F).map S.f = S.F.map S.f
end LaxFunctorCompositeIdentityMaps
section LeftExactFunctorWhiskeredMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  F : A ⥤ B
  G : B ⥤ C
  [l : PreservesFiniteLimits F]
  [m : PreservesFiniteLimits G]
  X : A
  Y : A
  f : X ⟶ Y
abbrev JFLeExWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeExWhQData C
open Classical in
noncomputable abbrev JFLeExWhQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeExWhQInputOf C) : (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.Y)) := letI := S.a; letI := S.b; letI := S.l; letI := S.m; (((LeftExactFunctor.whiskeringLeft S.A S.B C).obj (LeftExactFunctor.of S.F)).obj (LeftExactFunctor.of S.G)).obj.map S.f
open Classical in
noncomputable abbrev JFLeExWhQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeExWhQInputOf C) : (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.Y)) := letI := S.a; letI := S.b; S.G.map (S.F.map S.f)
end LeftExactFunctorWhiskeredMaps
section RightExactFunctorWhiskeredMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiExWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  F : A ⥤ B
  G : B ⥤ C
  [r : PreservesFiniteColimits F]
  [n : PreservesFiniteColimits G]
  X : A
  Y : A
  f : X ⟶ Y
abbrev JFRiExWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiExWhQData C
open Classical in
noncomputable abbrev JFRiExWhQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiExWhQInputOf C) : (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.Y)) := letI := S.a; letI := S.b; letI := S.r; letI := S.n; (((RightExactFunctor.whiskeringLeft S.A S.B C).obj (RightExactFunctor.of S.F)).obj (RightExactFunctor.of S.G)).obj.map S.f
open Classical in
noncomputable abbrev JFRiExWhQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiExWhQInputOf C) : (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.Y)) := letI := S.a; letI := S.b; letI := S.r; letI := S.n; (((RightExactFunctor.whiskeringRight S.A S.B C).obj (RightExactFunctor.of S.G)).obj (RightExactFunctor.of S.F)).obj.map S.f
end RightExactFunctorWhiskeredMaps
section ExactFunctorWhiskeredMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExFnWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  F : A ⥤ B
  G : B ⥤ C
  [l : PreservesFiniteLimits F]
  [m : PreservesFiniteLimits G]
  [r : PreservesFiniteColimits F]
  [n : PreservesFiniteColimits G]
  X : A
  Y : A
  f : X ⟶ Y
abbrev JFExFnWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExFnWhQData C
open Classical in
noncomputable abbrev JFExFnWhQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExFnWhQInputOf C) : (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.Y)) := letI := S.a; letI := S.b; letI := S.l; letI := S.m; letI := S.r; letI := S.n; (((ExactFunctor.whiskeringLeft S.A S.B C).obj (ExactFunctor.of S.F)).obj (ExactFunctor.of S.G)).obj.map S.f
open Classical in
noncomputable abbrev JFExFnWhQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExFnWhQInputOf C) : (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj (S.F.obj S.Y)) := letI := S.a; letI := S.b; letI := S.l; letI := S.m; letI := S.r; letI := S.n; (((ExactFunctor.whiskeringRight S.A S.B C).obj (ExactFunctor.of S.G)).obj (ExactFunctor.of S.F)).obj.map S.f
end ExactFunctorWhiskeredMaps
section InducedShiftZeroComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInShZoQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  G : Type
  [g : AddMonoid G]
  [h : HasShift A G]
  F : A ⥤ C
  s : G → C ⥤ C
  e : ∀ i, F ⋙ s i ≅ shiftFunctor A i ⋙ F
  [o : ((Functor.whiskeringLeft A C C).obj F).Full]
  [p : ((Functor.whiskeringLeft A C C).obj F).Faithful]
  X : A
abbrev JFInShZoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInShZoQData C
open Classical in
noncomputable abbrev JFInShZoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInShZoQInputOf C) : (letI := S.a; letI := S.g; (S.s 0).obj (S.F.obj S.X)) ⟶ (letI := S.a; S.F.obj S.X) := letI := S.a; letI := S.g; letI := S.h; letI := S.o; letI := S.p; (HasShift.Induced.zero S.F S.s S.e).hom.app (S.F.obj S.X)
open Classical in
noncomputable abbrev JFInShZoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInShZoQInputOf C) : (letI := S.a; letI := S.g; (S.s 0).obj (S.F.obj S.X)) ⟶ (letI := S.a; S.F.obj S.X) := letI := S.a; letI := S.g; letI := S.h; letI := S.o; letI := S.p; (S.e 0).hom.app S.X ≫ S.F.map ((shiftFunctorZero S.A S.G).hom.app S.X)
end InducedShiftZeroComponents
section InducedShiftAdditionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInShAdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  G : Type
  [g : AddMonoid G]
  [h : HasShift A G]
  F : A ⥤ C
  s : G → C ⥤ C
  e : ∀ i, F ⋙ s i ≅ shiftFunctor A i ⋙ F
  [o : ((Functor.whiskeringLeft A C C).obj F).Full]
  [p : ((Functor.whiskeringLeft A C C).obj F).Faithful]
  X : A
  x : G
  y : G
abbrev JFInShAdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInShAdQData C
open Classical in
noncomputable abbrev JFInShAdQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInShAdQInputOf C) : (letI := S.a; letI := S.g; (S.s (S.x + S.y)).obj (S.F.obj S.X)) ⟶ (letI := S.a; (S.s S.y).obj ((S.s S.x).obj (S.F.obj S.X))) := letI := S.a; letI := S.g; letI := S.h; letI := S.o; letI := S.p; (HasShift.Induced.add S.F S.s S.e S.x S.y).hom.app (S.F.obj S.X)
open Classical in
noncomputable abbrev JFInShAdQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInShAdQInputOf C) : (letI := S.a; letI := S.g; (S.s (S.x + S.y)).obj (S.F.obj S.X)) ⟶ (letI := S.a; (S.s S.y).obj ((S.s S.x).obj (S.F.obj S.X))) := letI := S.a; letI := S.g; letI := S.h; letI := S.o; letI := S.p; (S.e (S.x + S.y)).hom.app S.X ≫ S.F.map ((shiftFunctorAdd S.A S.x S.y).hom.app S.X) ≫ (S.e S.y).inv.app ((shiftFunctor S.A S.x).obj S.X) ≫ (S.s S.y).map ((S.e S.x).inv.app S.X)
end InducedShiftAdditionComponents

section
open MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported
structure JBRieszTestOf (X : Type) [TopologicalSpace X] [T2Space X] where
  [m : MeasurableSpace X]
  [b : BorelSpace X]
  [loc : LocallyCompactSpace X]
  L : C_c(X, ℝ) →ₚ[ℝ] ℝ
  f : C_c(X, ℝ)
  μ : Measure X
  [reg : μ.Regular]
variable {X : Type} [TopologicalSpace X] [T2Space X]
noncomputable abbrev JBRieszTestValueOf (z : JBRieszTestOf X) : ℝ :=
  let _ := z.m
  let _ := z.b
  let _ := z.loc
  ∫ x, z.f x ∂(RealRMK.rieszMeasure z.L)
noncomputable abbrev JBRieszTestBaseOf (z : JBRieszTestOf X) : ℝ :=
  z.L z.f
noncomputable abbrev JBRieszTestRegularOf (z : JBRieszTestOf X) : Prop :=
  let _ := z.m
  let _ := z.b
  let _ := z.loc
  (RealRMK.rieszMeasure z.L).Regular
noncomputable abbrev JBRieszTestRecoverOf (z : JBRieszTestOf X) : Prop :=
  let _ := z.m
  let _ := z.b
  let _ := z.loc
  integralPositiveLinearMap (RealRMK.rieszMeasure z.L) = z.L
noncomputable abbrev JBRieszTestMeasureOf (z : JBRieszTestOf X) : Prop :=
  let _ := z.m
  let _ := z.b
  let _ := z.loc
  let _ := z.reg
  RealRMK.rieszMeasure (integralPositiveLinearMap z.μ) = z.μ
noncomputable abbrev JBRieszTestInjectiveOf (z : JBRieszTestOf X) : Prop :=
  let _ := z.m
  let _ := z.b
  let _ := z.loc
  let _ := z.reg
  integralPositiveLinearMap z.μ = integralPositiveLinearMap (RealRMK.rieszMeasure z.L) ↔ z.μ = RealRMK.rieszMeasure z.L

end
section
open MeasureTheory
structure JBFoelnerMeanOf (X : Type) [MeasurableSpace X] where
  G : Type
  [hG : Group G]
  [act : MulAction G X]
  A : Type
  [hA : AddGroup A]
  [trans : AddAction A X]
  I : Type
  u : Ultrafilter I
  μ : Measure X
  F : I → Set X
  finite : ∀ i, μ (F i) ≠ ⊤
  positive : ∀ i, μ (F i) ≠ 0
  mul : IsFoelner G μ u F
  add : IsAddFoelner A μ u F
  s : Set X
  t : Set X
  ht : MeasurableSet t
  disj : Disjoint s t
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBFoelnerMeanValueOf (z : JBFoelnerMeanOf X) : ENNReal :=
  IsFoelner.mean z.μ z.u z.F z.s
noncomputable abbrev JBFoelnerMeanBaseOf (z : JBFoelnerMeanOf X) : ENNReal :=
  IsAddFoelner.mean z.μ z.u z.F z.s
noncomputable abbrev JBFoelnerMeanMOf (z : JBFoelnerMeanOf X) : Prop :=
  IsFoelner.mean z.μ z.u z.F Set.univ = 1
noncomputable abbrev JBFoelnerMeanAOf (z : JBFoelnerMeanOf X) : Prop :=
  IsAddFoelner.mean z.μ z.u z.F Set.univ = 1
noncomputable abbrev JBFoelnerMeanMulOf (z : JBFoelnerMeanOf X) : Prop :=
  IsFoelner.mean z.μ z.u z.F (z.s ∪ z.t) = IsFoelner.mean z.μ z.u z.F z.s + IsFoelner.mean z.μ z.u z.F z.t
noncomputable abbrev JBFoelnerMeanAddOf (z : JBFoelnerMeanOf X) : Prop :=
  IsAddFoelner.mean z.μ z.u z.F (z.s ∪ z.t) = IsAddFoelner.mean z.μ z.u z.F z.s + IsAddFoelner.mean z.μ z.u z.F z.t

end
section
open MeasureTheory.Measure.haar TopologicalSpace
structure JBPrehaarDataOf (G : Type) [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G] where
  K : PositiveCompacts G
  V : OpenNhdsOf (0 : G)
  L : PositiveCompacts (Multiplicative G)
  U : OpenNhdsOf (1 : Multiplicative G)
variable {G : Type} [TopologicalSpace G] [AddCommGroup G] [IsTopologicalAddGroup G]
noncomputable abbrev JBPrehaarDataValueOf (z : JBPrehaarDataOf G) : ℝ :=
  addCHaar z.K z.K.toCompacts
noncomputable abbrev JBPrehaarDataBaseOf (z : JBPrehaarDataOf G) : ℝ :=
  chaar z.L z.L.toCompacts
noncomputable abbrev JBPrehaarDataAddOf (z : JBPrehaarDataOf G) : Prop :=
  addCHaar z.K ∈ clAddPrehaar z.K z.V
noncomputable abbrev JBPrehaarDataMulOf (z : JBPrehaarDataOf G) : Prop :=
  chaar z.L ∈ clPrehaar z.L z.U
noncomputable abbrev JBPrehaarDataLeftOf (z : JBPrehaarDataOf G) : Prop :=
  IsClosed (clAddPrehaar z.K z.V)
noncomputable abbrev JBPrehaarDataRightOf (z : JBPrehaarDataOf G) : Prop :=
  IsClosed (clPrehaar z.L z.U)

end
section
structure JBBorelCantorCodingOf (X : Type) [MeasurableSpace X] where
  [h : StandardBorelSpace X]
  large : ¬ Countable X
  x : X
  y : X
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBBorelCantorCodingValueOf (z : JBBorelCantorCodingOf X) : X :=
  let _ := z.h
  (PolishSpace.measurableEquivNatBoolOfNotCountable z.large).symm ((PolishSpace.measurableEquivNatBoolOfNotCountable z.large) z.x)
noncomputable abbrev JBBorelCantorCodingBaseOf (z : JBBorelCantorCodingOf X) : X :=
  z.x
noncomputable abbrev JBBorelCantorCodingForwardOf (z : JBBorelCantorCodingOf X) : Prop :=
  let _ := z.h
  Measurable (PolishSpace.measurableEquivNatBoolOfNotCountable z.large)
noncomputable abbrev JBBorelCantorCodingBackOf (z : JBBorelCantorCodingOf X) : Prop :=
  let _ := z.h
  Measurable (PolishSpace.measurableEquivNatBoolOfNotCountable z.large).symm
noncomputable abbrev JBBorelCantorCodingGeneratorOf (z : JBBorelCantorCodingOf X) : Prop :=
  let _ := z.h
  Measurable (MeasurableSpace.mapNatBool X)
noncomputable abbrev JBBorelCantorCodingSeparateOf (z : JBBorelCantorCodingOf X) : Prop :=
  let _ := z.h
  MeasurableSpace.mapNatBool X z.x = MeasurableSpace.mapNatBool X z.y ↔ z.x = z.y

end
section
open MeasureTheory
structure JBMeasureAssemblyOf (X : Type) [MeasurableSpace X] where
  m : ∀ s : Set X, MeasurableSet s → ENNReal
  zero : m ∅ MeasurableSet.empty = 0
  union : ∀ ⦃f : ℕ → Set X⦄ (h : ∀ i, MeasurableSet (f i)), Pairwise (fun i j ↦ Disjoint (f i) (f j)) →
    m (⋃ i, f i) (MeasurableSet.iUnion h) = ∑' i, m (f i) (h i)
  s : Set X
  hs : MeasurableSet s
  p : Finpartition s
  hp : ∀ i ∈ p.parts, MeasurableSet i
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBMeasureAssemblyValueOf (z : JBMeasureAssemblyOf X) : ENNReal :=
  (Measure.ofMeasurable z.m z.zero z.union) z.s
noncomputable abbrev JBMeasureAssemblyBaseOf (z : JBMeasureAssemblyOf X) : ENNReal :=
  z.m z.s z.hs
noncomputable abbrev JBMeasureAssemblyZeroOf (z : JBMeasureAssemblyOf X) : Prop :=
  (Measure.ofMeasurable z.m z.zero z.union) ∅ = 0
noncomputable abbrev JBMeasureAssemblyPartsOf (z : JBMeasureAssemblyOf X) : Prop :=
  ∀ i, ∀ h : i ∈ z.p.parts, (Measure.ofMeasurable z.m z.zero z.union) i = z.m i (z.hp i h)
noncomputable abbrev JBMeasureAssemblySupOf (z : JBMeasureAssemblyOf X) : Prop :=
  (z.p.toMeasurableSet z.hs z.hp).parts.sup id = (⟨z.s,z.hs⟩ : Subtype (@MeasurableSet X _))
noncomputable abbrev JBMeasureAssemblyDisjointOf (z : JBMeasureAssemblyOf X) : Prop :=
  (↑(z.p.toMeasurableSet z.hs z.hp).parts : Set (Subtype (@MeasurableSet X _))).PairwiseDisjoint id

end
section
open MeasureTheory
structure JBListedMeasureOf (X : Type) [MeasurableSpace X] where
  I : Type
  μ : I → Measure X
  [h : ∀ i, SigmaFinite (μ i)]
  l : List I
  a : I
  s : I → Set X
  hs : ∀ i, MeasurableSet (s i)
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBListedMeasureValueOf (z : JBListedMeasureOf X) : ENNReal :=
  (Measure.tprod (X := fun _ : z.I ↦ X) z.l z.μ) (Set.tprod z.l z.s)
noncomputable abbrev JBListedMeasureBaseOf (z : JBListedMeasureOf X) : ENNReal :=
  (z.l.map fun i ↦ z.μ i (z.s i)).prod
noncomputable abbrev JBListedMeasureSigmaOf (z : JBListedMeasureOf X) : Prop :=
  SigmaFinite (Measure.tprod (X := fun _ : z.I ↦ X) z.l z.μ)
noncomputable abbrev JBListedMeasureConsOf (z : JBListedMeasureOf X) : Prop :=
  Measure.tprod (X := fun _ : z.I ↦ X) (z.a :: z.l) z.μ = (z.μ z.a).prod (Measure.tprod (X := fun _ : z.I ↦ X) z.l z.μ)
noncomputable abbrev JBListedMeasureNilOf (z : JBListedMeasureOf X) : Prop :=
  Measure.tprod (X := fun _ : z.I ↦ X) [] z.μ = Measure.dirac PUnit.unit
noncomputable abbrev JBListedMeasureHeadOf (z : JBListedMeasureOf X) : Prop :=
  Measure.tprod (X := fun _ : z.I ↦ X) (z.a :: z.l) z.μ (Set.tprod (z.a :: z.l) z.s) = z.μ z.a (z.s z.a) * (z.l.map fun i ↦ z.μ i (z.s i)).prod

end
section
structure JBSatelliteChartOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  t : ℝ
  c : Besicovitch.SatelliteConfig E n t
  i : Fin (n+1)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSatelliteChartValueOf (z : JBSatelliteChartOf E) : E :=
  z.c.centerAndRescale.c z.i
noncomputable abbrev JBSatelliteChartBaseOf (z : JBSatelliteChartOf E) : E :=
  (z.c.r (Fin.last z.n))⁻¹ • (z.c.c z.i - z.c.c (Fin.last z.n))
noncomputable abbrev JBSatelliteChartOriginOf (z : JBSatelliteChartOf E) : Prop :=
  z.c.centerAndRescale.c (Fin.last z.n) = 0
noncomputable abbrev JBSatelliteChartUnitOf (z : JBSatelliteChartOf E) : Prop :=
  z.c.centerAndRescale.r (Fin.last z.n) = 1
noncomputable abbrev JBSatelliteChartRadiusOf (z : JBSatelliteChartOf E) : Prop :=
  z.c.centerAndRescale.r z.i = (z.c.r (Fin.last z.n))⁻¹ * z.c.r z.i
noncomputable abbrev JBSatelliteChartPositiveOf (z : JBSatelliteChartOf E) : Prop :=
  0 < z.c.centerAndRescale.r z.i

end
section
structure JBRightVariationOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] where
  f : ℝ → E
  h : BoundedVariationOn f Set.univ
  a : ℝ
  b : ℝ
  le : a ≤ b
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
noncomputable abbrev JBRightVariationValueOf (z : JBRightVariationOf E) : ℝ :=
  (z.h.stieltjesFunctionRightLim z.a) z.b
noncomputable abbrev JBRightVariationBaseOf (z : JBRightVariationOf E) : ℝ :=
  variationOnFromTo z.f.rightLim Set.univ z.a z.b
noncomputable abbrev JBRightVariationZeroOf (z : JBRightVariationOf E) : Prop :=
  (z.h.stieltjesFunctionRightLim z.a) z.a = 0
noncomputable abbrev JBRightVariationIncreasingOf (z : JBRightVariationOf E) : Prop :=
  (z.h.stieltjesFunctionRightLim z.a) z.a ≤ (z.h.stieltjesFunctionRightLim z.a) z.b
noncomputable abbrev JBRightVariationRightOf (z : JBRightVariationOf E) : Prop :=
  ContinuousWithinAt (z.h.stieltjesFunctionRightLim z.a) (Set.Ici z.b) z.b
noncomputable abbrev JBRightVariationMeasureOf (z : JBRightVariationOf E) : Prop :=
  (z.h.stieltjesFunctionRightLim z.a).measure (Set.Ioc z.a z.b) = ENNReal.ofReal ((z.h.stieltjesFunctionRightLim z.a) z.b - (z.h.stieltjesFunctionRightLim z.a) z.a)

end
section
open MeasureTheory
structure JBPositiveSimpleOf (X : Type) [MeasurableSpace X] where
  μ : Measure X
  f : Nonneg (Lp.simpleFunc ℝ 2 μ)
  g : Nonneg (Lp.simpleFunc ℝ 2 μ)
variable {X : Type} [MeasurableSpace X]
noncomputable abbrev JBPositiveSimpleValueOf (z : JBPositiveSimpleOf X) : ℝ :=
  ‖((Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ) z.f).val‖
noncomputable abbrev JBPositiveSimpleBaseOf (z : JBPositiveSimpleOf X) : ℝ :=
  ‖z.f.val‖
noncomputable abbrev JBPositiveSimplePosOf (z : JBPositiveSimpleOf X) : Prop :=
  0 ≤ ((Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ) z.f).val
noncomputable abbrev JBPositiveSimpleOrdOf (z : JBPositiveSimpleOf X) : Prop :=
  ((Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ) z.f).val ≤ ((Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ) z.g).val ↔ z.f.val ≤ z.g.val
noncomputable abbrev JBPositiveSimpleInjectiveOf (z : JBPositiveSimpleOf X) : Prop :=
  ((Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ) z.f).val = ((Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ) z.g).val ↔ z.f.val = z.g.val
noncomputable abbrev JBPositiveSimpleDenseOf (z : JBPositiveSimpleOf X) : Prop :=
  DenseRange (Lp.simpleFunc.coeSimpleFuncNonnegToLpNonneg 2 z.μ ℝ)

end
section
open MeasureTheory
structure JBGiryIntegralOf where
  x : ENNReal
  μ : Measure ENNReal
  ν : Measure (Measure ENNReal)
noncomputable abbrev JBGiryIntegralValueOf (z : JBGiryIntegralOf) : ENNReal :=
  MeasCat.Integral.a z.μ
noncomputable abbrev JBGiryIntegralBaseOf (z : JBGiryIntegralOf) : ENNReal :=
  ∫⁻ x, x ∂z.μ
noncomputable abbrev JBGiryIntegralUnitOf (z : JBGiryIntegralOf) : Prop :=
  MeasCat.Integral.a (Measure.dirac z.x) = z.x
noncomputable abbrev JBGiryIntegralJoinOf (z : JBGiryIntegralOf) : ENNReal :=
  MeasCat.Integral.a z.ν.join
noncomputable abbrev JBGiryIntegralIterOf (z : JBGiryIntegralOf) : ENNReal :=
  ∫⁻ μ, MeasCat.Integral.a μ ∂z.ν
noncomputable abbrev JBGiryIntegralConstOf (z : JBGiryIntegralOf) : Prop :=
  (∫⁻ μ, MeasCat.Integral.a μ ∂Measure.dirac z.μ) = MeasCat.Integral.a z.μ

end
section
structure JBSignedWordOf (G : Type) [Group G] where
  I : Type
  P : Group.Generators G I
  l : List (I × Bool)
  r : List (I × Bool)
  x : G
variable {G : Type} [Group G]
noncomputable abbrev JBSignedWordValueOf (z : JBSignedWordOf G) : G :=
  z.P.wordProd (z.l ++ z.r)
noncomputable abbrev JBSignedWordBaseOf (z : JBSignedWordOf G) : G :=
  z.P.wordProd z.l * z.P.wordProd z.r
noncomputable abbrev JBSignedWordInvOf (z : JBSignedWordOf G) : Prop :=
  z.P.wordProd (FreeGroup.invRev z.l) = (z.P.wordProd z.l)⁻¹
noncomputable abbrev JBSignedWordBoundOf (z : JBSignedWordOf G) : Prop :=
  z.P.wordLength (z.P.wordProd z.l) ≤ z.l.length
noncomputable abbrev JBSignedWordGeodesicOf (z : JBSignedWordOf G) : Prop :=
  z.P.IsGeodesic z.l ↔ z.P.wordLength (z.P.wordProd z.l) = z.l.length
noncomputable abbrev JBSignedWordExistsOf (z : JBSignedWordOf G) : Prop :=
  ∃ l, z.P.IsGeodesic l ∧ z.P.wordProd l = z.x

end
section
structure JBPlotClosureOf where
  X : Type
  d : DiffeologicalSpace X
  e : DiffeologicalSpace X
  s : Set ((n : ℕ) × (EuclideanSpace ℝ (Fin n) → X))
  t : Set ((n : ℕ) × (EuclideanSpace ℝ (Fin n) → X))
  w : DiffeologicalSpace X → ℝ
noncomputable abbrev JBPlotClosureValueOf (z : JBPlotClosureOf) : ℝ :=
  z.w (DiffeologicalSpace.generateFrom z.d.toPlots)
noncomputable abbrev JBPlotClosureBaseOf (z : JBPlotClosureOf) : ℝ :=
  z.w z.d
noncomputable abbrev JBPlotClosureOrderOf (z : JBPlotClosureOf) : Prop :=
  z.d ≤ z.e ↔ z.d.toPlots ⊆ z.e.toPlots
noncomputable abbrev JBPlotClosureEqualityOf (z : JBPlotClosureOf) : Prop :=
  z.d.toPlots = z.e.toPlots ↔ z.d = z.e
noncomputable abbrev JBPlotClosureFamilyOf (z : JBPlotClosureOf) : Prop :=
  z.s ⊆ (DiffeologicalSpace.generateFrom z.s).toPlots
noncomputable abbrev JBPlotClosureCriterionOf (z : JBPlotClosureOf) : Prop :=
  DiffeologicalSpace.generateFrom z.s ≤ z.d ↔ z.s ⊆ z.d.toPlots
noncomputable abbrev JBPlotClosureUnionOf (z : JBPlotClosureOf) : Prop :=
  DiffeologicalSpace.generateFrom (z.s ∪ z.t) = DiffeologicalSpace.generateFrom z.s ⊔ DiffeologicalSpace.generateFrom z.t

end
section
structure JBConformalAtlasOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : Type
  [m : TopologicalSpace M]
  [a : ChartedSpace E M]
  [h : HasGroupoid M (conformalGroupoid (X := E))]
  f : Structomorph (conformalGroupoid (X := E)) M M
  g : Structomorph (conformalGroupoid (X := E)) M M
  x : M
  w : M → ℝ
  e : OpenPartialHomeomorph E E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBConformalAtlasValueOf (z : JBConformalAtlasOf E) : ℝ :=
  let _ := z.m
  let _ := z.a
  z.w ((z.f.trans z.g).toHomeomorph z.x)
noncomputable abbrev JBConformalAtlasBaseOf (z : JBConformalAtlasOf E) : ℝ :=
  let _ := z.m
  let _ := z.a
  z.w (z.g.toHomeomorph (z.f.toHomeomorph z.x))
noncomputable abbrev JBConformalAtlasIdOf (z : JBConformalAtlasOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.h
  (Structomorph.refl (G := (conformalGroupoid (X := E))) z.M).toHomeomorph z.x = z.x
noncomputable abbrev JBConformalAtlasInvOf (z : JBConformalAtlasOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  z.f.symm.toHomeomorph (z.f.toHomeomorph z.x) = z.x
noncomputable abbrev JBConformalAtlasForwardOf (z : JBConformalAtlasOf E) : Prop :=
  (conformalPregroupoid (X := E)).property z.e z.e.source ↔ ∀ x ∈ z.e.source, ConformalAt z.e x
noncomputable abbrev JBConformalAtlasBothOf (z : JBConformalAtlasOf E) : Prop :=
  z.e ∈ (conformalGroupoid (X := E)) ↔ (∀ x ∈ z.e.source, ConformalAt z.e x) ∧ (∀ y ∈ z.e.target, ConformalAt z.e.symm y)

end
section
structure JBCornerWindowOf where
  a : ℝ
  b : ℝ
  pos : Fact (a < b)
  x : Set.Icc a b
  int : a < x.val ∧ x.val < b
  n : ℕ
  p : EuclideanHalfSpace (n+1)
  q : EuclideanQuadrant (n+1)
noncomputable abbrev JBCornerWindowValueOf (z : JBCornerWindowOf) : ℝ :=
  let _ := z.pos
  (IccLeftChart z.a z.b z.x).val 0
noncomputable abbrev JBCornerWindowBaseOf (z : JBCornerWindowOf) : ℝ :=
  z.x.val - z.a
noncomputable abbrev JBCornerWindowRightOf (z : JBCornerWindowOf) : Prop :=
  let _ := z.pos
  (IccRightChart z.a z.b z.x).val 0 = z.b - z.x.val
noncomputable abbrev JBCornerWindowReturnOf (z : JBCornerWindowOf) : Prop :=
  let _ := z.pos
  (IccLeftChart z.a z.b).symm (IccLeftChart z.a z.b z.x) = z.x
noncomputable abbrev JBCornerWindowHalfOf (z : JBCornerWindowOf) : Prop :=
  modelWithCornersEuclideanHalfSpace (z.n+1) z.p = z.p.val
noncomputable abbrev JBCornerWindowCornerOf (z : JBCornerWindowOf) : Prop :=
  modelWithCornersEuclideanQuadrant (z.n+1) z.q = z.q.val

end
section
open scoped Manifold ContDiff
structure JBInvariantJetOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  G : Type
  [m : TopologicalSpace G]
  [a : ChartedSpace E G]
  [p : Monoid G]
  [smooth : ContMDiffMul 𝓘(ℝ, E) ∞ G]
  f : C^∞⟮𝓘(ℝ, E), G; ℝ⟯
  D : LeftInvariantDerivation 𝓘(ℝ, E) G
  x : G
  y : G
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBInvariantJetValueOf (z : JBInvariantJetOf E) : ℝ :=
  let _ := z.m
  let _ := z.a
  let _ := z.p
  let _ := z.smooth
  LeftInvariantDerivation.evalAt z.x z.D z.f
noncomputable abbrev JBInvariantJetBaseOf (z : JBInvariantJetOf E) : ℝ :=
  let _ := z.m
  let _ := z.a
  let _ := z.p
  let _ := z.smooth
  (z.D z.f) z.x
noncomputable abbrev JBInvariantJetGeneralOf (z : JBInvariantJetOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.p
  let _ := z.smooth
  Derivation.evalAt z.x z.D.toDerivation z.f = LeftInvariantDerivation.evalAt z.x z.D z.f
noncomputable abbrev JBInvariantJetHomOf (z : JBInvariantJetOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.p
  let _ := z.smooth
  LeftInvariantDerivation.coeFnAddMonoidHom 𝓘(ℝ, E) z.G z.D z.f = z.D z.f
noncomputable abbrev JBInvariantJetLinOf (z : JBInvariantJetOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.p
  let _ := z.smooth
  ContMDiffFunction.evalAt 𝓘(ℝ, E) z.x z.f = z.f z.x
noncomputable abbrev JBInvariantJetAlgOf (z : JBInvariantJetOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.p
  let _ := z.smooth
  PointedContMDiffMap.eval z.x z.f = z.f z.x
noncomputable abbrev JBInvariantJetTranslateOf (z : JBInvariantJetOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.p
  let _ := z.smooth
  smoothLeftMul 𝓘(ℝ, E) z.x z.y = smoothRightMul 𝓘(ℝ, E) z.y z.x

end
section
open scoped Manifold ContDiff
structure JBLocalChangeOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E
  G : StructureGroupoid E
  s : Set E
  x : E
  mem : x ∈ s
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBLocalChangeValueOf (z : JBLocalChangeOf E) : E :=
  z.f.toContMDiffMap z.x
noncomputable abbrev JBLocalChangeBaseOf (z : JBLocalChangeOf E) : E :=
  z.f z.x
noncomputable abbrev JBLocalChangeInvOf (z : JBLocalChangeOf E) : Prop :=
  z.f.symm.toContMDiffMap (z.f.toContMDiffMap z.x) = z.x
noncomputable abbrev JBLocalChangeWithinOf (z : JBLocalChangeOf E) : Prop :=
  DifferentiableWithinAtProp 𝓘(ℝ, E) 𝓘(ℝ, E) z.f z.s z.x ↔ DifferentiableWithinAt ℝ z.f z.s z.x
noncomputable abbrev JBLocalChangeLocalOf (z : JBLocalChangeOf E) : Prop :=
  z.G.IsLocalStructomorphWithinAt z.f z.s z.x ↔ ∃ e : OpenPartialHomeomorph E E, e ∈ z.G ∧ Set.EqOn z.f e (z.s ∩ e.source) ∧ z.x ∈ e.source

end
section
open scoped Manifold
structure JBTangentTripleOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  M : Type
  [m : TopologicalSpace M]
  [a : ChartedSpace E M]
  [s : IsManifold 𝓘(ℝ, E) 1 M]
  p : M
  x : M
  y : M
  t : M
  hx : p ∈ (extChartAt 𝓘(ℝ, E) x).source
  hy : p ∈ (extChartAt 𝓘(ℝ, E) y).source
  ht : p ∈ (extChartAt 𝓘(ℝ, E) t).source
  v : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTangentTripleValueOf (z : JBTangentTripleOf E) : E :=
  let _ := z.m
  let _ := z.a
  let _ := z.s
  tangentCoordChange 𝓘(ℝ, E) z.y z.t z.p (tangentCoordChange 𝓘(ℝ, E) z.x z.y z.p z.v)
noncomputable abbrev JBTangentTripleBaseOf (z : JBTangentTripleOf E) : E :=
  let _ := z.m
  let _ := z.a
  let _ := z.s
  tangentCoordChange 𝓘(ℝ, E) z.x z.t z.p z.v
noncomputable abbrev JBTangentTripleSelfOf (z : JBTangentTripleOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.s
  tangentCoordChange 𝓘(ℝ, E) z.x z.x z.p z.v = z.v
noncomputable abbrev JBTangentTripleCoreOf (z : JBTangentTripleOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.s
  (tangentBundleCore 𝓘(ℝ, E) z.M).coordChange (achart E z.x) (achart E z.y) z.p = tangentCoordChange 𝓘(ℝ, E) z.x z.y z.p
noncomputable abbrev JBTangentTripleSetOf (z : JBTangentTripleOf E) : Prop :=
  let _ := z.m
  let _ := z.a
  let _ := z.s
  ((tangentBundleCore 𝓘(ℝ, E) z.M).localTriv (achart E z.x)).baseSet = (chartAt E z.x).source

end
section
open _root_.Bundle
open scoped Manifold
structure JBFrameAtPointOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  b : Module.Basis I ℝ E
  i : I
  x : E
  s : ∀ p : E, TangentSpace 𝓘(ℝ, E) p
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFrameAtPointValueOf (z : JBFrameAtPointOf E) : ℝ :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).localFrameCoeff 𝓘(ℝ, E) z.b z.i z.x (z.s z.x)
noncomputable abbrev JBFrameAtPointBaseOf (z : JBFrameAtPointOf E) : ℝ :=
  ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).basisAt z.b (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x)).repr (z.s z.x) z.i
noncomputable abbrev JBFrameAtPointFrameOf (z : JBFrameAtPointOf E) : Prop :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).localFrame z.b z.i z.x = ((trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).basisAt z.b (mem_baseSet_trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x)) z.i
noncomputable abbrev JBFrameAtPointMemberOf (z : JBFrameAtPointOf E) : Prop :=
  z.x ∈ (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).baseSet
noncomputable abbrev JBFrameAtPointDoubleOf (z : JBFrameAtPointOf E) : Prop :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).localFrameCoeff 𝓘(ℝ, E) z.b z.i z.x (z.s z.x + z.s z.x) = (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).localFrameCoeff 𝓘(ℝ, E) z.b z.i z.x (z.s z.x) + (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).localFrameCoeff 𝓘(ℝ, E) z.b z.i z.x (z.s z.x)
noncomputable abbrev JBFrameAtPointZeroOf (z : JBFrameAtPointOf E) : Prop :=
  (trivializationAt E (TangentSpace 𝓘(ℝ, E) : E → Type) z.x).localFrameCoeff 𝓘(ℝ, E) z.b z.i z.x 0 = 0

end
section
open scoped Manifold ContDiff
structure JBMetricFiberOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  x : E
  g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, E) 1 E (TangentSpace 𝓘(ℝ, E) : E → Type)
  v : TangentSpace 𝓘(ℝ, E) x
  w : TangentSpace 𝓘(ℝ, E) x
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBMetricFiberValueOf (z : JBMetricFiberOf E) : ℝ :=
  z.g.toContinuousRiemannianMetric.inner z.x z.v z.w
noncomputable abbrev JBMetricFiberBaseOf (z : JBMetricFiberOf E) : ℝ :=
  z.g.toRiemannianMetric.inner z.x z.v z.w
noncomputable abbrev JBMetricFiberSymmOf (z : JBMetricFiberOf E) : Prop :=
  z.g.inner z.x z.v z.w = z.g.inner z.x z.w z.v
noncomputable abbrev JBMetricFiberStandardOf (z : JBMetricFiberOf E) : Prop :=
  (riemannianMetricVectorSpace E).inner z.x z.v z.w = innerSL ℝ (E := E) z.v z.w
noncomputable abbrev JBMetricFiberCanonicalOf (z : JBMetricFiberOf E) : Prop :=
  (riemannianMetricVectorSpace E).inner z.x z.v z.w = (riemannianMetricVectorSpace E).inner z.x z.w z.v
noncomputable abbrev JBMetricFiberForgetOf (z : JBMetricFiberOf E) : Prop :=
  (riemannianMetricVectorSpace E).toContinuousRiemannianMetric.inner z.x z.v z.w = (riemannianMetricVectorSpace E).inner z.x z.v z.w

end
section
open scoped Manifold ContDiff
structure JBConnectionShiftOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type)
  C : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type)
  A : ∀ x : E, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x
  x : E
  v : TangentSpace 𝓘(ℝ, E) x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBConnectionShiftValueOf (z : JBConnectionShiftOf E) : E :=
  (z.D.addOneForm z.A) 0 z.x z.v
noncomputable abbrev JBConnectionShiftBaseOf (_z : JBConnectionShiftOf E) : E :=
  (0 : E)
noncomputable abbrev JBConnectionShiftZeroOf (z : JBConnectionShiftOf E) : Prop :=
  z.D 0 = 0
noncomputable abbrev JBConnectionShiftDiffOf (z : JBConnectionShiftOf E) : Prop :=
  let _ := z.fd
  z.D.difference z.C z.x 0 = 0
noncomputable abbrev JBConnectionShiftDoubleOf (z : JBConnectionShiftOf E) : Prop :=
  let _ := z.fd
  z.D.difference z.C z.x (z.v + z.v) = z.D.difference z.C z.x z.v + z.D.difference z.C z.x z.v
noncomputable abbrev JBConnectionShiftRegularOf (z : JBConnectionShiftOf E) : Prop :=
  ContMDiffCovariantDerivativeOn E 1 z.D.toFun Set.univ ↔ CovariantDerivative.ContMDiffCovariantDerivative z.D 1

end
section
open scoped Manifold ContDiff
structure JBUnityDataOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  J : Type
  s : Set E
  f : SmoothBumpCovering J 𝓘(ℝ, E) E s
  i : J
  x : E
  hx : x ∈ s
  U : E → Set E
  h : f.IsSubordinate U
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBUnityDataValueOf (z : JBUnityDataOf E) : ℝ :=
  let _ := z.fd
  z.f.toBumpCovering z.i z.x
noncomputable abbrev JBUnityDataBaseOf (z : JBUnityDataOf E) : ℝ :=
  let _ := z.fd
  z.f z.i z.x
noncomputable abbrev JBUnityDataSupportOf (z : JBUnityDataOf E) : Prop :=
  let _ := z.fd
  Function.support (z.f z.i) ⊆ z.U (z.f.c z.i)
noncomputable abbrev JBUnityDataIndexOf (z : JBUnityDataOf E) : Prop :=
  let _ := z.fd
  z.f (z.f.ind z.x z.hx) z.x = 1
noncomputable abbrev JBUnityDataSubsetOf (z : JBUnityDataOf E) : Prop :=
  let _ := z.fd
  Function.support (z.f.toSmoothPartitionOfUnity z.i) ⊆ Function.support (z.f z.i)
noncomputable abbrev JBUnityDataVanishOf (z : JBUnityDataOf E) : Prop :=
  let _ := z.fd
  z.f z.i z.x = 0 → z.f.toSmoothPartitionOfUnity z.i z.x = 0

end
section
open scoped Manifold ContDiff
structure JBRevisedBumpOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  c : E
  f : SmoothBumpFunction 𝓘(ℝ, E) c
  r : ℝ
  h : r ∈ Set.Ioo 0 f.rOut
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBRevisedBumpInnerOf (z : JBRevisedBumpOf E) : ℝ :=
  (z.f.updateRIn z.r z.h).rIn
noncomputable abbrev JBRevisedBumpGivenOf (z : JBRevisedBumpOf E) : ℝ :=
  z.r
noncomputable abbrev JBRevisedBumpOuterOf (z : JBRevisedBumpOf E) : Prop :=
  (z.f.updateRIn z.r z.h).rOut = z.f.rOut
noncomputable abbrev JBRevisedBumpSupportOf (z : JBRevisedBumpOf E) : Prop :=
  let _ := z.fd
  Function.support (z.f.updateRIn z.r z.h) = Function.support z.f
noncomputable abbrev JBRevisedBumpOpenOf (z : JBRevisedBumpOf E) : Prop :=
  let _ := z.fd
  IsOpen (Function.support (z.f.updateRIn z.r z.h))
noncomputable abbrev JBRevisedBumpCenterOf (z : JBRevisedBumpOf E) : Prop :=
  let _ := z.fd
  z.f.updateRIn z.r z.h z.c = 1

end
section LeftGradedUnitorSelfDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLgUnDsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  I : Type
  J : Type
  [z : Zero I]
  [d : DecidableEq I]
  [h : HasInitial A]
  F : A ⥤ C ⥤ C
  X : A
  e : F.obj X ≅ 𝟭 C
  [q : ∀ Y : C, PreservesColimit (Functor.empty.{0} A) (F.flip.obj Y)]
  p : I × J → J
  u : ∀ j, p ⟨0, j⟩ = j
  Y : GradedObject J C
  j : J
abbrev JFLgUnDsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLgUnDsQData C
open Classical in
noncomputable abbrev JFLgUnDsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLgUnDsQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.d; letI := S.h; letI := S.q; (GradedObject.mapBifunctorLeftUnitorCofanIsColimit S.F S.X S.e S.p S.u S.Y S.j).desc (GradedObject.mapBifunctorLeftUnitorCofan S.F S.X S.e S.p S.u S.Y S.j) = 𝟙 (S.Y S.j)
end LeftGradedUnitorSelfDescent
section RightGradedUnitorSelfDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRgUnDsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  I : Type
  J : Type
  [z : Zero I]
  [d : DecidableEq I]
  [h : HasInitial A]
  F : C ⥤ A ⥤ C
  X : A
  e : F.flip.obj X ≅ 𝟭 C
  [q : ∀ Y : C, PreservesColimit (Functor.empty.{0} A) (F.obj Y)]
  p : J × I → J
  u : ∀ j, p ⟨j, 0⟩ = j
  Y : GradedObject J C
  j : J
abbrev JFRgUnDsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRgUnDsQData C
open Classical in
noncomputable abbrev JFRgUnDsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRgUnDsQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.d; letI := S.h; letI := S.q; (GradedObject.mapBifunctorRightUnitorCofanIsColimit S.F S.X S.e S.p S.u S.Y S.j).desc (GradedObject.mapBifunctorRightUnitorCofan S.F S.X S.e S.p S.u S.Y S.j) = 𝟙 (S.Y S.j)
end RightGradedUnitorSelfDescent
section JoinIsomorphismRestrictions
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Functor
structure JFJnIsRsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  F : Join A B ⥤ C
  G : Join A B ⥤ C
  l : Join.inclLeft A B ⋙ F ≅ Join.inclLeft A B ⋙ G
  r : Join.inclRight A B ⋙ F ≅ Join.inclRight A B ⋙ G
  h : whiskerRight (Join.edgeTransform A B) F ≫ (isoWhiskerLeft (CategoryTheory.Prod.snd A B) r).hom = (isoWhiskerLeft (CategoryTheory.Prod.fst A B) l).hom ≫ whiskerRight (Join.edgeTransform A B) G
  X : A
abbrev JFJnIsRsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJnIsRsQData C
open Classical in
noncomputable abbrev JFJnIsRsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnIsRsQInputOf C) : (letI := S.a; letI := S.b; S.F.obj ((Join.inclLeft S.A S.B).obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj ((Join.inclLeft S.A S.B).obj S.X)) := letI := S.a; letI := S.b; (Join.mkNatIso S.l S.r S.h).hom.app ((Join.inclLeft S.A S.B).obj S.X)
open Classical in
noncomputable abbrev JFJnIsRsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnIsRsQInputOf C) : (letI := S.a; letI := S.b; S.F.obj ((Join.inclLeft S.A S.B).obj S.X)) ⟶ (letI := S.a; letI := S.b; S.G.obj ((Join.inclLeft S.A S.B).obj S.X)) := letI := S.a; letI := S.b; S.l.hom.app S.X
end JoinIsomorphismRestrictions
section LaxBraidedFunctorMapRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxBrMcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  [n : MonoidalCategory A]
  [d : BraidedCategory A]
  F : A ⥤ C
  [h : F.LaxBraided]
  X : A
  Y : A
  f : X ⟶ Y
abbrev JFLxBrMcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLxBrMcQData C
open Classical in
noncomputable abbrev JFLxBrMcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxBrMcQInputOf C) : (letI := S.a; S.F.obj S.X) ⟶ (letI := S.a; S.F.obj S.Y) := letI := S.m; letI := S.b; letI := S.a; letI := S.n; letI := S.d; letI := S.h; (LaxBraidedFunctor.of S.F).toFunctor.map S.f
open Classical in
noncomputable abbrev JFLxBrMcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxBrMcQInputOf C) : (letI := S.a; S.F.obj S.X) ⟶ (letI := S.a; S.F.obj S.Y) := letI := S.a; S.F.map S.f
end LaxBraidedFunctorMapRecovery
section GroupObjectIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory CategoryTheory.MonObj
structure JFGpObIsCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  X : CategoryTheory.Grp C
  Y : CategoryTheory.Grp C
  e : X.X ≅ Y.X
  u : η[X.X] ≫ e.hom = η[Y.X]
  h : μ[X.X] ≫ e.hom = (e.hom ⊗ₘ e.hom) ≫ μ[Y.X]
abbrev JFGpObIsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGpObIsCpQData C
open Classical in
noncomputable abbrev JFGpObIsCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGpObIsCpQInputOf C) : (letI := S.m; S.X.X) ⟶ (letI := S.m; S.Y.X) := letI := S.m; (CategoryTheory.Grp.mkIso (G := S.X) (H := S.Y) S.e S.u S.h).hom.hom.hom
open Classical in
noncomputable abbrev JFGpObIsCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGpObIsCpQInputOf C) : (letI := S.m; S.X.X) ⟶ (letI := S.m; S.Y.X) := letI := S.m; S.e.hom
end GroupObjectIsoComponents
section TerminalDiagramUnions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeDgUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [r : Fact κ.IsRegular]
  I : Type
  D : I → IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal C κ
  h : HasCardinalLT I κ
  X : C
  Y : C
abbrev JFTeDgUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeDgUnQData C
open Classical in
noncomputable abbrev JFTeDgUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeDgUnQInputOf C) : Prop := letI := S.r; ((IsCardinalFiltered.exists_cardinal_directed.D₁ S.D S.h S.X).P S.Y ↔ (IsCardinalFiltered.exists_cardinal_directed.Diagram.iSup (fun i => (S.D i).toDiagram) S.h).P S.Y ∨ S.X = S.Y)
end TerminalDiagramUnions
section AdjoinedTerminalDiagramSupport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdTeDiQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  [r : Fact κ.IsRegular]
  D : IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal C κ
  X : C
  Y : C
abbrev JFAdTeDiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdTeDiQData C
open Classical in
noncomputable abbrev JFAdTeDiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdTeDiQInputOf C) : Prop := letI := S.r; ((IsCardinalFiltered.exists_cardinal_directed.D₃ S.D S.X).P S.Y ↔ S.D.P S.Y ∨ S.X = S.Y)
end AdjoinedTerminalDiagramSupport
section TerminalDiagramFunctorMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeDiFuMQData (C : Type) [Leanify.Types.SmallCategory C] where
  κ : Cardinal.{0}
  D : IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal C κ
  E : IsCardinalFiltered.exists_cardinal_directed.DiagramWithUniqueTerminal C κ
  h : D ≤ E
abbrev JFTeDiFuMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeDiFuMQData C
open Classical in
noncomputable abbrev JFTeDiFuMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeDiFuMQInputOf C) : S.D.top ⟶ S.E.top := (IsCardinalFiltered.exists_cardinal_directed.functor C S.κ).map (homOfLE S.h)
open Classical in
noncomputable abbrev JFTeDiFuMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeDiFuMQInputOf C) : S.D.top ⟶ S.E.top := IsCardinalFiltered.exists_cardinal_directed.functorMap S.h
end TerminalDiagramFunctorMaps
section ForkUniversalFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoUfFcQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Y
  A : Fork f g
  h : IsLimit A
  k : Z ⟶ X
  w : k ≫ f = k ≫ g
abbrev JFFoUfFcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoUfFcQData C
open Classical in
noncomputable abbrev JFFoUfFcQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoUfFcQInputOf C) : S.Z ⟶ S.X := Fork.IsLimit.lift S.h S.k S.w ≫ S.A.ι
open Classical in
noncomputable abbrev JFFoUfFcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoUfFcQInputOf C) : S.Z ⟶ S.X := S.k
end ForkUniversalFactorizations
section CoforkUniversalFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFkUfQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Y
  A : Cofork f g
  h : IsColimit A
  k : Y ⟶ Z
  w : f ≫ k = g ≫ k
abbrev JFCoFkUfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFkUfQData C
open Classical in
noncomputable abbrev JFCoFkUfQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFkUfQInputOf C) : S.Y ⟶ S.Z := S.A.π ≫ Cofork.IsColimit.desc S.h S.k S.w
open Classical in
noncomputable abbrev JFCoFkUfQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFkUfQInputOf C) : S.Y ⟶ S.Z := S.k
end CoforkUniversalFactorizations
section BinaryFanMappedFirstLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiFaFmLQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : D
  Y : D
  A : BinaryFan X Y
abbrev JFBiFaFmLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiFaFmLQData C
open Classical in
noncomputable abbrev JFBiFaFmLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaFmLQInputOf C) : (letI := S.d; S.F.obj S.A.pt) ⟶ (letI := S.d; S.F.obj S.X) := letI := S.d; (S.A.map S.F).fst
open Classical in
noncomputable abbrev JFBiFaFmLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaFmLQInputOf C) : (letI := S.d; S.F.obj S.A.pt) ⟶ (letI := S.d; S.F.obj S.X) := letI := S.d; S.F.map S.A.fst
end BinaryFanMappedFirstLegs
section BinaryCofanMappedFirstLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCoFmLQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : D
  Y : D
  A : BinaryCofan X Y
abbrev JFBiCoFmLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiCoFmLQData C
open Classical in
noncomputable abbrev JFBiCoFmLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoFmLQInputOf C) : (letI := S.d; S.F.obj S.X) ⟶ (letI := S.d; S.F.obj S.A.pt) := letI := S.d; (S.A.map S.F).inl
open Classical in
noncomputable abbrev JFBiCoFmLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoFmLQInputOf C) : (letI := S.d; S.F.obj S.X) ⟶ (letI := S.d; S.F.obj S.A.pt) := letI := S.d; S.F.map S.A.inl
end BinaryCofanMappedFirstLegs
section LimitPresentationTransports
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiPrTsQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  X : C
  Y : C
  A : LimitPresentation J X
  e : X ≅ Y
  i : J
abbrev JFLiPrTsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiPrTsQData C
open Classical in
noncomputable abbrev JFLiPrTsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiPrTsQInputOf C) : S.Y ⟶ (letI := S.j; S.A.diag.obj S.i) := letI := S.j; (S.A.ofIso S.e).π.app S.i
open Classical in
noncomputable abbrev JFLiPrTsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiPrTsQInputOf C) : S.Y ⟶ (letI := S.j; S.A.diag.obj S.i) := letI := S.j; S.e.inv ≫ S.A.π.app S.i
end LimitPresentationTransports
section ColimitPresentationTransports
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPrTsQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  X : C
  Y : C
  A : ColimitPresentation J X
  e : X ≅ Y
  i : J
abbrev JFCoPrTsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPrTsQData C
open Classical in
noncomputable abbrev JFCoPrTsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrTsQInputOf C) : (letI := S.j; S.A.diag.obj S.i) ⟶ S.Y := letI := S.j; (S.A.ofIso S.e).ι.app S.i
open Classical in
noncomputable abbrev JFCoPrTsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrTsQInputOf C) : (letI := S.j; S.A.diag.obj S.i) ⟶ S.Y := letI := S.j; S.A.ι.app S.i ≫ S.e.hom
end ColimitPresentationTransports
section TargetFactorisationCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTaFcCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  A : MonoFactorisation f
  e : Y ≅ Z
abbrev JFTaFcCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTaFcCaQData C
open Classical in
noncomputable abbrev JFTaFcCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTaFcCaQInputOf C) : S.A.I ⟶ S.Y := (MonoFactorisation.ofCompIso (g := S.e.hom) (S.A.compMono S.e.hom)).m
open Classical in
noncomputable abbrev JFTaFcCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTaFcCaQInputOf C) : S.A.I ⟶ S.Y := S.A.m
end TargetFactorisationCancellation
section SourceFactorisationCancellation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSoFcCaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  A : MonoFactorisation f
  e : Z ≅ X
abbrev JFSoFcCaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSoFcCaQData C
open Classical in
noncomputable abbrev JFSoFcCaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSoFcCaQInputOf C) : S.X ⟶ S.A.I := (MonoFactorisation.ofIsoComp S.e.hom (S.A.isoComp S.e.hom)).e
open Classical in
noncomputable abbrev JFSoFcCaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSoFcCaQInputOf C) : S.X ⟶ S.A.I := S.A.e
end SourceFactorisationCancellation
section SelfImageFactorisationLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeImFaLQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  [m : Mono f]
  A : MonoFactorisation f
abbrev JFSeImFaLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeImFaLQData C
open Classical in
noncomputable abbrev JFSeImFaLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeImFaLQInputOf C) : S.X ⟶ S.A.I := letI := S.m; let h : IsImage (MonoFactorisation.self S.f) := IsImage.self S.f; h.lift S.A
open Classical in
noncomputable abbrev JFSeImFaLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeImFaLQInputOf C) : S.X ⟶ S.A.I := S.A.e
end SelfImageFactorisationLifts
section CofanVertexIsoRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFVtIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  A : BinaryCofan X Y
  B : BinaryCofan X Y
  e : A.pt ≅ B.pt
  l : A.inl ≫ e.hom = B.inl
  r : A.inr ≫ e.hom = B.inr
abbrev JFCoFVtIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFVtIsQData C
open Classical in
noncomputable abbrev JFCoFVtIsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFVtIsQInputOf C) : S.A.pt ⟶ S.B.pt := (BinaryCofan.ext (c := S.A) (c' := S.B) S.e S.l S.r).hom.hom
open Classical in
noncomputable abbrev JFCoFVtIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFVtIsQInputOf C) : S.A.pt ⟶ S.B.pt := S.e.hom
end CofanVertexIsoRecovery
section KaroubiComplexUnitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaCxUnNQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  I : Type
  c : ComplexShape I
  X : Idempotents.Karoubi (HomologicalComplex C c)
  Y : Idempotents.Karoubi (HomologicalComplex C c)
  f : X ⟶ Y
abbrev JFKaCxUnNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaCxUnNQData C
open Classical in
noncomputable abbrev JFKaCxUnNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaCxUnNQInputOf C) : Prop := letI := S.a; let e := Idempotents.KaroubiHomologicalComplexEquivalence.unitIso (C := C) (c := S.c); S.f ≫ e.hom.app S.Y = e.hom.app S.X ≫ Idempotents.KaroubiHomologicalComplexEquivalence.Inverse.map (Idempotents.KaroubiHomologicalComplexEquivalence.Functor.map S.f)
end KaroubiComplexUnitNaturality
section KaroubiComplexCounitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKaCxCoNQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  I : Type
  c : ComplexShape I
  X : HomologicalComplex (Idempotents.Karoubi C) c
  Y : HomologicalComplex (Idempotents.Karoubi C) c
  f : X ⟶ Y
abbrev JFKaCxCoNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKaCxCoNQData C
open Classical in
noncomputable abbrev JFKaCxCoNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKaCxCoNQInputOf C) : Prop := letI := S.a; let e := Idempotents.KaroubiHomologicalComplexEquivalence.counitIso (C := C) (c := S.c); Idempotents.KaroubiHomologicalComplexEquivalence.Functor.map (Idempotents.KaroubiHomologicalComplexEquivalence.Inverse.map S.f) ≫ e.hom.app S.Y = e.hom.app S.X ≫ S.f
end KaroubiComplexCounitNaturality
section CardinalFilteredColimitLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaFiCoLQData (C : Type) [Leanify.Types.SmallCategory C] where
  k : Cardinal.{0}
  l : Cardinal.{0}
  [r : Fact k.IsRegular]
  [t : Fact l.IsRegular]
  J : Type
  [o : PartialOrder J]
  X : C
  P : (isCardinalPresentable C k).ColimitOfShape J X
  [h : IsCardinalAccessibleCategory C k]
  A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT k l J)
abbrev JFCaFiCoLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaFiCoLQData C
open Classical in
noncomputable abbrev JFCaFiCoLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaFiCoLQInputOf C) : (letI := S.r; letI := S.t; letI := S.o; letI := S.h; Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit S.k S.l S.P S.A) ⟶ S.X := letI := S.r; letI := S.t; letI := S.o; letI := S.h; (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.cocone S.k S.l S.P).ι.app S.A
open Classical in
noncomputable abbrev JFCaFiCoLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaFiCoLQInputOf C) : (letI := S.r; letI := S.t; letI := S.o; letI := S.h; Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit S.k S.l S.P S.A) ⟶ S.X := letI := S.r; letI := S.t; letI := S.o; letI := S.h; Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.π S.k S.l S.P S.A
end CardinalFilteredColimitLegs
section DirectedPosetCoconeInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDrPoCnIQInputOf where
  k : Cardinal.{0}
  [r : Fact k.IsRegular]
  J : CardinalDirectedPoset k
  P : Set J.obj → Prop
  [d : IsDirectedOrder (Subtype P)]
  [n : Nonempty (Subtype P)]
  [f : ∀ A : Subtype P, IsCardinalFiltered A.val k]
  A : Subtype P
open Classical in
noncomputable abbrev JFDrPoCnIQLawOf (S : JFDrPoCnIQInputOf) : Prop := letI := S.r; letI := S.d; letI := S.n; letI := S.f; ∀ x : S.A.val, ((CardinalDirectedPoset.coconeOfPredicateSet (J := S.J) S.P).ι.app S.A).hom x = x.val
end DirectedPosetCoconeInclusions
section InitialReflectionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInReRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [p : PreservesColimit (Functor.empty.{0} C) F]
  [r : ReflectsColimit (Functor.empty.{0} C) F]
  X : C
  t : IsInitial X
abbrev JFInReRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInReRcQData C
open Classical in
noncomputable abbrev JFInReRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInReRcQInputOf C) : Prop := letI := S.d; letI := S.p; letI := S.r; let e := IsInitial.isInitialIffObj S.F S.X; IsInitial.isInitialOfObj S.F S.X (IsInitial.isInitialObj S.F S.X S.t) = S.t ∧ e.symm (e S.t) = S.t
end InitialReflectionRecovery
section TerminalReflectionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTmReRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [p : PreservesLimit (Functor.empty.{0} C) F]
  [r : ReflectsLimit (Functor.empty.{0} C) F]
  X : C
  t : IsTerminal X
abbrev JFTmReRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTmReRcQData C
open Classical in
noncomputable abbrev JFTmReRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTmReRcQInputOf C) : Prop := letI := S.d; letI := S.p; letI := S.r; let e := IsTerminal.isTerminalIffObj S.F S.X; IsTerminal.isTerminalOfObj S.F S.X (IsTerminal.isTerminalObj S.F S.X S.t) = S.t ∧ e.symm (e S.t) = S.t
end TerminalReflectionRecovery
section PullbackConeReassembledMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlCoReMQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : D
  Y : D
  Z : D
  f : X ⟶ Z
  g : Y ⟶ Z
  A : PullbackCone f g
abbrev JFPlCoReMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlCoReMQData C
open Classical in
noncomputable abbrev JFPlCoReMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlCoReMQInputOf C) : (letI := S.d; S.F.obj S.A.pt) ⟶ (letI := S.d; S.F.obj S.X) := letI := S.d; let T := PullbackCone.map S.A S.F; (PullbackCone.eta T).inv.hom ≫ T.fst
open Classical in
noncomputable abbrev JFPlCoReMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlCoReMQInputOf C) : (letI := S.d; S.F.obj S.A.pt) ⟶ (letI := S.d; S.F.obj S.X) := letI := S.d; S.F.map S.A.fst
end PullbackConeReassembledMaps
section PushoutCoconeReassembledMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPuCoReMQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : D
  Y : D
  Z : D
  f : Z ⟶ X
  g : Z ⟶ Y
  A : PushoutCocone f g
abbrev JFPuCoReMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPuCoReMQData C
open Classical in
noncomputable abbrev JFPuCoReMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPuCoReMQInputOf C) : (letI := S.d; S.F.obj S.X) ⟶ (letI := S.d; S.F.obj S.A.pt) := letI := S.d; let T := PushoutCocone.map S.A S.F; T.inl ≫ (PushoutCocone.eta T).hom.hom
open Classical in
noncomputable abbrev JFPuCoReMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPuCoReMQInputOf C) : (letI := S.d; S.F.obj S.X) ⟶ (letI := S.d; S.F.obj S.A.pt) := letI := S.d; S.F.map S.A.inl
end PushoutCoconeReassembledMaps
section FanOppositeLegRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFaOpLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  A : Fan X
  i : I
abbrev JFFaOpLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFaOpLgQData C
open Classical in
noncomputable abbrev JFFaOpLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFaOpLgQInputOf C) : S.A.pt ⟶ S.X S.i := ((Fan.op S.A).inj S.i).unop
open Classical in
noncomputable abbrev JFFaOpLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFaOpLgQInputOf C) : S.A.pt ⟶ S.X S.i := S.A.proj S.i
end FanOppositeLegRecovery
section CofanOppositeLegRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFOpLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  A : Cofan X
  i : I
abbrev JFCoFOpLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFOpLgQData C
open Classical in
noncomputable abbrev JFCoFOpLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFOpLgQInputOf C) : S.X S.i ⟶ S.A.pt := ((Cofan.op S.A).proj S.i).unop
open Classical in
noncomputable abbrev JFCoFOpLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFOpLgQInputOf C) : S.X S.i ⟶ S.A.pt := S.A.inj S.i
end CofanOppositeLegRecovery
section WeakLimitTransferRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWeLiTrRQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  A : Cone F
  h : IsWeakLimit A
  B : Cone F
  e : A ≅ B
abbrev JFWeLiTrRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWeLiTrRQData C
open Classical in
noncomputable abbrev JFWeLiTrRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWeLiTrRQInputOf C) : Prop := letI := S.j; (IsWeakLimit.equivIsoWeakLimit S.e).symm (S.h.ofIsoWeakLimit S.e) = S.h
end WeakLimitTransferRecovery
section WeakLimitLiftReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWeLiLiRQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  A : Cone F
  h : IsWeakLimit A
  B : Cone F
abbrev JFWeLiLiRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWeLiLiRQData C
open Classical in
noncomputable abbrev JFWeLiLiRQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWeLiLiRQInputOf C) : (letI := S.j; S.B.pt) ⟶ (letI := S.j; S.A.pt) := letI := S.j; (IsWeakLimit.mkOfConeMorphism (t := S.A) S.h.liftConeMorphism).lift S.B
open Classical in
noncomputable abbrev JFWeLiLiRQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWeLiLiRQInputOf C) : (letI := S.j; S.B.pt) ⟶ (letI := S.j; S.A.pt) := letI := S.j; S.h.lift S.B
end WeakLimitLiftReconstruction
section FubiniConesComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuLiCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  K : Type
  [j : Leanify.Types.SmallCategory J]
  [k : Leanify.Types.SmallCategory K]
  F : J ⥤ K ⥤ C
  [h : HasLimitsOfShape K C]
  X : J
  Y : J
  f : X ⟶ Y
abbrev JFFuLiCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuLiCoQData C
open Classical in
noncomputable abbrev JFFuLiCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuLiCoQInputOf C) : (letI := S.j; letI := S.k; letI := S.h; limit (S.F.obj S.X)) ⟶ (letI := S.j; letI := S.k; letI := S.h; limit (S.F.obj S.Y)) := letI := S.j; letI := S.k; letI := S.h; ((DiagramOfCones.mkOfHasLimits S.F).map S.f).hom
open Classical in
noncomputable abbrev JFFuLiCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuLiCoQInputOf C) : (letI := S.j; letI := S.k; letI := S.h; limit (S.F.obj S.X)) ⟶ (letI := S.j; letI := S.k; letI := S.h; limit (S.F.obj S.Y)) := letI := S.j; letI := S.k; letI := S.h; lim.map (S.F.map S.f)
end FubiniConesComponents
section FubiniCoconesComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuCoCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  K : Type
  [j : Leanify.Types.SmallCategory J]
  [k : Leanify.Types.SmallCategory K]
  F : J ⥤ K ⥤ C
  [h : HasColimitsOfShape K C]
  X : J
  Y : J
  f : X ⟶ Y
abbrev JFFuCoCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuCoCoQData C
open Classical in
noncomputable abbrev JFFuCoCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuCoCoQInputOf C) : (letI := S.j; letI := S.k; letI := S.h; colimit (S.F.obj S.X)) ⟶ (letI := S.j; letI := S.k; letI := S.h; colimit (S.F.obj S.Y)) := letI := S.j; letI := S.k; letI := S.h; ((DiagramOfCocones.mkOfHasColimits S.F).map S.f).hom
open Classical in
noncomputable abbrev JFFuCoCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuCoCoQInputOf C) : (letI := S.j; letI := S.k; letI := S.h; colimit (S.F.obj S.X)) ⟶ (letI := S.j; letI := S.k; letI := S.h; colimit (S.F.obj S.Y)) := letI := S.j; letI := S.k; letI := S.h; colim.map (S.F.map S.f)
end FubiniCoconesComponents
section DependentSumCofanRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDpSmCfQData (C : Type) where
  F : C → Type
  A : CofanTypes.{0} F
  h : Functor.CoconeTypes.IsColimit A
  i : C
  x : F i
abbrev JFDpSmCfQInputOf (C : Type) := JFDpSmCfQData C
open Classical in
noncomputable abbrev JFDpSmCfQLawOf {C : Type} (S : JFDpSmCfQInputOf C) : Prop := (CofanTypes.equivOfIsColimit S.h).symm (CofanTypes.fromSigma S.F S.A ⟨S.i, S.x⟩) = ⟨S.i, S.x⟩
end DependentSumCofanRecovery
section SetPushoutInclusionAgreement
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSePuInAQData (C : Type) where
  X : Type
  Y : Type
  f : C ⟶ X
  g : C ⟶ Y
abbrev JFSePuInAQInputOf (C : Type) := JFSePuInAQData C
open Classical in
noncomputable abbrev JFSePuInAQLawOf {C : Type} (S : JFSePuInAQInputOf C) : Prop := let t := Limits.Types.Pushout.cocone S.f S.g; t.inl = Limits.Types.Pushout.inl S.f S.g ∧ t.inr = Limits.Types.Pushout.inr S.f S.g ∧ S.f ≫ t.inl = S.g ≫ t.inr
end SetPushoutInclusionAgreement
section KernelUniversalChoiceRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKeChRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : HasZeroMorphisms C]
  X : C
  Y : C
  W : C
  f : X ⟶ Y
  g : W ⟶ X
  h : g ≫ f = 0
  l : ∀ {V : C} (u : V ⟶ X), u ≫ f = 0 → Quiver.Hom V W
  fac : ∀ {V : C} (u : V ⟶ X) (a : u ≫ f = 0), l u a ≫ g = u
  uniq : ∀ {V : C} (u : V ⟶ X) (a : u ≫ f = 0) (m : V ⟶ W), m ≫ g = u → m = l u a
  Z : C
  k : Z ⟶ X
  w : k ≫ f = 0
abbrev JFKeChRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKeChRcQData C
open Classical in
noncomputable abbrev JFKeChRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKeChRcQInputOf C) : Prop := letI := S.t; (KernelFork.IsLimit.ofι S.g S.h S.l S.fac S.uniq).lift (KernelFork.ofι S.k S.w) = S.l S.k S.w
end KernelUniversalChoiceRecovery
section CokernelUniversalChoiceRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoKeChQData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : HasZeroMorphisms C]
  X : C
  Y : C
  W : C
  f : X ⟶ Y
  g : Y ⟶ W
  h : f ≫ g = 0
  l : ∀ {V : C} (u : Y ⟶ V), f ≫ u = 0 → Quiver.Hom W V
  fac : ∀ {V : C} (u : Y ⟶ V) (a : f ≫ u = 0), g ≫ l u a = u
  uniq : ∀ {V : C} (u : Y ⟶ V) (a : f ≫ u = 0) (m : W ⟶ V), g ≫ m = u → m = l u a
  Z : C
  k : Y ⟶ Z
  w : f ≫ k = 0
abbrev JFCoKeChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoKeChQData C
open Classical in
noncomputable abbrev JFCoKeChQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoKeChQInputOf C) : Prop := letI := S.t; (CokernelCofork.IsColimit.ofπ S.g S.h S.l S.fac S.uniq).desc (CokernelCofork.ofπ S.k S.w) = S.l S.k S.w
end CokernelUniversalChoiceRecovery
section ConcreteProductCoordinates
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnPrCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [l : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory.{0} C FC]
  J : Type
  F : J → C
  [h : HasProduct F]
  [p : PreservesLimit (Discrete.functor F) (forget C)]
  x : ∀ j, ToType (F j)
  j : J
abbrev JFCnPrCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnPrCrQData C
open Classical in
noncomputable abbrev JFCnPrCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnPrCrQInputOf C) : Prop := letI := S.l; letI := S.c; letI := S.h; letI := S.p; Limits.Pi.π S.F S.j ((Concrete.productEquiv S.F).symm S.x) = S.x S.j
end ConcreteProductCoordinates
section ConcretePullbackElements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnPbElQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [l : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory.{0} C FC]
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  [h : HasPullback f g]
  [p : PreservesLimit (cospan f g) (forget C)]
  x : ToType X
  y : ToType Y
  w : f x = g y
abbrev JFCnPbElQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnPbElQData C
open Classical in
noncomputable abbrev JFCnPbElQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnPbElQInputOf C) : Prop := letI := S.l; letI := S.c; letI := S.h; letI := S.p; Concrete.pullbackEquiv S.f S.g (Concrete.pullbackMk S.f S.g S.x S.y S.w) = ⟨⟨S.x, S.y⟩, S.w⟩
end ConcretePullbackElements
section ConcreteTerminalWitnesses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnTeWitQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [l : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory.{0} C FC]
  [h : ReflectsLimit (Functor.empty.{0} C) (forget C)]
  [p : PreservesLimit (Functor.empty.{0} C) (forget C)]
  X : C
  u : Unique (ToType X)
abbrev JFCnTeWitQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnTeWitQData C
open Classical in
noncomputable abbrev JFCnTeWitQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnTeWitQInputOf C) : Prop := letI := S.l; letI := S.c; letI := S.h; letI := S.p; Concrete.terminalIffUnique S.X (Concrete.terminalOfUniqueOfReflects S.X S.u) = S.u
end ConcreteTerminalWitnesses
section ConcreteTerminalPointRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnTePtQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  CC : C → Type
  [l : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory.{0} C FC]
  [h : HasTerminal C]
  [p : PreservesLimit (Functor.empty.{0} C) (forget C)]
  x : ToType (⊤_ C)
abbrev JFCnTePtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnTePtQData C
open Classical in
noncomputable abbrev JFCnTePtQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnTePtQInputOf C) : Prop := letI := S.l; letI := S.c; letI := S.h; letI := S.p; (Concrete.terminalEquiv C).symm PUnit.unit = S.x
end ConcreteTerminalPointRecovery
section BinaryFanInverseAssociations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBnFnInvAQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  A : BinaryFan X Y
  P : IsLimit A
  B : BinaryFan Y Z
  T : BinaryFan X B.pt
abbrev JFBnFnInvAQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBnFnInvAQData C
open Classical in
noncomputable abbrev JFBnFnInvAQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBnFnInvAQInputOf C) : S.T.pt ⟶ S.Z := (BinaryFan.assocInv (sYZ := S.B) S.P S.T).snd
open Classical in
noncomputable abbrev JFBnFnInvAQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBnFnInvAQInputOf C) : S.T.pt ⟶ S.Z := S.T.snd ≫ S.B.snd
end BinaryFanInverseAssociations
section ChosenBinaryAssociatorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChBiAsQData (C : Type) [Leanify.Types.SmallCategory C] where
  L : ∀ X Y : C, LimitCone (pair X Y)
  X : C
  Y : C
  Z : C
abbrev JFChBiAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChBiAsQData C
open Classical in
noncomputable abbrev JFChBiAsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChBiAsQInputOf C) : (S.L (S.L S.X S.Y).cone.pt S.Z).cone.pt ⟶ S.X := (BinaryFan.associatorOfLimitCone S.L S.X S.Y S.Z).hom ≫ BinaryFan.fst (S.L S.X (S.L S.Y S.Z).cone.pt).cone
open Classical in
noncomputable abbrev JFChBiAsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChBiAsQInputOf C) : (S.L (S.L S.X S.Y).cone.pt S.Z).cone.pt ⟶ S.X := BinaryFan.fst (S.L (S.L S.X S.Y).cone.pt S.Z).cone ≫ BinaryFan.fst (S.L S.X S.Y).cone
end ChosenBinaryAssociatorComponents
section BinaryFanSecondLegDuality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBnFnLgDuQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  A : BinaryFan X Y
abbrev JFBnFnLgDuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBnFnLgDuQData C
open Classical in
noncomputable abbrev JFBnFnLgDuQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBnFnLgDuQInputOf C) : S.A.pt ⟶ S.Y := (BinaryFan.op S.A).inr.unop
open Classical in
noncomputable abbrev JFBnFnLgDuQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBnFnLgDuQInputOf C) : S.A.pt ⟶ S.Y := S.A.snd
end BinaryFanSecondLegDuality
section BinaryCofanSecondLegDuality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBnCfLgDuQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  A : BinaryCofan X Y
abbrev JFBnCfLgDuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBnCfLgDuQData C
open Classical in
noncomputable abbrev JFBnCfLgDuQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBnCfLgDuQInputOf C) : S.Y ⟶ S.A.pt := (BinaryCofan.op S.A).snd.unop
open Classical in
noncomputable abbrev JFBnCfLgDuQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBnCfLgDuQInputOf C) : S.Y ⟶ S.A.pt := S.A.inr
end BinaryCofanSecondLegDuality
section LiftedAdjointEqualizerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiAdEqMQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  [h : HasCoreflexiveEqualizers C]
  F : B ⥤ A
  U : A ⥤ B
  L : C ⥤ B
  V : A ⥤ C
  e : F ⊣ U
  d : L ⋙ F ⊣ V
  X : B
abbrev JFLiAdEqMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiAdEqMQData C
open Classical in
noncomputable abbrev JFLiAdEqMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiAdEqMQInputOf C) : (letI := S.a; letI := S.b; letI := S.h; LiftRightAdjoint.constructRightAdjointObj S.L S.V S.e S.d S.X) ⟶ (letI := S.a; letI := S.b; S.V.obj (S.F.obj (S.U.obj (S.F.obj S.X)))) := letI := S.a; letI := S.b; letI := S.h; equalizer.ι (S.V.map (S.F.map (S.e.unit.app S.X))) (LiftRightAdjoint.otherMap S.L S.V S.e S.d S.X) ≫ S.V.map (S.F.map (S.e.unit.app S.X))
open Classical in
noncomputable abbrev JFLiAdEqMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiAdEqMQInputOf C) : (letI := S.a; letI := S.b; letI := S.h; LiftRightAdjoint.constructRightAdjointObj S.L S.V S.e S.d S.X) ⟶ (letI := S.a; letI := S.b; S.V.obj (S.F.obj (S.U.obj (S.F.obj S.X)))) := letI := S.a; letI := S.b; letI := S.h; equalizer.ι (S.V.map (S.F.map (S.e.unit.app S.X))) (LiftRightAdjoint.otherMap S.L S.V S.e S.d S.X) ≫ LiftRightAdjoint.otherMap S.L S.V S.e S.d S.X
end LiftedAdjointEqualizerMaps
section RegularAdjunctionUnitLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReAdUnLQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  F : C ⥤ A
  U : A ⥤ C
  e : F ⊣ U
  h : ∀ X, RegularMono (e.unit.app X)
  X : C
abbrev JFReAdUnLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReAdUnLQData C
open Classical in
noncomputable abbrev JFReAdUnLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReAdUnLQInputOf C) : S.X ⟶ S.X := letI := S.a; (LiftRightAdjoint.unitEqualises S.e S.h S.X).lift (Fork.ofι (S.e.unit.app S.X) (S.e.unit_naturality _))
open Classical in
noncomputable abbrev JFReAdUnLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReAdUnLQInputOf C) : S.X ⟶ S.X := 𝟙 S.X
end RegularAdjunctionUnitLifts
section MulticoforkDescentComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMuCfDsCQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MultispanShape.{0,0}
  I : MultispanIndex J C
  A : Multicofork I
  h : IsColimit A
  X : C
  k : ∀ a, I.right a ⟶ X
  w : ∀ b, I.fst b ≫ k (J.fst b) = I.snd b ≫ k (J.snd b)
  i : J.R
abbrev JFMuCfDsCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMuCfDsCQData C
open Classical in
noncomputable abbrev JFMuCfDsCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuCfDsCQInputOf C) : S.I.right S.i ⟶ S.X := S.A.π S.i ≫ Multicofork.IsColimit.desc S.h S.k S.w
open Classical in
noncomputable abbrev JFMuCfDsCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuCfDsCQInputOf C) : S.I.right S.i ⟶ S.X := S.k S.i
end MulticoforkDescentComponents
section CowedgeDescentComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoWeDsCQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : Jᵒᵖ ⥤ J ⥤ C
  A : Cowedge F
  h : IsColimit A
  X : C
  f : ∀ i, (F.obj (op i)).obj i ⟶ X
  w : ∀ ⦃i j : J⦄ (g : i ⟶ j), (F.map g.op).app i ≫ f i = (F.obj (op j)).map g ≫ f j
  i : J
abbrev JFCoWeDsCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoWeDsCQData C
open Classical in
noncomputable abbrev JFCoWeDsCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoWeDsCQInputOf C) : (letI := S.j; (S.F.obj (op S.i)).obj S.i) ⟶ S.X := letI := S.j; S.A.π S.i ≫ Cowedge.IsColimit.desc S.h S.f S.w
open Classical in
noncomputable abbrev JFCoWeDsCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoWeDsCQInputOf C) : (letI := S.j; (S.F.obj (op S.i)).obj S.i) ⟶ S.X := letI := S.j; S.f S.i
end CowedgeDescentComponents
section SingleObjectSectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiObSeVQData (C : Type) where
  [m : Monoid C]
  F : CategoryTheory.SingleObj C ⥤ Type
  s : F.sections
abbrev JFSiObSeVQInputOf (C : Type) := JFSiObSeVQData C
open Classical in
noncomputable abbrev JFSiObSeVQLawOf {C : Type} (S : JFSiObSeVQInputOf C) : Prop := letI := S.m; (Limits.SingleObj.Types.sections.equivFixedPoints S.F S.s).val = S.s.val (CategoryTheory.SingleObj.star C)
end SingleObjectSectionValues
section SumCofanLeftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuCfLeCQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  X : I ⊕ J → C
  A : Cofan X
  B : Cofan (X ∘ Sum.inl)
  D : Cofan (X ∘ Sum.inr)
  h : IsColimit B
  k : IsColimit D
  i : I
abbrev JFSuCfLeCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuCfLeCQData C
open Classical in
noncomputable abbrev JFSuCfLeCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuCfLeCQInputOf C) : S.X (Sum.inl S.i) ⟶ S.A.pt := S.B.inj S.i ≫ (MonoCoprod.binaryCofanSum S.A S.B S.D S.h S.k).inl
open Classical in
noncomputable abbrev JFSuCfLeCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuCfLeCQInputOf C) : S.X (Sum.inl S.i) ⟶ S.A.pt := S.A.inj (Sum.inl S.i)
end SumCofanLeftComponents
section MultiforkSectionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMuFoSeRQInputOf where
  J : MulticospanShape.{0,0}
  I : MulticospanIndex J (Type 0)
  A : Multifork I
  h : IsLimit A
  x : A.pt
open Classical in
noncomputable abbrev JFMuFoSeRQLawOf (S : JFMuFoSeRQInputOf) : Prop := Multifork.IsLimit.sectionsEquiv S.h (S.A.toSections S.x) = S.x
end MultiforkSectionRecovery
section WedgeLiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWeLiCoMQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : Jᵒᵖ ⥤ J ⥤ C
  A : Wedge F
  h : IsLimit A
  X : C
  f : ∀ i, X ⟶ (F.obj (op i)).obj i
  w : ∀ ⦃i j : J⦄ (g : i ⟶ j), f i ≫ (F.obj (op i)).map g = f j ≫ (F.map g.op).app j
  i : J
abbrev JFWeLiCoMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWeLiCoMQData C
open Classical in
noncomputable abbrev JFWeLiCoMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWeLiCoMQInputOf C) : S.X ⟶ (letI := S.j; (S.F.obj (op S.i)).obj S.i) := letI := S.j; Wedge.IsLimit.lift S.h S.f S.w ≫ S.A.ι S.i
open Classical in
noncomputable abbrev JFWeLiCoMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWeLiCoMQInputOf C) : S.X ⟶ (letI := S.j; (S.F.obj (op S.i)).obj S.i) := letI := S.j; S.f S.i
end WedgeLiftComponents
section SetLimitSectionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeLiSecCQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  x : limit F
  i : C
abbrev JFSeLiSecCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeLiSecCQData C
open Classical in
noncomputable abbrev JFSeLiSecCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeLiSecCQInputOf C) : Prop := (Limits.Types.limitEquivSections S.F S.x).val S.i = limit.π S.F S.i S.x
end SetLimitSectionComponents
section WidePullbackConeComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiPlCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : C
  W : C
  Y : I → C
  f : ∀ i, Y i ⟶ X
  b : W ⟶ X
  p : ∀ i, W ⟶ Y i
  w : ∀ i, p i ≫ f i = b
  j : I
abbrev JFWiPlCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiPlCoCpQData C
open Classical in
noncomputable abbrev JFWiPlCoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiPlCoCpQInputOf C) : S.W ⟶ S.Y S.j := WidePullbackCone.π (WidePullbackCone.mk S.b S.p S.w) S.j
open Classical in
noncomputable abbrev JFWiPlCoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiPlCoCpQInputOf C) : S.W ⟶ S.Y S.j := S.p S.j
end WidePullbackConeComponents
section IdempotentCoforkSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdCoSkQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  f : X ⟶ X
  h : f ≫ f = f
  A : Cofork (𝟙 X) f
  p : IsColimit A
abbrev JFIdCoSkQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIdCoSkQData C
open Classical in
noncomputable abbrev JFIdCoSkQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIdCoSkQInputOf C) : S.A.pt ⟶ S.A.pt := (splitEpiOfIdempotentOfIsColimitCofork C S.h S.p).section_ ≫ S.A.π
open Classical in
noncomputable abbrev JFIdCoSkQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIdCoSkQInputOf C) : S.A.pt ⟶ S.A.pt := 𝟙 S.A.pt
end IdempotentCoforkSections
section ZeroMapMonoFactorisations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeMoFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  [h : HasZeroObject C]
  X : C
  Y : C
abbrev JFZeMoFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeMoFaQData C
open Classical in
noncomputable abbrev JFZeMoFaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeMoFaQInputOf C) : S.X ⟶ S.Y := letI := S.z; letI := S.h; let F := monoFactorisationZero S.X S.Y; F.e ≫ F.m
open Classical in
noncomputable abbrev JFZeMoFaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeMoFaQInputOf C) : S.X ⟶ S.Y := letI := S.z; 0
end ZeroMapMonoFactorisations
section InitialLimitVertexEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInLiVtQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  X : J
  h : IsInitial X
  A : Cone F
  i : J
abbrev JFInLiVtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInLiVtQData C
open Classical in
noncomputable abbrev JFInLiVtQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInLiVtQInputOf C) : (letI := S.j; S.A.pt) ⟶ (letI := S.j; S.F.obj S.i) := letI := S.j; (limitOfDiagramInitial S.h S.F).lift S.A ≫ (coneOfDiagramInitial S.h S.F).π.app S.i
open Classical in
noncomputable abbrev JFInLiVtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInLiVtQInputOf C) : (letI := S.j; S.A.pt) ⟶ (letI := S.j; S.F.obj S.i) := letI := S.j; S.A.π.app S.i
end InitialLimitVertexEvaluation
section TerminalColimitVertexEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeCoVtQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  X : J
  h : IsTerminal X
  A : Cocone F
  i : J
abbrev JFTeCoVtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeCoVtQData C
open Classical in
noncomputable abbrev JFTeCoVtQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeCoVtQInputOf C) : (letI := S.j; S.F.obj S.i) ⟶ (letI := S.j; S.A.pt) := letI := S.j; (coconeOfDiagramTerminal S.h S.F).ι.app S.i ≫ (colimitOfDiagramTerminal S.h S.F).desc S.A
open Classical in
noncomputable abbrev JFTeCoVtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeCoVtQInputOf C) : (letI := S.j; S.F.obj S.i) ⟶ (letI := S.j; S.A.pt) := letI := S.j; S.A.ι.app S.i
end TerminalColimitVertexEvaluation
section TerminalLimitVertexEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCoVtQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  X : J
  h : IsTerminal X
  [r : ∀ i j (f : i ⟶ j), IsIso (F.map f)]
  A : Cone F
  i : J
abbrev JFInCoVtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCoVtQData C
open Classical in
noncomputable abbrev JFInCoVtQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCoVtQInputOf C) : (letI := S.j; S.A.pt) ⟶ (letI := S.j; S.F.obj S.i) := letI := S.j; letI := S.r; (limitOfDiagramTerminal S.h S.F).lift S.A ≫ (coneOfDiagramTerminal S.h S.F).π.app S.i
open Classical in
noncomputable abbrev JFInCoVtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCoVtQInputOf C) : (letI := S.j; S.A.pt) ⟶ (letI := S.j; S.F.obj S.i) := letI := S.j; S.A.π.app S.i
end TerminalLimitVertexEvaluation
section InitialColimitVertexEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeLiVtQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  X : J
  h : IsInitial X
  [r : ∀ i j (f : i ⟶ j), IsIso (F.map f)]
  A : Cocone F
  i : J
abbrev JFTeLiVtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeLiVtQData C
open Classical in
noncomputable abbrev JFTeLiVtQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeLiVtQInputOf C) : (letI := S.j; S.F.obj S.i) ⟶ (letI := S.j; S.A.pt) := letI := S.j; letI := S.r; (coconeOfDiagramInitial S.h S.F).ι.app S.i ≫ (colimitOfDiagramInitial S.h S.F).desc S.A
open Classical in
noncomputable abbrev JFTeLiVtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeLiVtQInputOf C) : (letI := S.j; S.F.obj S.i) ⟶ (letI := S.j; S.A.pt) := letI := S.j; S.A.ι.app S.i
end InitialColimitVertexEvaluation
section FormalCoproductPullbackRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFcPbReQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : FormalCoproduct.{0} C
  Y : FormalCoproduct.{0} C
  Z : FormalCoproduct.{0} C
  T : FormalCoproduct.{0} C
  f : X ⟶ Z
  g : Y ⟶ Z
  pb : ∀ i : Function.Pullback f.f g.f, PullbackCone (f.φ i.1.1 ≫ eqToHom (by rw [i.2])) (g.φ i.1.2)
  h : ∀ i, IsLimit (pb i)
  t : T ⟶ (FormalCoproduct.pullbackCone f g pb).pt
abbrev JFFcPbReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFcPbReQData C
open Classical in
noncomputable abbrev JFFcPbReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFcPbReQInputOf C) : Prop := let e := FormalCoproduct.homPullbackEquiv S.f S.g S.pb S.h S.T; e.symm (e S.t) = S.t
end FormalCoproductPullbackRecovery
section FormalCechAugmentationMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFcCgAmQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasFiniteProducts C]
  X : FormalCoproduct.{0} C
  T : C
  h : IsTerminal T
abbrev JFFcCgAmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFcCgAmQData C
open Classical in
noncomputable abbrev JFFcCgAmQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFcCgAmQInputOf C) : Prop := letI := S.p; (FormalCoproduct.cechIsoAugmentedCechNerve S.X S.h).hom.right = 𝟙 _
end FormalCechAugmentationMaps
section FormalCoproductCochainValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFcCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [h : HasProducts.{0} C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : SimplicialObject (FormalCoproduct.{0} D)
  P : Dᵒᵖ ⥤ C
  n : ℕ
abbrev JFFcCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFcCoVlQData C
open Classical in
noncomputable abbrev JFFcCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFcCoVlQInputOf C) : Prop := letI := S.a; letI := S.h; letI := S.d; ((FormalCoproduct.cochainComplexFunctor (A := C) S.E).obj S.P).X S.n = ((FormalCoproduct.cosimplicialObjectFunctor (A := C) S.E).obj S.P).obj (SimplexCategory.mk S.n)
end FormalCoproductCochainValues
section LocalizationExtensionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoExCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  W : MorphismProperty A
  F : W.Localization ⥤ C
  G : W.Localization ⥤ C
  t : W.Q ⋙ F ⟶ W.Q ⋙ G
  X : W.Localization
abbrev JFLoExCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoExCmQData C
open Classical in
noncomputable abbrev JFLoExCmQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoExCmQInputOf C) : (letI := S.a; S.F.obj S.X) ⟶ (letI := S.a; S.G.obj S.X) := letI := S.a; (Localization.Construction.natTransExtension S.t).app S.X
open Classical in
noncomputable abbrev JFLoExCmQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoExCmQInputOf C) : (letI := S.a; S.F.obj S.X) ⟶ (letI := S.a; S.G.obj S.X) := letI := S.a; Localization.Construction.NatTransExtension.app S.t S.X
end LocalizationExtensionComponents
section LocalizationFormalInverseLaws
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoFoInvLQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
  h : W f
abbrev JFLoFoInvLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoFoInvLQData C
open Classical in
noncomputable abbrev JFLoFoInvLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoFoInvLQInputOf C) : Prop := S.W.Q.map S.f ≫ Localization.Construction.wInv S.f S.h = 𝟙 _
end LocalizationFormalInverseLaws
section ModelLocalizationUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoLoUnCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  L : C ⥤ D
  [h : L.IsLocalization W]
  X : W.Localization
abbrev JFMoLoUnCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoLoUnCQData C
open Classical in
noncomputable abbrev JFMoLoUnCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoLoUnCQInputOf C) : Prop := letI := S.d; letI := S.h; let e := (Localization.equivalenceFromModel S.L S.W).unitIso.app S.X; e.hom ≫ e.inv = 𝟙 _
end ModelLocalizationUnitComponents
section LocalizationStructuredArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoStArRQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  W : MorphismProperty C
  L : C ⥤ A
  M : C ⥤ B
  [h : L.IsLocalization W]
  [k : M.IsLocalization W]
  X : C
  f : StructuredArrow (L.obj X) L
abbrev JFLoStArRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoStArRQData C
open Classical in
noncomputable abbrev JFLoStArRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoStArRQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.h; letI := S.k; let e := Localization.structuredArrowEquiv S.W S.L S.M (X := S.X); e.symm (e S.f) = S.f
end LocalizationStructuredArrowRecovery
section FunctorLocalizationIsoMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuLoIsMQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  W : MorphismProperty A
  L : A ⥤ B
  [l : L.IsLocalization W]
  F : A ⥤ C
  G : A ⥤ C
  P : B ⥤ C
  Q : B ⥤ C
  [h : Localization.Lifting L W F P]
  [k : Localization.Lifting L W G Q]
  e : F ≅ G
  X : B
abbrev JFFuLoIsMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuLoIsMQData C
open Classical in
noncomputable abbrev JFFuLoIsMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuLoIsMQInputOf C) : (letI := S.b; S.P.obj S.X) ⟶ (letI := S.b; S.Q.obj S.X) := letI := S.a; letI := S.b; letI := S.l; letI := S.h; letI := S.k; (Localization.liftNatIso S.L S.W S.F S.G S.P S.Q S.e).hom.app S.X
open Classical in
noncomputable abbrev JFFuLoIsMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuLoIsMQInputOf C) : (letI := S.b; S.P.obj S.X) ⟶ (letI := S.b; S.Q.obj S.X) := letI := S.a; letI := S.b; letI := S.l; letI := S.h; letI := S.k; (Localization.liftNatTrans S.L S.W S.F S.G S.P S.Q S.e.hom).app S.X
end FunctorLocalizationIsoMaps
section BifunctorLocalizationIsoMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiLoIsMQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  W : MorphismProperty A
  L : A ⥤ B
  [l : L.IsLocalization W]
  D : Type
  E : Type
  [c : Leanify.Types.SmallCategory D]
  [d : Leanify.Types.SmallCategory E]
  V : MorphismProperty D
  M : D ⥤ E
  [m : M.IsLocalization V]
  [u : W.ContainsIdentities]
  [v : V.ContainsIdentities]
  F : A ⥤ D ⥤ C
  G : A ⥤ D ⥤ C
  P : B ⥤ E ⥤ C
  Q : B ⥤ E ⥤ C
  [h : Localization.Lifting₂ L M W V F P]
  [k : Localization.Lifting₂ L M W V G Q]
  e : F ≅ G
  X : B
  Y : E
abbrev JFBiLoIsMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiLoIsMQData C
open Classical in
noncomputable abbrev JFBiLoIsMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiLoIsMQInputOf C) : (letI := S.b; letI := S.d; (S.P.obj S.X).obj S.Y) ⟶ (letI := S.b; letI := S.d; (S.Q.obj S.X).obj S.Y) := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.l; letI := S.m; letI := S.u; letI := S.v; letI := S.h; letI := S.k; (Localization.lift₂NatIso S.L S.M S.W S.V S.F S.G S.P S.Q S.e).hom.app S.X |>.app S.Y
open Classical in
noncomputable abbrev JFBiLoIsMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiLoIsMQInputOf C) : (letI := S.b; letI := S.d; (S.P.obj S.X).obj S.Y) ⟶ (letI := S.b; letI := S.d; (S.Q.obj S.X).obj S.Y) := letI := S.a; letI := S.b; letI := S.c; letI := S.d; letI := S.l; letI := S.m; letI := S.u; letI := S.v; letI := S.h; letI := S.k; (Localization.lift₂NatTrans S.L S.M S.W S.V S.F S.G S.P S.Q S.e.hom).app S.X |>.app S.Y
end BifunctorLocalizationIsoMaps
section GrothendieckTensorTransposes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrTeTsQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [h : IsGrothendieckAbelian.{0} C]
  G : C
  X : C
  M : ModuleCat (CategoryTheory.End G)ᵐᵒᵖ
  f : (IsGrothendieckAbelian.tensorObj G).obj M ⟶ X
abbrev JFGrTeTsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrTeTsQData C
open Classical in
noncomputable abbrev JFGrTeTsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrTeTsQInputOf C) : Prop := letI := S.a; letI := S.h; let e := (IsGrothendieckAbelian.tensorObjPreadditiveCoyonedaObjAdjunction S.G).homEquiv S.M S.X; let f : (IsGrothendieckAbelian.tensorObj S.G).obj S.M ⟶ S.X := S.f; e.symm (e f) = f
end GrothendieckTensorTransposes
section GrothendieckPullbackCoconeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrPbCcLQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [h : IsGrothendieckAbelian.{0} C]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  Y : J ⥤ C
  X : C
  B : Cocone Y
  [m : Mono B.ι]
  z : X ⟶ B.pt
  k : J
abbrev JFGrPbCcLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrPbCcLQData C
open Classical in
noncomputable abbrev JFGrPbCcLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrPbCcLQInputOf C) : (letI := S.a; letI := S.h; letI := S.j; (pullback S.B.ι ((Functor.const S.J).map S.z)).obj S.k) ⟶ S.X := letI := S.a; letI := S.h; letI := S.j; colimit.ι (pullback S.B.ι ((Functor.const S.J).map S.z)) S.k ≫ IsGrothendieckAbelian.IsPresentable.surjectivity.f (c := S.B) S.z
open Classical in
noncomputable abbrev JFGrPbCcLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrPbCcLQInputOf C) : (letI := S.a; letI := S.h; letI := S.j; (pullback S.B.ι ((Functor.const S.J).map S.z)).obj S.k) ⟶ S.X := letI := S.a; letI := S.h; letI := S.j; letI := S.m; ((IsGrothendieckAbelian.IsPresentable.surjectivity.F (c := S.B) S.z).obj S.k).obj.hom
end GrothendieckPullbackCoconeLegs
section GrothendieckKernelCoconeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrKeCcLQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [h : IsGrothendieckAbelian.{0} C]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  Y : J ⥤ C
  X : C
  i : J
  z : X ⟶ Y.obj i
  k : Under i
abbrev JFGrKeCcLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrKeCcLQData C
open Classical in
noncomputable abbrev JFGrKeCcLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrKeCcLQInputOf C) : (letI := S.a; letI := S.h; letI := S.j; (kernel (IsGrothendieckAbelian.IsPresentable.injectivity₀.g (Y := S.Y) (j₀ := S.i) S.z)).obj S.k) ⟶ S.X := letI := S.a; letI := S.h; letI := S.j; colimit.ι (kernel (IsGrothendieckAbelian.IsPresentable.injectivity₀.g (Y := S.Y) (j₀ := S.i) S.z)) S.k ≫ IsGrothendieckAbelian.IsPresentable.injectivity₀.f (Y := S.Y) (j₀ := S.i) S.z
open Classical in
noncomputable abbrev JFGrKeCcLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrKeCcLQInputOf C) : (letI := S.a; letI := S.h; letI := S.j; (kernel (IsGrothendieckAbelian.IsPresentable.injectivity₀.g (Y := S.Y) (j₀ := S.i) S.z)).obj S.k) ⟶ S.X := letI := S.a; letI := S.h; letI := S.j; ((IsGrothendieckAbelian.IsPresentable.injectivity₀.F (Y := S.Y) (j₀ := S.i) S.z).obj S.k).obj.hom
end GrothendieckKernelCoconeLegs
section TransfiniteSquareRestrictionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrSqRsMQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [o : LinearOrder J]
  [b : OrderBot J]
  F : J ⥤ C
  A : Cocone F
  X : C
  Y : C
  p : X ⟶ Y
  f : F.obj ⊥ ⟶ X
  g : A.pt ⟶ Y
  j : J
  B : HasLiftingProperty.transfiniteComposition.SqStruct A p f g j
  i : J
  a : i ⟶ j
abbrev JFTrSqRsMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrSqRsMQData C
open Classical in
noncomputable abbrev JFTrSqRsMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrSqRsMQInputOf C) : (letI := S.o; S.F.obj S.i) ⟶ S.X := letI := S.o; letI := S.b; (S.B.map S.a).f'
open Classical in
noncomputable abbrev JFTrSqRsMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrSqRsMQInputOf C) : (letI := S.o; S.F.obj S.i) ⟶ S.X := letI := S.o; letI := S.b; S.F.map S.a ≫ S.B.f'
end TransfiniteSquareRestrictionMaps
section TransfiniteLimitStageFillers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrLiStFQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [o : LinearOrder J]
  [b : OrderBot J]
  F : J ⥤ C
  A : Cocone F
  X : C
  Y : C
  p : X ⟶ Y
  f : F.obj ⊥ ⟶ X
  g : A.pt ⟶ Y
  j : J
  [c : F.IsWellOrderContinuous]
  h : Order.IsSuccLimit j
  B : ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙ HasLiftingProperty.transfiniteComposition.sqFunctor A p f g).sections
abbrev JFTrLiStFQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrLiStFQData C
open Classical in
noncomputable abbrev JFTrLiStFQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLiStFQInputOf C) : (letI := S.o; S.F.obj S.j) ⟶ S.X := letI := S.o; letI := S.b; letI := S.c; (HasLiftingProperty.transfiniteComposition.wellOrderInductionData.lift S.h S.B).f'
open Classical in
noncomputable abbrev JFTrLiStFQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrLiStFQInputOf C) : (letI := S.o; S.F.obj S.j) ⟶ S.X := letI := S.o; letI := S.b; letI := S.c; HasLiftingProperty.transfiniteComposition.wellOrderInductionData.liftHom S.h S.B
end TransfiniteLimitStageFillers
section MonPointwiseUnitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoPtUnNQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory D]
  X : CategoryTheory.Mon (C ⥤ D)
  Y : CategoryTheory.Mon (C ⥤ D)
  f : X ⟶ Y
abbrev JFMoPtUnNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoPtUnNQData C
open Classical in
noncomputable abbrev JFMoPtUnNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoPtUnNQInputOf C) : Prop := letI := S.d; letI := S.m; let e := (Monoidal.MonFunctorCategoryEquivalence.unitIso (C := C) (D := S.D)).hom; S.f ≫ e.app S.Y = e.app S.X ≫ Monoidal.MonFunctorCategoryEquivalence.inverse.map (Monoidal.MonFunctorCategoryEquivalence.functor.map S.f)
end MonPointwiseUnitNaturality
section MonPointwiseCounitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoPtCuNQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory D]
  X : C ⥤ CategoryTheory.Mon D
  Y : C ⥤ CategoryTheory.Mon D
  f : X ⟶ Y
abbrev JFMoPtCuNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoPtCuNQData C
open Classical in
noncomputable abbrev JFMoPtCuNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoPtCuNQInputOf C) : Prop := letI := S.d; letI := S.m; let e := (Monoidal.MonFunctorCategoryEquivalence.counitIso (C := C) (D := S.D)).hom; Monoidal.MonFunctorCategoryEquivalence.functor.map (Monoidal.MonFunctorCategoryEquivalence.inverse.map S.f) ≫ e.app S.Y = e.app S.X ≫ S.f
end MonPointwiseCounitNaturality
section CommMonPointwiseUnitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmPtUnNQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory D]
  [b : BraidedCategory D]
  X : CategoryTheory.CommMon (C ⥤ D)
  Y : CategoryTheory.CommMon (C ⥤ D)
  f : X ⟶ Y
abbrev JFCmPtUnNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmPtUnNQData C
open Classical in
noncomputable abbrev JFCmPtUnNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmPtUnNQInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.b; let e := (Monoidal.CommMonFunctorCategoryEquivalence.unitIso (C := C) (D := S.D)).hom; S.f ≫ e.app S.Y = e.app S.X ≫ Monoidal.CommMonFunctorCategoryEquivalence.inverse.map (Monoidal.CommMonFunctorCategoryEquivalence.functor.map S.f)
end CommMonPointwiseUnitNaturality
section CommMonPointwiseCounitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmPtCuNQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory D]
  [b : BraidedCategory D]
  X : C ⥤ CategoryTheory.CommMon D
  Y : C ⥤ CategoryTheory.CommMon D
  f : X ⟶ Y
abbrev JFCmPtCuNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmPtCuNQData C
open Classical in
noncomputable abbrev JFCmPtCuNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmPtCuNQInputOf C) : Prop := letI := S.d; letI := S.m; letI := S.b; let e := (Monoidal.CommMonFunctorCategoryEquivalence.counitIso (C := C) (D := S.D)).hom; Monoidal.CommMonFunctorCategoryEquivalence.functor.map (Monoidal.CommMonFunctorCategoryEquivalence.inverse.map S.f) ≫ e.app S.Y = e.app S.X ≫ S.f
end CommMonPointwiseCounitNaturality
section ComonPointwiseCounitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPtCuNQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory D]
  X : C ⥤ CategoryTheory.Comon D
  Y : C ⥤ CategoryTheory.Comon D
  f : X ⟶ Y
abbrev JFCoPtCuNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPtCuNQData C
open Classical in
noncomputable abbrev JFCoPtCuNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPtCuNQInputOf C) : Prop := letI := S.d; letI := S.m; let test := fun (F : (C ⥤ CategoryTheory.Comon S.D) ⥤ (C ⥤ CategoryTheory.Comon S.D)) (e : F ≅ 𝟭 _) => F.map S.f ≫ e.hom.app S.Y = e.hom.app S.X ≫ S.f; test _ (Monoidal.ComonFunctorCategoryEquivalence.counitIso (C := C) (D := S.D))
end ComonPointwiseCounitNaturality
section InternalMonoidCounitCarriers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInMoCuCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : CategoryTheory.Mon C
abbrev JFInMoCuCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInMoCuCrQData C
open Classical in
noncomputable abbrev JFInMoCuCrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInMoCuCrQInputOf C) : (letI := S.m; S.X.X) ⟶ (letI := S.m; S.X.X) := letI := S.m; (CategoryTheory.Mon.EquivLaxMonoidalFunctorPUnit.counitIsoAux.{0,0,0} C S.X).hom
open Classical in
noncomputable abbrev JFInMoCuCrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInMoCuCrQInputOf C) : (letI := S.m; S.X.X) ⟶ (letI := S.m; S.X.X) := letI := S.m; 𝟙 S.X.X
end InternalMonoidCounitCarriers
section RestrictedModuleObjectMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReMoObMQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [m : MonoidalCategory D]
  [a : MonoidalCategory.MonoidalLeftAction D C]
  A : D
  B : D
  [u : MonObj A]
  [v : MonObj B]
  f : A ⟶ B
  [h : IsMonHom f]
  X : CategoryTheory.Mod C B
  Y : CategoryTheory.Mod C B
  g : X ⟶ Y
abbrev JFReMoObMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReMoObMQData C
open Classical in
noncomputable abbrev JFReMoObMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReMoObMQInputOf C) : (letI := S.d; letI := S.m; letI := S.a; letI := S.v; S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.a; letI := S.v; S.Y.X) := letI := S.d; letI := S.m; letI := S.a; letI := S.u; letI := S.v; letI := S.h; ((CategoryTheory.Mod.comap (D := C) S.f).map S.g).hom
open Classical in
noncomputable abbrev JFReMoObMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReMoObMQInputOf C) : (letI := S.d; letI := S.m; letI := S.a; letI := S.v; S.X.X) ⟶ (letI := S.d; letI := S.m; letI := S.a; letI := S.v; S.Y.X) := letI := S.d; letI := S.m; letI := S.a; letI := S.v; S.g.hom
end RestrictedModuleObjectMaps
section FirstProductLocalizationLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiPrLoLQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  W : MorphismProperty A
  V : MorphismProperty B
  [v : V.ContainsIdentities]
  F : A × B ⥤ C
  h : (W.prod V).IsInvertedBy F
abbrev JFFiPrLoLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiPrLoLQData C
open Classical in
noncomputable abbrev JFFiPrLoLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiPrLoLQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.v; S.W.Q ⋙ Localization.StrictUniversalPropertyFixedTarget.prodLift₁ S.F S.h = Functor.curry.obj S.F
end FirstProductLocalizationLifts
section CoyonedaWeightProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoWtPQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  X : J
  Y : J
  f : X ⟶ Y
abbrev JFCoYoWtPQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoWtPQData C
open Classical in
noncomputable abbrev JFCoYoWtPQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoWtPQInputOf C) : (letI := S.j; S.F.obj S.X) ⟶ (letI := S.j; S.F.obj S.Y) := letI := S.j; WeightedCone.π (WeightedCone.coyoneda S.F S.X) (j := S.Y) S.f
open Classical in
noncomputable abbrev JFCoYoWtPQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoWtPQInputOf C) : (letI := S.j; S.F.obj S.X) ⟶ (letI := S.j; S.F.obj S.Y) := letI := S.j; S.F.map S.f
end CoyonedaWeightProjections
section FiberwiseCoconeLegRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiCcLgRQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  F : A ⥤ Cat.{0,0}
  [h : ∀ X, HasColimitsOfShape (F.obj X) C]
  G : Grothendieck F ⥤ C
  B : Cocone G
  X : Grothendieck F
abbrev JFFiCcLgRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiCcLgRQData C
open Classical in
noncomputable abbrev JFFiCcLgRQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiCcLgRQInputOf C) : (letI := S.a; S.G.obj S.X) ⟶ (letI := S.a; S.B.pt) := letI := S.a; letI := S.h; (coconeOfCoconeFiberwiseColimit (coconeFiberwiseColimitOfCocone S.B)).ι.app S.X
open Classical in
noncomputable abbrev JFFiCcLgRQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiCcLgRQInputOf C) : (letI := S.a; S.G.obj S.X) ⟶ (letI := S.a; S.B.pt) := letI := S.a; S.B.ι.app S.X
end FiberwiseCoconeLegRecovery
section FiberwiseColimitLimitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiCoLiNQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  J : Type
  [a : Leanify.Types.SmallCategory A]
  [j : Leanify.Types.SmallCategory J]
  F : A ⥤ Cat.{0,0}
  [h : ∀ X, HasColimitsOfShape (F.obj X) C]
  [k : HasLimitsOfShape J C]
  [p : ∀ X, PreservesLimitsOfShape J (colim (J := F.obj X) (C := C))]
  K : J ⥤ Grothendieck F ⥤ C
  X : A
  Y : A
  f : X ⟶ Y
abbrev JFFiCoLiNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiCoLiNQData C
open Classical in
noncomputable abbrev JFFiCoLiNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiCoLiNQInputOf C) : Prop := letI := S.a; letI := S.j; letI := S.h; letI := S.k; letI := S.p; let e := (fiberwiseColimitLimitIso S.K).hom; (fiberwiseColimit (limit S.K)).map S.f ≫ e.app S.Y = e.app S.X ≫ (limit (S.K ⋙ fiberwiseColim S.F C)).map S.f
end FiberwiseColimitLimitNaturality
section FullyFaithfulResolutionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuFaReCQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  W : MorphismProperty A
  V : MorphismProperty C
  P : LocalizerMorphism W V
  [h : P.functor.Full]
  [k : P.functor.Faithful]
  R : C ⥤ A
  u : 𝟭 C ⟶ R ⋙ P.functor
  X : A
abbrev JFFuFaReCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuFaReCQData C
open Classical in
noncomputable abbrev JFFuFaReCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuFaReCQInputOf C) : (letI := S.a; S.P.functor.obj S.X) ⟶ (letI := S.a; S.P.functor.obj (S.R.obj (S.P.functor.obj S.X))) := letI := S.a; letI := S.h; letI := S.k; S.P.functor.map ((LocalizerMorphism.functorialRightResolutions.ι (Φ := S.P) S.u).app S.X)
open Classical in
noncomputable abbrev JFFuFaReCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuFaReCQInputOf C) : (letI := S.a; S.P.functor.obj S.X) ⟶ (letI := S.a; S.P.functor.obj (S.R.obj (S.P.functor.obj S.X))) := letI := S.a; S.u.app (S.P.functor.obj S.X)
end FullyFaithfulResolutionComponents
section RightResolutionDownwardArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiReDoAQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  W : MorphismProperty A
  V : MorphismProperty B
  P : LocalizerMorphism W V
  L : B ⥤ C
  [h : L.IsLocalization V]
  X : B
  Y : C
  g : L.obj X ⟶ Y
  R : P.RightResolution X
abbrev JFRiReDoAQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiReDoAQData C
open Classical in
noncomputable abbrev JFRiReDoAQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiReDoAQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.h; let z := (LocalizerMorphism.IsRightDerivabilityStructure.Constructor.fromRightResolution S.P S.L S.g).obj S.R; S.L.map S.R.w ≫ z.hom.right = S.g
end RightResolutionDownwardArrows
section BeckAlgebraProjectionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBeAlPrMQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : T.Algebra
abbrev JFBeAlPrMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBeAlPrMQData C
open Classical in
noncomputable abbrev JFBeAlPrMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeAlPrMQInputOf C) : S.T.obj S.X.A ⟶ S.X.A := (CategoryTheory.Monad.beckAlgebraCofork S.X).π.f
open Classical in
noncomputable abbrev JFBeAlPrMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeAlPrMQInputOf C) : S.T.obj S.X.A ⟶ S.X.A := (CategoryTheory.Monad.FreeCoequalizer.π S.X).f
end BeckAlgebraProjectionMaps
section SplitBeckCoforkDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpBeCoDQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : T.Algebra
abbrev JFSpBeCoDQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpBeCoDQData C
open Classical in
noncomputable abbrev JFSpBeCoDQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpBeCoDQInputOf C) : S.X.A ⟶ S.X.A := (CategoryTheory.Monad.beckCoequalizer S.X).desc (CategoryTheory.Monad.beckSplitCoequalizer S.X).asCofork
open Classical in
noncomputable abbrev JFSpBeCoDQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpBeCoDQInputOf C) : S.X.A ⟶ S.X.A := 𝟙 S.X.A
end SplitBeckCoforkDescent
section BeckAlgebraUniversalDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBeAlUnDQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : T.Algebra
  B : Cofork (CategoryTheory.Monad.FreeCoequalizer.topMap X) (CategoryTheory.Monad.FreeCoequalizer.bottomMap X)
abbrev JFBeAlUnDQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBeAlUnDQData C
open Classical in
noncomputable abbrev JFBeAlUnDQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeAlUnDQInputOf C) : Prop := (CategoryTheory.Monad.beckAlgebraCofork S.X).π ≫ (CategoryTheory.Monad.beckAlgebraCoequalizer S.X).desc S.B = S.B.π
end BeckAlgebraUniversalDescent
section ComparisonAdjointTransposeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCpAdTrRQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  e : F ⊣ G
  A : e.toMonad.Algebra
  [h : HasCoequalizer (F.map A.a) (e.counit.app (F.obj A.A))]
  B : D
  f : CategoryTheory.Monad.MonadicityInternal.comparisonLeftAdjointObj e A ⟶ B
abbrev JFCpAdTrRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCpAdTrRQData C
open Classical in
noncomputable abbrev JFCpAdTrRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCpAdTrRQInputOf C) : Prop := letI := S.d; letI := S.h; let b := CategoryTheory.Monad.MonadicityInternal.comparisonLeftAdjointHomEquiv S.e S.A S.B; b.symm (b S.f) = S.f
end ComparisonAdjointTransposeRecovery
section ComparisonUnitCoforkDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCpUnCoDQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  e : F ⊣ G
  A : e.toMonad.Algebra
  [h : HasCoequalizer (F.map A.a) (e.counit.app (F.obj A.A))]
  [k : PreservesColimit (parallelPair (F.map A.a) (e.counit.app (F.obj A.A))) G]
abbrev JFCpUnCoDQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCpUnCoDQData C
open Classical in
noncomputable abbrev JFCpUnCoDQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCpUnCoDQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.k; (CategoryTheory.Monad.MonadicityInternal.unitColimitOfPreservesCoequalizer (adj := S.e) S.A).desc (CategoryTheory.Monad.MonadicityInternal.unitCofork (adj := S.e) S.A) = 𝟙 _
end ComparisonUnitCoforkDescent
section MonadAlgebraIdentityComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoAlIdCQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : T.Algebra
  Y : T.Algebra
  f : CategoryTheory.Monad.Algebra.Hom X Y
abbrev JFMoAlIdCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoAlIdCQData C
open Classical in
noncomputable abbrev JFMoAlIdCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoAlIdCQInputOf C) : S.X.A ⟶ S.Y.A := (CategoryTheory.Monad.Algebra.Hom.comp (CategoryTheory.Monad.Algebra.Hom.id S.X) S.f).f
open Classical in
noncomputable abbrev JFMoAlIdCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoAlIdCQInputOf C) : S.X.A ⟶ S.Y.A := S.f.f
end MonadAlgebraIdentityComposites
section ComonadCoalgebraIdentityComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmCoIdCQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Comonad C
  X : T.Coalgebra
  Y : T.Coalgebra
  f : CategoryTheory.Comonad.Coalgebra.Hom X Y
abbrev JFCmCoIdCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmCoIdCQData C
open Classical in
noncomputable abbrev JFCmCoIdCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCoIdCQInputOf C) : S.X.A ⟶ S.Y.A := (CategoryTheory.Comonad.Coalgebra.Hom.comp (CategoryTheory.Comonad.Coalgebra.Hom.id S.X) S.f).f
open Classical in
noncomputable abbrev JFCmCoIdCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmCoIdCQInputOf C) : S.X.A ⟶ S.Y.A := S.f.f
end ComonadCoalgebraIdentityComposites
section MatchingFamilyRefinementComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaFaRfCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  FC : D → D → Type
  CC : D → Type
  [l : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory.{0} D FC]
  J : GrothendieckTopology C
  P : Cᵒᵖ ⥤ D
  X : C
  T : J.Cover X
  x : Meq P T
  U : J.Cover X
  e : U ⟶ T
  I : U.Arrow
abbrev JFMaFaRfCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaFaRfCQData C
open Classical in
noncomputable abbrev JFMaFaRfCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaFaRfCQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.c; S.x.refine S.e S.I = S.x ⟨S.I.Y, S.I.f, (leOfHom S.e) _ S.I.hf⟩
end MatchingFamilyRefinementComponents
section MatchingFamilyPullbackComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaFaPbCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  FC : D → D → Type
  CC : D → Type
  [l : ∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [c : ConcreteCategory.{0} D FC]
  J : GrothendieckTopology C
  P : Cᵒᵖ ⥤ D
  X : C
  T : J.Cover X
  x : Meq P T
  Y : C
  f : Y ⟶ X
  I : ((J.pullback f).obj T).Arrow
abbrev JFMaFaPbCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaFaPbCQData C
open Classical in
noncomputable abbrev JFMaFaPbCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaFaPbCQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.c; S.x.pullback S.f S.I = S.x ⟨S.I.Y, S.I.f ≫ S.f, S.I.hf⟩
end MatchingFamilyPullbackComponents
section SubobjectRepresentativeJoins
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuReJoQData (C : Type) [Leanify.Types.SmallCategory C] where
  [i : HasImages C]
  [b : HasBinaryCoproducts C]
  X : C
  A : MonoOver X
  B : MonoOver X
abbrev JFSuReJoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuReJoQData C
open Classical in
noncomputable abbrev JFSuReJoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuReJoQInputOf C) : Prop := letI := S.i; letI := S.b; let U := (MonoOver.sup.obj S.A).obj S.B; (MonoOver.leSupLeft S.A S.B).hom.left ≫ U.arrow = S.A.arrow ∧ (MonoOver.leSupRight S.A S.B).hom.left ≫ U.arrow = S.B.arrow
end SubobjectRepresentativeJoins
section SubobjectRepresentativeReassembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuReReAQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : MonoOver X
abbrev JFSuReReAQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuReReAQData C
open Classical in
noncomputable abbrev JFSuReReAQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuReReAQInputOf C) : S.A.obj.left ⟶ S.A.obj.left := (MonoOver.mkArrowIso S.A).hom.hom.left
open Classical in
noncomputable abbrev JFSuReReAQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuReReAQInputOf C) : S.A.obj.left ⟶ S.A.obj.left := 𝟙 S.A.obj.left
end SubobjectRepresentativeReassembly
section MonoOverIdComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMnOvIdCQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : MonoOver X
abbrev JFMnOvIdCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMnOvIdCQData C
open Classical in
noncomputable abbrev JFMnOvIdCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnOvIdCQInputOf C) : S.A.obj.left ⟶ S.A.obj.left := ((MonoOver.mapId S.X).hom.app S.A).hom.left
open Classical in
noncomputable abbrev JFMnOvIdCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnOvIdCQInputOf C) : S.A.obj.left ⟶ S.A.obj.left := 𝟙 S.A.obj.left
end MonoOverIdComponents
section MonoOverCompComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMnOvCpCQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : MonoOver X
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  [u : Mono f]
  [v : Mono g]
abbrev JFMnOvCpCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMnOvCpCQData C
open Classical in
noncomputable abbrev JFMnOvCpCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnOvCpCQInputOf C) : S.A.obj.left ⟶ S.A.obj.left := letI := S.u; letI := S.v; ((MonoOver.mapComp S.f S.g).hom.app S.A).hom.left
open Classical in
noncomputable abbrev JFMnOvCpCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnOvCpCQInputOf C) : S.A.obj.left ⟶ S.A.obj.left := 𝟙 S.A.obj.left
end MonoOverCompComponents
section SubobjectForgetfulRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFoReQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : MonoOver X
  B : MonoOver X
  f : A ⟶ B
abbrev JFSuFoReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFoReQData C
open Classical in
noncomputable abbrev JFSuFoReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFoReQInputOf C) : Prop := (MonoOver.fullyFaithfulForget S.X).preimage ((MonoOver.forget S.X).map S.f) = S.f
end SubobjectForgetfulRecovery
section MonomorphismImageCounits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoImCuQData (C : Type) [Leanify.Types.SmallCategory C] where
  [i : HasImages C]
  X : C
  A : MonoOver X
abbrev JFMoImCuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoImCuQData C
open Classical in
noncomputable abbrev JFMoImCuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoImCuQInputOf C) : Prop := letI := S.i; ((MonoOver.forgetImage (X := S.X)).hom.app S.A) = (MonoOver.imageForgetAdj (X := S.X)).counit.app S.A
end MonomorphismImageCounits
section ImagePullbackTransposeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFImPbTsQData (C : Type) [Leanify.Types.SmallCategory C] where
  [i : HasImages C]
  [p : HasPullbacks C]
  X : C
  Y : C
  f : X ⟶ Y
  A : MonoOver X
  B : MonoOver Y
  g : (MonoOver.«exists» f).obj A ⟶ B
abbrev JFImPbTsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFImPbTsQData C
open Classical in
noncomputable abbrev JFImPbTsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImPbTsQInputOf C) : Prop := letI := S.i; letI := S.p; let e := (MonoOver.existsPullbackAdj S.f).homEquiv S.A S.B; e.symm (e S.g) = S.g
end ImagePullbackTransposeRecovery
section MonicDirectImageNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMnDrImNQData (C : Type) [Leanify.Types.SmallCategory C] where
  [i : HasImages C]
  X : C
  Y : C
  f : X ⟶ Y
  [p : Mono f]
  A : MonoOver X
  B : MonoOver X
  t : A ⟶ B
abbrev JFMnDrImNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMnDrImNQData C
open Classical in
noncomputable abbrev JFMnDrImNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnDrImNQInputOf C) : Prop := letI := S.i; letI := S.p; let e := (MonoOver.existsIsoMap S.f).hom; (MonoOver.«exists» S.f).map S.t ≫ e.app S.B = e.app S.A ≫ (MonoOver.map S.f).map S.t
end MonicDirectImageNaturality
section CompositeDirectImageNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDrImNQData (C : Type) [Leanify.Types.SmallCategory C] where
  [i : HasImages C]
  X : C
  Y : C
  f : X ⟶ Y
  [p : HasPullbacks C]
  Z : C
  g : Y ⟶ Z
  A : MonoOver X
  B : MonoOver X
  t : A ⟶ B
abbrev JFCoDrImNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDrImNQData C
open Classical in
noncomputable abbrev JFCoDrImNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDrImNQInputOf C) : Prop := letI := S.i; letI := S.p; let e := (MonoOver.existsComp S.f S.g).hom; (MonoOver.«exists» (S.f ≫ S.g)).map S.t ≫ e.app S.B = e.app S.A ≫ (MonoOver.«exists» S.f ⋙ MonoOver.«exists» S.g).map S.t
end CompositeDirectImageNaturality
section DirectImageStrongFactorisations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDrImStFQData (C : Type) [Leanify.Types.SmallCategory C] where
  [i : HasStrongEpiMonoFactorisations C]
  X : C
  Y : C
  Z : C
  A : MonoOver X
  f : X ⟶ Y
  e : A.obj.left ⟶ Z
  m : Z ⟶ Y
  [h : StrongEpi e]
  [k : Mono m]
  w : e ≫ m = A.arrow ≫ f
abbrev JFDrImStFQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDrImStFQData C
open Classical in
noncomputable abbrev JFDrImStFQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDrImStFQInputOf C) : Prop := letI := S.i; letI := S.h; letI := S.k; MonoOver.existsObjIso S.f S.A S.e S.m S.w = MonoOver.imageObjIso (Over.mk (S.A.arrow ≫ S.f)) S.e S.m S.w
end DirectImageStrongFactorisations
section LaxBetweenOplaxVerticalComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxBtOpVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  H : OplaxFunctor C D
  u : Oplax.LaxTrans F G
  v : Oplax.LaxTrans G H
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLxBtOpVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxBtOpVQData C
open Classical in
noncomputable abbrev JFLxBtOpVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxBtOpVQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.vComp S.u S.v).app S.X = S.u.vCompApp S.v S.X ∧ (Oplax.LaxTrans.vComp S.u S.v).naturality S.f = S.u.vCompNaturality S.v S.f
end LaxBetweenOplaxVerticalComponents
section OplaxIdentityUnitComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpIdUnCQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
abbrev JFOpIdUnCQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpIdUnCQData C
open Classical in
noncomputable abbrev JFOpIdUnCQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpIdUnCQInputOf C) : Prop := (OplaxFunctor.id C).mapId' (𝟙 S.X) rfl = 𝟙 (𝟙 S.X)
end OplaxIdentityUnitComparison
section OppositeNaturalIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpNaIsCQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  F : A ⥤ C
  G : A ⥤ C
  e : F.op ≅ G.op
  X : A
abbrev JFOpNaIsCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpNaIsCQData C
open Classical in
noncomputable abbrev JFOpNaIsCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpNaIsCQInputOf C) : (letI := S.a; S.G.obj S.X) ⟶ (letI := S.a; S.F.obj S.X) := letI := S.a; (NatIso.removeOp S.e).hom.app S.X
open Classical in
noncomputable abbrev JFOpNaIsCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpNaIsCQInputOf C) : (letI := S.a; S.G.obj S.X) ⟶ (letI := S.a; S.F.obj S.X) := letI := S.a; (S.e.hom.app (op S.X)).unop
end OppositeNaturalIsoComponents
section ReversedNaturalityComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReNaCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  F : A ⥤ C
  G : A ⥤ C
  H : A ⥤ C
  p : ∀ X, F.obj X ⟶ G.obj X
  h : ∀ ⦃X Y : A⦄ (f : Y ⟶ X), p Y ≫ G.map f = F.map f ≫ p X
  q : G ⟶ H
  i : A
abbrev JFReNaCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReNaCpQData C
open Classical in
noncomputable abbrev JFReNaCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReNaCpQInputOf C) : (letI := S.a; S.F.obj S.i) ⟶ (letI := S.a; S.H.obj S.i) := letI := S.a; (NatTrans.vcomp (NatTrans.mk' S.p S.h) S.q).app S.i
open Classical in
noncomputable abbrev JFReNaCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReNaCpQInputOf C) : (letI := S.a; S.F.obj S.i) ⟶ (letI := S.a; S.H.obj S.i) := letI := S.a; S.p S.i ≫ S.q.app S.i
end ReversedNaturalityComposites
section NaturalityPropertyComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNaPrCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  p : ∀ X, F.obj X ⟶ G.obj X
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  h : F.map f ≫ p Y = p X ≫ G.map f
  k : F.map g ≫ p Z = p Y ≫ G.map g
abbrev JFNaPrCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNaPrCoQData C
open Classical in
noncomputable abbrev JFNaPrCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNaPrCoQInputOf C) : Prop := letI := S.d; MorphismProperty.naturalityProperty (F₁ := S.F) (F₂ := S.G) S.p (S.f ≫ S.g)
end NaturalityPropertyComposites
section RestrictedCommaIdentityLaws
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCmIdLQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  X : P.Comma L R Q W
  Y : P.Comma L R Q W
  f : MorphismProperty.Comma.Hom X Y
abbrev JFReCmIdLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCmIdLQData C
open Classical in
noncomputable abbrev JFReCmIdLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCmIdLQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.q; letI := S.w; MorphismProperty.Comma.Hom.comp (MorphismProperty.Comma.id S.X) S.f = S.f
end RestrictedCommaIdentityLaws
section RestrictedArrowComponentWeakening
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReArWkQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  U : MorphismProperty C
  Q : MorphismProperty C
  V : MorphismProperty C
  W : MorphismProperty C
  T : MorphismProperty C
  [q : Q.IsMultiplicative]
  [v : V.IsMultiplicative]
  [w : W.IsMultiplicative]
  [t : T.IsMultiplicative]
  a : P ≤ U
  b : Q ≤ V
  c : W ≤ T
  X : P.Arrow Q W
  Y : P.Arrow Q W
  f : X ⟶ Y
abbrev JFReArWkQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReArWkQData C
open Classical in
noncomputable abbrev JFReArWkQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReArWkQInputOf C) : S.X.left ⟶ S.Y.left := letI := S.q; letI := S.v; letI := S.w; letI := S.t; ((MorphismProperty.Arrow.changeProp S.a S.b S.c).map S.f).left
open Classical in
noncomputable abbrev JFReArWkQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReArWkQInputOf C) : S.X.left ⟶ S.Y.left := letI := S.q; letI := S.v; letI := S.w; letI := S.t; ((MorphismProperty.Comma.changeProp (𝟭 C) (𝟭 C) S.a S.b S.c).map S.f).left
end RestrictedArrowComponentWeakening
section PointwiseFactorizationIntermediates
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtFcInQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  P : MorphismProperty C
  Q : MorphismProperty C
  d : MorphismProperty.FunctorialFactorizationData P Q
  f : Arrow (J ⥤ C)
  i : J
abbrev JFPtFcInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtFcInQData C
open Classical in
noncomputable abbrev JFPtFcInQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtFcInQInputOf C) : Prop := letI := S.j; ((MorphismProperty.FunctorialFactorizationData.functorCategory.Z S.d S.J).obj S.f).obj S.i = (S.d.factorizationData (S.f.hom.app S.i)).Z
end PointwiseFactorizationIntermediates
section RestrictedSliceTransposeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReSlTsRQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  [p : P.IsStableUnderComposition]
  [r : Q.IsStableUnderBaseChange]
  X : C
  Y : C
  f : X ⟶ Y
  [h : P.HasPullbacksAlong f]
  [k : P.IsStableUnderBaseChangeAlong f]
  [u : Q.HasOfPostcompProperty Q]
  a : P f
  b : Q f
  A : P.Over Q X
  B : P.Over Q Y
  g : (MorphismProperty.Over.map Q a).obj A ⟶ B
abbrev JFReSlTsRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReSlTsRQData C
open Classical in
noncomputable abbrev JFReSlTsRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReSlTsRQInputOf C) : Prop := letI := S.q; letI := S.p; letI := S.r; letI := S.h; letI := S.k; letI := S.u; let e := (MorphismProperty.Over.mapPullbackAdj S.P S.Q S.f S.a S.b).homEquiv S.A S.B; e.symm (e S.g) = S.g
end RestrictedSliceTransposeRecovery
section OppositeShiftAdjunctionUnitFormulas
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpShAdUQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  B : Type
  [b : AddMonoid B]
  [h : HasShift C B]
  [k : HasShift D B]
  F : C ⥤ D
  G : D ⥤ C
  e : F ⊣ G
abbrev JFOpShAdUQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpShAdUQData C
open Classical in
noncomputable abbrev JFOpShAdUQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpShAdUQInputOf C) : Prop := letI := S.d; letI := S.b; letI := S.h; letI := S.k; (OppositeShift.adjunction S.B S.e).unit = (NatTrans.OppositeShift.natIsoId S.D S.B).hom ≫ OppositeShift.natTrans S.B S.e.counit ≫ (NatTrans.OppositeShift.natIsoComp S.B S.G S.F).hom
end OppositeShiftAdjunctionUnitFormulas
section PullbackShiftAdjunctionUnitFormulas
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPbShAdUQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  B : Type
  [b : AddMonoid B]
  [h : HasShift C B]
  [k : HasShift D B]
  A : Type
  [a : AddMonoid A]
  p : A →+ B
  F : C ⥤ D
  G : D ⥤ C
  e : F ⊣ G
abbrev JFPbShAdUQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPbShAdUQData C
open Classical in
noncomputable abbrev JFPbShAdUQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPbShAdUQInputOf C) : Prop := letI := S.d; letI := S.b; letI := S.h; letI := S.k; letI := S.a; (PullbackShift.adjunction S.p S.e).unit = (NatTrans.PullbackShift.natIsoId C S.p).hom ≫ PullbackShift.natTrans S.p S.e.unit ≫ (NatTrans.PullbackShift.natIsoComp S.p S.F S.G).hom
end PullbackShiftAdjunctionUnitFormulas
section CommonDenominatorSumSymmetry
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDeSuSQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  W : MorphismProperty C
  X : C
  Y : C
  A : W.LeftFraction₂ X Y
abbrev JFCoDeSuSQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDeSuSQData C
open Classical in
noncomputable abbrev JFCoDeSuSQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDeSuSQInputOf C) : Prop := letI := S.p; S.A.symm.add = S.A.add
end CommonDenominatorSumSymmetry
section PairedLeftFractionEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaLeFrEQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  L : C ⥤ D
  [h : L.IsLocalization W]
  [a : W.HasLeftCalculusOfFractions]
  X : C
  Y : C
  F : W.LeftFraction₂ X Y
  G : W.LeftFraction₂ X Y
abbrev JFPaLeFrEQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaLeFrEQData C
open Classical in
noncomputable abbrev JFPaLeFrEQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaLeFrEQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.a; let e := Localization.inverts S.L S.W; MorphismProperty.LeftFraction₂Rel S.F S.G ↔ S.F.fst.map S.L e = S.G.fst.map S.L e ∧ S.F.snd.map S.L e = S.G.snd.map S.L e
end PairedLeftFractionEquivalence
section IndParallelPairReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInPaPrRQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  B : Cᵒᵖ ⥤ Type
  f : A ⟶ B
  g : A ⟶ B
  P : IndObjectPresentation A
  Q : IndObjectPresentation B
abbrev JFInPaPrRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInPaPrRQData C
open Classical in
noncomputable abbrev JFInPaPrRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInPaPrRQInputOf C) : Prop := S.f = IsColimit.map (NonemptyParallelPairPresentationAux.isColimit₁ S.f S.g S.P S.Q) (Cocone.mk S.B (NonemptyParallelPairPresentationAux.ι₂ S.f S.g S.P S.Q)) (Functor.whiskerRight (NonemptyParallelPairPresentationAux.ϕ S.f S.g S.P S.Q) yoneda) ∧ S.g = IsColimit.map (NonemptyParallelPairPresentationAux.isColimit₁ S.f S.g S.P S.Q) (Cocone.mk S.B (NonemptyParallelPairPresentationAux.ι₂ S.f S.g S.P S.Q)) (Functor.whiskerRight (NonemptyParallelPairPresentationAux.ψ S.f S.g S.P S.Q) yoneda)
end IndParallelPairReconstruction
section IndParallelPairCoconeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInPaCcRQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  B : Cᵒᵖ ⥤ Type
  f : A ⟶ B
  g : A ⟶ B
  P : IndObjectPresentation A
  Q : IndObjectPresentation B
abbrev JFInPaCcRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInPaCcRQData C
open Classical in
noncomputable abbrev JFInPaCcRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInPaCcRQInputOf C) : Prop := let T := NonemptyParallelPairPresentationAux.presentation S.f S.g S.P S.Q; T.ι₁ = NonemptyParallelPairPresentationAux.ι₁ S.f S.g S.P S.Q ∧ T.isColimit₂ = NonemptyParallelPairPresentationAux.isColimit₂ S.f S.g S.P S.Q
end IndParallelPairCoconeRecovery
section CanonicalCoproductFromComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaCoFrCQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : C
  Y : C
  f : Y ⟶ X
  h : P Y
  [k : HasCoproduct (P.coproductFromFamily X)]
abbrev JFCaCoFrCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaCoFrCQData C
open Classical in
noncomputable abbrev JFCaCoFrCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaCoFrCQInputOf C) : S.Y ⟶ S.X := letI := S.k; S.P.ιCoproductFrom S.f S.h ≫ S.P.coproductFrom S.X
open Classical in
noncomputable abbrev JFCaCoFrCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaCoFrCQInputOf C) : S.Y ⟶ S.X := S.f
end CanonicalCoproductFromComponents
section ClassColimitCostructuredComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClCoCtCQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  P : ObjectProperty C
  X : C
  A : P.ColimitOfShape J X
  i : J
abbrev JFClCoCtCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClCoCtCQData C
open Classical in
noncomputable abbrev JFClCoCtCQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClCoCtCQInputOf C) : (letI := S.j; S.A.diag.obj S.i) ⟶ S.X := letI := S.j; (S.A.toCostructuredArrow.obj S.i).hom
open Classical in
noncomputable abbrev JFClCoCtCQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClCoCtCQInputOf C) : (letI := S.j; S.A.diag.obj S.i) ⟶ S.X := letI := S.j; S.A.ι.app S.i
end ClassColimitCostructuredComponents
end Leanify.Types
