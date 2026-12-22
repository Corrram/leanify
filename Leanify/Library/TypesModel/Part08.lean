import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section JBSchemeDirectedOverlapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a common chart in a locally directed thin diagram of open immersions -/
abbrev JBDirectedOverlapScheme : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ F : J ⥤ Scheme.{0}, PLift (∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u)) × PLift (F ⋙ Scheme.forget).IsLocallyDirected × PLift (Quiver.IsThin J) × Σ i : J, Σ j : J, Σ l : J, (l ⟶ i) × (l ⟶ j)
noncomputable abbrev JBDirectedOverlapSchemeProperty (x : JBDirectedOverlapScheme) : Prop := by
  rcases x with ⟨J,k,F,h,d,t,i,j,l,u,v⟩
  exact letI := k; letI : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down; letI := d.down; letI := t.down; (F.obj i).homOfLE (le_iSup_of_le ⟨l,u,v⟩ le_rfl) ≫ Scheme.IsLocallyDirected.tAux F i j = (F.map u).isoOpensRange.inv ≫ F.map v
end JBSchemeDirectedOverlapsModels
section JBCondensedEqualizerTestsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.Presheaf CategoryTheory.regularTopology
/-- a finite product preserving presheaf on compact Hausdorff spaces satisfying the equalizer condition -/
abbrev JBExplicitCompHaus : Type _ := Σ F : CompHaus.{0}ᵒᵖ ⥤ Type 1, PLift (PreservesFiniteProducts F) × PLift (EqualizerCondition F)
noncomputable abbrev JBExplicitCompHausProperty (x : JBExplicitCompHaus) : Prop := by
  rcases x with ⟨F,h,e⟩
  exact letI := h.down; (Condensed.ofSheafCompHaus F e.down).obj = F
/-- a finite product preserving presheaf on light profinite spaces satisfying the equalizer condition -/
abbrev JBExplicitLightProfinite : Type _ := Σ F : LightProfinite.{0}ᵒᵖ ⥤ Type 0, PLift (PreservesFiniteProducts F) × PLift (EqualizerCondition F)
noncomputable abbrev JBExplicitLightProfiniteProperty (x : JBExplicitLightProfinite) : Prop := by
  rcases x with ⟨F,h,e⟩
  exact letI := h.down; (LightCondensed.ofSheafLightProfinite F e.down).obj = F
end JBCondensedEqualizerTestsModels
section JBLabelledLoopPathsModels
open Quiver
/-- a label for a loop in a one vertex quiver -/
abbrev JBQuiverLoopLabel : Type _ := Σ A : Type, A
noncomputable abbrev JBQuiverLoopLabelProperty (x : JBQuiverLoopLabel) : Prop := by
  rcases x with ⟨A,x⟩
  exact SingleObj.toHom.symm (SingleObj.toHom x) = x
/-- a word in the labels of a one vertex quiver -/
abbrev JBQuiverLoopWord : Type _ := Σ A : Type, List A
noncomputable abbrev JBQuiverLoopWordProperty (x : JBQuiverLoopWord) : Prop := by
  rcases x with ⟨A,w⟩
  exact SingleObj.pathToList (SingleObj.listToPath w) = w
/-- a path in the quiver of loops labelled by a type -/
abbrev JBQuiverLoopTrace : Type _ := Σ A : Type, Path (SingleObj.star A) (SingleObj.star A)
noncomputable abbrev JBQuiverLoopTraceProperty (x : JBQuiverLoopTrace) : Prop := by
  rcases x with ⟨A,p⟩
  exact SingleObj.pathEquivList.symm (SingleObj.pathEquivList p) = p
/-- a relabelling of loops -/
abbrev JBQuiverLoopRelabelling : Type _ := Σ A : Type, Σ B : Type, A → B
noncomputable abbrev JBQuiverLoopRelabellingProperty (x : JBQuiverLoopRelabelling) : Prop := by
  rcases x with ⟨A,B,f⟩
  exact SingleObj.toPrefunctor.symm (SingleObj.toPrefunctor f) = f
end JBLabelledLoopPathsModels
/-- Marked free group automorphism. -/
noncomputable abbrev GeneratorRankComparison (G : Type) [Group G] [IsFreeGroup G] : Type :=
  (G ≃* G) × IsFreeGroup.Generators G
noncomputable abbrev GeneratorRankDirect {G : Type} [Group G] [IsFreeGroup G] (x : GeneratorRankComparison G) : GroupGeneratorData G := Equiv.ofIsFreeGroupEquiv x.1 x.2
noncomputable abbrev GeneratorRankWords {G : Type} [Group G] [IsFreeGroup G] (x : GeneratorRankComparison G) : GroupGeneratorData G := Equiv.ofFreeGroupEquiv ((IsFreeGroup.toFreeGroup G).symm.trans (x.1.trans (IsFreeGroup.toFreeGroup G))) x.2
/-- Marked symmetry of a right translation. -/
noncomputable abbrev MarkedTranslationSymmetry (G : Type) [AddGroup G] : Type :=
  Σ a : G, AddConstEquiv G G a a × G
noncomputable abbrev MarkedTranslationPermutation {G : Type} [AddGroup G] (x : MarkedTranslationSymmetry G) : G := AddConstEquiv.toPerm x.2.1 x.2.2
noncomputable abbrev MarkedTranslationFunction {G : Type} [AddGroup G] (x : MarkedTranslationSymmetry G) : G := AddConstEquiv.toAddConstMap x.2.1 x.2.2
noncomputable abbrev MarkedTranslationEndomorphism {G : Type} [AddGroup G] (x : MarkedTranslationSymmetry G) : G := AddConstEquiv.toAddConstMapHom x.2.1 x.2.2
noncomputable abbrev MarkedTranslationUnit {G : Type} [AddGroup G] (x : MarkedTranslationSymmetry G) : G := (AddConstEquiv.equivUnits x.2.1).val x.2.2
/-- Marked conjugacy between right translations. -/
noncomputable abbrev PointedTranslationConjugacy (G : Type) [AddGroup G] : Type :=
  Σ a b : G, AddConstEquiv G G a b × G
noncomputable abbrev PointedTranslationRound {G : Type} [AddGroup G] (x : PointedTranslationConjugacy G) : G := (AddConstEquiv.trans x.2.2.1 (AddConstEquiv.symm x.2.2.1)) x.2.2.2
noncomputable abbrev PointedTranslationRefl {G : Type} [AddGroup G] (x : PointedTranslationConjugacy G) : G := (AddConstEquiv.refl x.1) x.2.2.2
noncomputable abbrev PointedTranslationComposite {G : Type} [AddGroup G] (x : PointedTranslationConjugacy G) : G := (AddConstMap.comp x.2.2.1.symm.toAddConstMap x.2.2.1.toAddConstMap) x.2.2.2
noncomputable abbrev PointedTranslationIdentity {G : Type} [AddGroup G] (x : PointedTranslationConjugacy G) : G := (AddConstMap.id (a := x.1)) x.2.2.2
/-- Marked intertwiner of right translations. -/
noncomputable abbrev MarkedTranslationIntertwiner (G : Type) [AddCommGroup G] : Type :=
  Σ a b : G, AddConstMap G G a b × G
noncomputable abbrev IntertwinerNeg {G : Type} [AddCommGroup G] (x : MarkedTranslationIntertwiner G) : G := AddConstMap.conjNeg x.2.2.1 x.2.2.2
noncomputable abbrev IntertwinerScale {G : Type} [AddCommGroup G] (x : MarkedTranslationIntertwiner G) : G := AddConstMap.smul (-1 : ℤ) x.2.2.1 (-x.2.2.2)
noncomputable abbrev IntertwinerConstants {G : Type} [AddCommGroup G] (x : MarkedTranslationIntertwiner G) : G := AddConstMap.replaceConsts x.2.2.1 (- -x.1) (- -x.2.1) (neg_neg _).symm (neg_neg _).symm x.2.2.2
noncomputable abbrev IntertwinerOriginal {G : Type} [AddCommGroup G] (x : MarkedTranslationIntertwiner G) : G := x.2.2.1 x.2.2.2
/-- Marked fundamental interval extension. -/
noncomputable abbrev FractionalExtensionPoint (G : Type) [AddGroup G] : Type :=
  G × (↥(Set.Ico (0 : ℝ) 1) → G) × ℝ
noncomputable abbrev FractionalExtensionValue {G : Type} [AddGroup G] (x : FractionalExtensionPoint G) : G := AddConstMap.mkFract x.1 x.2.1 x.2.2
noncomputable abbrev FractionalExtensionFormula {G : Type} [AddGroup G] (x : FractionalExtensionPoint G) : G := x.2.1 ⟨Int.fract x.2.2, Int.fract_nonneg _, Int.fract_lt_one _⟩ + ⌊x.2.2⌋ • x.1
/-- Marked pair of left and right translations. -/
noncomputable abbrev MarkedTranslationPair (G : Type) [AddGroup G] : Type :=
  G × G × G
noncomputable abbrev LeftShiftAsEnd {G : Type} [AddGroup G] (x : MarkedTranslationPair G) : G := AddConstMap.toEnd (AddConstMap.addLeftHom (a := x.2.1) (Multiplicative.ofAdd x.1)) (x.2.2 + x.2.1)
noncomputable abbrev LeftShiftThenRight {G : Type} [AddGroup G] (x : MarkedTranslationPair G) : G := (x.1 + x.2.2) + x.2.1
/-- Monoid automorphism and marked point after adjoining one. -/
noncomputable abbrev MulPointedEnlargement (M : Type) [Monoid M] : Type :=
  MulAut M × WithOne M
/-- Element after adjoining a new identity. -/
noncomputable abbrev MulAdjoinedIdentityElement (M : Type) [Monoid M] : Type :=
  WithOne M
noncomputable abbrev MulExtendedIso {M : Type} [Monoid M] (x : MulPointedEnlargement M) : MulAdjoinedIdentityElement M := MulEquiv.withOneCongr x.1 x.2
noncomputable abbrev MulExtendedMap {M : Type} [Monoid M] (x : MulPointedEnlargement M) : MulAdjoinedIdentityElement M := WithOne.mapMulHom x.1.toMulHom x.2
noncomputable abbrev MulExtendedLift {M : Type} [Monoid M] (x : MulPointedEnlargement M) : MulAdjoinedIdentityElement M := WithOne.lift (WithOne.coeMulHom.comp x.1.toMulHom) x.2
noncomputable abbrev MulExtendedFunction {M : Type} [Monoid M] (x : MulPointedEnlargement M) : MulAdjoinedIdentityElement M := WithOne.map x.1 x.2
/-- Additive monoid automorphism and marked point after adjoining zero. -/
noncomputable abbrev AddPointedEnlargement (M : Type) [AddMonoid M] : Type :=
  AddAut M × WithZero M
noncomputable abbrev AddExtendedIso {M : Type} [AddMonoid M] (x : AddPointedEnlargement M) : WithZero M := AddEquiv.withZeroCongr x.1 x.2
noncomputable abbrev AddExtendedMap {M : Type} [AddMonoid M] (x : AddPointedEnlargement M) : WithZero M := WithZero.mapAddHom x.1.toAddHom x.2
noncomputable abbrev AddExtendedLift {M : Type} [AddMonoid M] (x : AddPointedEnlargement M) : WithZero M := WithZero.lift (WithZero.coeAddHom.comp x.1.toAddHom) x.2
noncomputable abbrev AddExtendedFunction {M : Type} [AddMonoid M] (x : AddPointedEnlargement M) : WithZero M := WithZero.map x.1 x.2
/-- Pair before and after adjoining one. -/
noncomputable abbrev MulPointedRetraction (M : Type) [Monoid M] : Type :=
  M × WithOne M
noncomputable abbrev MulBinaryRetraction {M : Type} [Monoid M] (x : MulPointedRetraction M) : M := WithOne.unoneD x.1 (WithOne.map₂ (· * ·) ↑x.1 x.2)
noncomputable abbrev MulOriginalRetraction {M : Type} [Monoid M] (x : MulPointedRetraction M) : M := x.1 * WithOne.unoneD 1 x.2
noncomputable abbrev MulCaseRetraction {M : Type} [Monoid M] (x : MulPointedRetraction M) : M := WithOne.recOneCoe (motive := fun _ => M) x.1 (fun y => x.1 * y) x.2
/-- Pair before and after adjoining zero. -/
noncomputable abbrev AddPointedRetraction (M : Type) [AddMonoid M] : Type :=
  M × WithZero M
noncomputable abbrev AddBinaryRetraction {M : Type} [AddMonoid M] (x : AddPointedRetraction M) : M := WithZero.unzeroD x.1 (WithZero.map₂ (· + ·) ↑x.1 x.2)
noncomputable abbrev AddOriginalRetraction {M : Type} [AddMonoid M] (x : AddPointedRetraction M) : M := x.1 + WithZero.unzeroD 0 x.2
noncomputable abbrev AddCaseRetraction {M : Type} [AddMonoid M] (x : AddPointedRetraction M) : M := WithZero.recZeroCoe (motive := fun _ => M) x.1 (fun y => x.1 + y) x.2
section JBClosedSubschemeInclusionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two nested ideal sheaves on a scheme -/
abbrev JBIdealOrderInclusion : Type _ := Σ X : Scheme.{0}, Σ I : X.IdealSheafData, {J : X.IdealSheafData // I ≤ J}
noncomputable abbrev JBIdealOrderInclusionProperty (x : JBIdealOrderInclusion) : Prop := by
  rcases x with ⟨X,I,J,h⟩
  exact Scheme.IdealSheafData.inclusion h ≫ I.subschemeι = J.subschemeι
/-- an ideal sheaf and two nested affine opens -/
abbrev JBSchemeIdealChartMap : Type _ := Σ X : Scheme.{0}, X.IdealSheafData × (Σ U : X.affineOpens, {V : X.affineOpens // U ≤ V})
noncomputable abbrev JBSchemeIdealChartMapProperty (x : JBSchemeIdealChartMap) : Prop := by
  rcases x with ⟨X,I,U,V,h⟩
  exact I.glueDataObjMap h ≫ I.glueDataObjι V = I.glueDataObjι U ≫ X.homOfLE h
/-- a subscheme presented by gluing affine quotients -/
abbrev JBSubschemeGluedInclusion : Type _ := Σ X : Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBSubschemeGluedInclusionProperty (x : JBSubschemeGluedInclusion) : Prop := by
  rcases x with ⟨X,I⟩
  exact I.subschemeIso.hom ≫ I.gluedTo = I.subschemeι
end JBClosedSubschemeInclusionsModels
section JBSubschemeOverlapMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an ideal sheaf and its glued scheme -/
abbrev JBIdealGluedSupport : Type _ := Σ X : Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBIdealGluedSupportProperty (x : JBIdealGluedSupport) : Prop := by
  rcases x with ⟨X,I⟩
  exact Function.Bijective I.gluedHomeo
/-- an ideal sheaf with a marked affine open -/
abbrev JBIdealGlueSelf : Type _ := Σ X : Scheme.{0}, X.IdealSheafData × X.affineOpens
noncomputable abbrev JBIdealGlueSelfProperty (x : JBIdealGlueSelf) : Prop := by
  rcases x with ⟨X,I,U⟩
  exact I.glueDataT U U = 𝟙 _
/-- three affine charts for the subscheme of an ideal sheaf -/
abbrev JBIdealGlueTriple : Type _ := Σ X : Scheme.{0}, X.IdealSheafData × X.affineOpens × X.affineOpens × X.affineOpens
noncomputable abbrev JBIdealGlueTripleProperty (x : JBIdealGlueTriple) : Prop := by
  rcases x with ⟨X,I,U,V,W⟩
  exact I.glueDataT'Aux U V W U inf_le_left ≫ pullback.fst _ _ = pullback.fst _ _ ≫ I.glueDataT U V ≫ pullback.fst _ _
end JBSubschemeOverlapMapsModels
section JBLocalSupportTestsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an ideal sheaf and an affine test open -/
abbrev JBIdealSupportChart : Type _ := Σ X : Scheme.{0}, X.IdealSheafData × X.affineOpens
noncomputable abbrev JBIdealSupportChartProperty (x : JBIdealSupportChart) : Prop := by
  rcases x with ⟨X,I,U⟩
  exact Scheme.IdealSheafData.Simps.coe_support I ∩ U.val = X.zeroLocus (U := U.val) (I.ideal U) ∩ U.val
/-- an ideal sheaf with its local vanishing conditions -/
abbrev JBIdealSupportRebuild : Type _ := Σ X : Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBIdealSupportRebuildProperty (x : JBIdealSupportRebuild) : Prop := by
  rcases x with ⟨X,I⟩
  exact Scheme.IdealSheafData.mkOfMemSupportIff I.ideal I.map_ideal_basicOpen I.supportSet (fun U _ hx => Scheme.IdealSheafData.mem_supportSet_iff_of_mem (I := I) (U := U) hx) = I
/-- a scheme over a base scheme -/
abbrev JBKernelFunctorObj : Type _ := Σ X : Scheme.{0}, Over X
noncomputable abbrev JBKernelFunctorObjProperty (x : JBKernelFunctorObj) : Prop := by
  rcases x with ⟨X,Y⟩
  exact X.kerFunctor.obj (Opposite.op Y) = Y.hom.ker
end JBLocalSupportTestsModels
section JBGluedProductProjectionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a cone over two scheme morphisms and an open cover of the first source -/
abbrev JBGluedFirstLeg : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ _U : Scheme.OpenCover.{0} X, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PullbackCone f g
noncomputable abbrev JBGluedFirstLegProperty (x : JBGluedFirstLeg) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,s⟩
  exact Scheme.Pullback.gluedLift U f g s ≫ Scheme.Pullback.p1 U f g = s.fst
/-- a cone over a cospan of schemes with a cover on the first factor -/
abbrev JBGluedSecondLeg : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ _U : Scheme.OpenCover.{0} X, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PullbackCone f g
noncomputable abbrev JBGluedSecondLegProperty (x : JBGluedSecondLeg) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,s⟩
  exact let p : s.pt ⟶ (Scheme.Pullback.gluing U f g).glued := Scheme.Pullback.gluedLift U f g s; p ≫ Scheme.Pullback.p2 U f g = s.snd
end JBGluedProductProjectionsModels
section JBFiberProductChartsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a cospan of schemes with a marked chart on the first factor -/
abbrev JBFiberChartIso : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Σ _f : X ⟶ Z, Σ _g : Y ⟶ Z, U.I₀
noncomputable abbrev JBFiberChartIsoProperty (x : JBFiberChartIso) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,i⟩
  exact let e := Scheme.Pullback.pullbackP1Iso U f g i; e.hom ≫ e.inv = 𝟙 _
/-- a local fiber product chart compared with itself -/
abbrev JBFiberOverlapSelf : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Σ _f : X ⟶ Z, Σ _g : Y ⟶ Z, U.I₀
noncomputable abbrev JBFiberOverlapSelfProperty (x : JBFiberOverlapSelf) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,i⟩
  exact Scheme.Pullback.t U f g i i = 𝟙 (Scheme.Pullback.v U f g i i)
/-- three charts on the first factor of a fiber product -/
abbrev JBFiberOverlapTriangle : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Σ _f : X ⟶ Z, Σ _g : Y ⟶ Z, U.I₀ × U.I₀ × U.I₀
noncomputable abbrev JBFiberOverlapTriangleProperty (x : JBFiberOverlapTriangle) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,i,j,k⟩
  exact Scheme.Pullback.t' U f g i j k ≫ Scheme.Pullback.t' U f g j k i ≫ Scheme.Pullback.t' U f g k i j = 𝟙 (pullback (Scheme.Pullback.fV U f g i j) (Scheme.Pullback.fV U f g i k))
end JBFiberProductChartsModels
section JBFiberProductOverlapMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two charts of a cover on the first factor of a fiber product -/
abbrev JBFiberOverlapProjection : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Σ _f : X ⟶ Z, Σ _g : Y ⟶ Z, U.I₀ × U.I₀
noncomputable abbrev JBFiberOverlapProjectionProperty (x : JBFiberOverlapProjection) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,i,j⟩
  exact Scheme.Pullback.pullbackFstιToV U f g i j ≫ pullback.fst _ _ = pullback.snd _ _
/-- a cone and two charts on the first source of the cospan -/
abbrev JBFiberLiftOverlap : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PullbackCone f g × U.I₀ × U.I₀
noncomputable abbrev JBFiberLiftOverlapProperty (x : JBFiberLiftOverlap) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,s,i,j⟩
  exact Scheme.Pullback.gluedLiftPullbackMap U f g s i j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ pullback.snd _ _
/-- a cone over two maps of schemes and a cover of the first factor -/
abbrev JBFiberLiftUniversal : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ _U : Scheme.OpenCover.{0} X, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PullbackCone f g
noncomputable abbrev JBFiberLiftUniversalProperty (x : JBFiberLiftUniversal) : Prop := by
  rcases x with ⟨X,Y,Z,U,f,g,s⟩
  exact (Scheme.Pullback.gluedIsLimit U f g).lift s = Scheme.Pullback.gluedLift U f g s
end JBFiberProductOverlapMapsModels
section JBFiberProductDiagonalsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of schemes with a base cover and a marked chart in a cover of a base change -/
abbrev JBDiagonalChartRange : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ U : Scheme.OpenCover.{0} Y, Σ V : ∀ i, Scheme.OpenCover.{0} ((U.pullback₁ f).X i), Σ i : U.I₀, (V i).I₀
noncomputable abbrev JBDiagonalChartRangeProperty (x : JBDiagonalChartRange) : Prop := by
  rcases x with ⟨X,Y,f,U,V,i,j⟩
  exact let D := Scheme.Pullback.diagonalCover f U V; (@Scheme.Hom.opensRange _ _ (D.f ⟨i,j,j⟩) (D.map_prop ⟨i,j,j⟩)) ≤ Scheme.Pullback.diagonalCoverDiagonalRange f U V
/-- a scheme morphism with a base cover and a chosen chart of the pullback cover refinement -/
abbrev JBDiagonalChartIso : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ U : Scheme.OpenCover.{0} Y, Σ V : ∀ i, Scheme.OpenCover.{0} ((U.pullback₁ f).X i), Σ i : U.I₀, (V i).I₀
noncomputable abbrev JBDiagonalChartIsoProperty (x : JBDiagonalChartIso) : Prop := by
  rcases x with ⟨X,Y,f,U,V,i,j⟩
  exact let e := Scheme.Pullback.diagonalRestrictIsoDiagonal f U V i j; e.hom ≫ e.inv = 𝟙 _
end JBFiberProductDiagonalsModels
section JBBaseChangedChartsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a base cover and a point of a fiber product over that base -/
abbrev JBFiberCoverBase : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Scheme.OpenCover.{0} Z × ↥(pullback f g)
noncomputable abbrev JBFiberCoverBaseProperty (x : JBFiberCoverBase) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,U,x⟩
  exact let V := Scheme.Pullback.openCoverOfBase' U f g; x ∈ Set.range (V.f (V.idx x))
/-- two commutative algebras over the same base ring -/
abbrev JBFiberProductRing : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ T : CommRingCat.{0}, Algebra R S × Algebra R T
noncomputable abbrev JBFiberProductRingProperty (x : JBFiberProductRing) : Prop := by
  rcases x with ⟨R,S,T,a,b⟩
  exact letI := a; letI := b; let e := pullbackSpecIso R S T; e.hom ≫ e.inv = 𝟙 _
/-- a scheme over a base and a map into that base -/
abbrev JBBaseChangeProjection : Type _ := Σ S : Scheme.{0}, Σ T : Scheme.{0}, Over S × (T ⟶ S)
noncomputable abbrev JBBaseChangeProjectionProperty (x : JBBaseChangeProjection) : Prop := by
  rcases x with ⟨S,T,M,f⟩
  exact (Scheme.canonicallyOverPullback (M := M.left) (f := f)).hom = pullback.snd M.hom f
end JBBaseChangedChartsModels
section JBFiberProductPointPairsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a point of a scheme fiber product -/
abbrev JBFiberPointPrime : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, ↥(pullback f g)
noncomputable abbrev JBFiberPointPrimeProperty (x : JBFiberPointPrime) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,x⟩
  exact (Scheme.Pullback.Triplet.ofPoint x).SpecTensorTo (Scheme.Pullback.SpecOfPoint x) = x
/-- a pair of points with a common image and a prime of their residue field tensor product -/
abbrev JBFiberPointTensor : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ T : Scheme.Pullback.Triplet f g, ↥(Spec T.tensor)
noncomputable abbrev JBFiberPointTensorProperty (x : JBFiberPointTensor) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,T,q⟩
  exact let e := Scheme.Pullback.carrierEquiv (f := f) (g := g); e (e.symm ⟨T,q⟩) = ⟨T,q⟩
end JBFiberProductPointPairsModels
section JBResidueTensorSquaresModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two points of schemes above the same base point -/
abbrev JBTensorFieldSquare : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Scheme.Pullback.Triplet f g
noncomputable abbrev JBTensorFieldSquareProperty (x : JBTensorFieldSquare) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,T⟩
  exact CategoryTheory.IsPullback (Spec.map T.tensorInl) (Spec.map T.tensorInr) (Spec.map ((Z.residueFieldCongr T.hx).inv ≫ f.residueFieldMap T.x)) (Spec.map ((Z.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y))
/-- a point of a fiber product with its residue field -/
abbrev JBPointFieldTensor : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, ↥(pullback f g)
noncomputable abbrev JBPointFieldTensorProperty (x : JBPointFieldTensor) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,x⟩
  exact Spec.map (Scheme.Pullback.ofPointTensor x) ≫ (Scheme.Pullback.Triplet.ofPoint x).SpecTensorTo = (pullback f g).fromSpecResidueField x
/-- a pair of points with equal images in the base -/
abbrev JBFieldTensorCongr : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ x : X, Σ y : Y, PLift (f x = g y)
noncomputable abbrev JBFieldTensorCongrProperty (x : JBFieldTensorCongr) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,x,y,h⟩
  exact let T := Scheme.Pullback.Triplet.mk' x y h.down; Scheme.Pullback.Triplet.tensorCongr (Eq.refl T) = Iso.refl _
end JBResidueTensorSquaresModels
section JBSchemeRestrictionIdentitiesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme restricted to the full open set -/
abbrev JBSchemeTopIso : Type _ := Scheme.{0}
noncomputable abbrev JBSchemeTopIsoProperty (x : JBSchemeTopIso) : Prop := by
  let X := x
  exact let e := X.topIso; e.hom ≫ e.inv = 𝟙 _
/-- a scheme with two open subsets -/
abbrev JBSchemeRestrictComm : Type _ := Σ X : Scheme.{0}, X.Opens × X.Opens
noncomputable abbrev JBSchemeRestrictCommProperty (x : JBSchemeRestrictComm) : Prop := by
  rcases x with ⟨X,U,V⟩
  exact let e := X.restrictRestrictComm U V; e.hom ≫ e.inv = 𝟙 _
/-- two equal opens of a scheme -/
abbrev JBSchemeRestrictEq : Type _ := Σ X : Scheme.{0}, Σ U : X.Opens, {V : X.Opens // U = V}
noncomputable abbrev JBSchemeRestrictEqProperty (x : JBSchemeRestrictEq) : Prop := by
  rcases x with ⟨X,U,V,h⟩
  exact let e := X.isoOfEq h; e.hom ≫ e.inv = 𝟙 _
end JBSchemeRestrictionIdentitiesModels
section JBSchemeArrowRestrictionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of schemes and a pair of nested opens in the target -/
abbrev JBSchemeRestrictTwice : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ _f : X ⟶ Y, Σ U : Y.Opens, U.toScheme.Opens
noncomputable abbrev JBSchemeRestrictTwiceProperty (x : JBSchemeRestrictTwice) : Prop := by
  rcases x with ⟨X,Y,f,U,V⟩
  exact let e := morphismRestrictRestrict f U V; e.hom ≫ e.inv = 𝟙 _
/-- a morphism of schemes and a section on an open in the target -/
abbrev JBSchemeRestrictPrincipal : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ _f : X ⟶ Y, Σ U : Y.Opens, Γ(Y,U)
noncomputable abbrev JBSchemeRestrictPrincipalProperty (x : JBSchemeRestrictPrincipal) : Prop := by
  rcases x with ⟨X,Y,f,U,r⟩
  exact let e := morphismRestrictRestrictBasicOpen f U r; e.hom ≫ e.inv = 𝟙 _
/-- a scheme morphism and two equal opens of its target -/
abbrev JBSchemeRestrictEqual : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ _f : X ⟶ Y, Σ U : Y.Opens, {V : Y.Opens // U = V}
noncomputable abbrev JBSchemeRestrictEqualProperty (x : JBSchemeRestrictEqual) : Prop := by
  rcases x with ⟨X,Y,f,U,V,h⟩
  exact let e := morphismRestrictEq f h; e.hom ≫ e.inv = 𝟙 _
end JBSchemeArrowRestrictionsModels
section JBRestrictedStalkArrowsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism and a point above the target open -/
abbrev JBRestrictedStalkMap : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ U : Y.Opens, ↥(f ⁻¹ᵁ U)
noncomputable abbrev JBRestrictedStalkMapProperty (x : JBRestrictedStalkMap) : Prop := by
  rcases x with ⟨X,Y,f,U,x⟩
  exact let e := morphismRestrictStalkMap f U x; e.hom ≫ e.inv = 𝟙 _
/-- compatible open subsets and a point of the source open -/
abbrev JBResLeStalkMap : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ U : Y.Opens, Σ V : X.Opens, PLift (V ≤ f ⁻¹ᵁ U) × ↥V
noncomputable abbrev JBResLeStalkMapProperty (x : JBResLeStalkMap) : Prop := by
  rcases x with ⟨X,Y,f,U,V,h,x⟩
  exact let e := f.resLEStalkMap h.down x; e.hom ≫ e.inv = 𝟙 _
/-- a scheme map carrying a chosen open into a chosen target open -/
abbrev JBResLeAppMap : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ U : Y.Opens, Σ V : X.Opens, PLift (V ≤ f ⁻¹ᵁ U)
noncomputable abbrev JBResLeAppMapProperty (x : JBResLeAppMap) : Prop := by
  rcases x with ⟨X,Y,f,U,V,h⟩
  exact let e := arrowResLEAppIso f U V h.down; e.hom ≫ e.inv = 𝟙 _
end JBRestrictedStalkArrowsModels
section JBOpenSubschemeMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism and an open immersion with common target -/
abbrev JBRestrictRange : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ W : Scheme.{0}, Σ g : W ⟶ Y, PLift (IsOpenImmersion g) × (X ⟶ Y)
noncomputable abbrev JBRestrictRangeProperty (x : JBRestrictRange) : Prop := by
  rcases x with ⟨X,Y,W,g,h,f⟩
  exact letI := h.down; let e := morphismRestrictOpensRange f g; e.hom ≫ e.inv = 𝟙 _
/-- a scheme isomorphism with an open subset of its target -/
abbrev JBPreimageIsomorphism : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ≅ Y) × Y.Opens
noncomputable abbrev JBPreimageIsomorphismProperty (x : JBPreimageIsomorphism) : Prop := by
  rcases x with ⟨X,Y,f,U⟩
  exact let e := f.hom.preimageIso U; e.hom ≫ e.inv = 𝟙 _
/-- a commutative ring and one of its elements -/
abbrev JBPrincipalLocalization : Type _ := Σ R : CommRingCat.{0}, R
noncomputable abbrev JBPrincipalLocalizationProperty (x : JBPrincipalLocalization) : Prop := by
  rcases x with ⟨R,f⟩
  exact let e := basicOpenIsoSpecAway (R := R) f; e.hom ≫ e.inv = 𝟙 _
end JBOpenSubschemeMapsModels
section JBOpenSubschemeFamiliesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- nested opens of a scheme -/
abbrev JBNestedOpenChart : Type _ := Σ X : Scheme.{0}, Σ U : X.Opens, Σ V : X.Opens, PLift (U ≤ V)
noncomputable abbrev JBNestedOpenChartProperty (x : JBNestedOpenChart) : Prop := by
  rcases x with ⟨X,U,V,h⟩
  exact let e := Scheme.Opens.isoOfLE h.down; e.hom ≫ e.inv = 𝟙 _
/-- an open subset of an open subscheme -/
abbrev JBOpenSubsetRecovery : Type _ := Σ X : Scheme.{0}, Σ U : X.Opens, U.toScheme.Opens
noncomputable abbrev JBOpenSubsetRecoveryProperty (x : JBOpenSubsetRecovery) : Prop := by
  rcases x with ⟨X,U,V⟩
  exact (opensRestrict U).symm (opensRestrict U V) = V
/-- a family of opens with a marked point in its union -/
abbrev JBOpenUnionCover : Type _ := Σ X : Scheme.{0}, Σ I : Type, Σ U : I → X.Opens, ↥(⨆ i, U i)
noncomputable abbrev JBOpenUnionCoverProperty (x : JBOpenUnionCover) : Prop := by
  rcases x with ⟨X,I,U,x⟩
  exact let V := Scheme.Opens.iSupOpenCover U; x ∈ Set.range (V.f (V.idx x))
end JBOpenSubschemeFamiliesModels
section JBPolynomialSpaceSpectraModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a coordinate indexing set and an affine base scheme -/
abbrev JBAffineSpaceBase : Type _ := Type × (Σ S : Scheme.{0}, PLift (IsAffine S))
noncomputable abbrev JBAffineSpaceBaseProperty (x : JBAffineSpaceBase) : Prop := by
  rcases x with ⟨I,S,h⟩
  exact letI := h.down; let e := AffineSpace.isoOfIsAffine I S; e.hom ≫ e.inv = 𝟙 _
/-- a coordinate indexing set and a base ring -/
abbrev JBAffineSpaceSpec : Type _ := Type × CommRingCat.{0}
noncomputable abbrev JBAffineSpaceSpecProperty (x : JBAffineSpaceSpec) : Prop := by
  rcases x with ⟨I,R⟩
  exact let e := AffineSpace.SpecIso I R; e.hom ≫ e.inv = 𝟙 _
/-- a coordinate indexing set and a homomorphism of base rings -/
abbrev JBAffineSpaceMapSpec : Type _ := Type × (Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, R ⟶ S)
noncomputable abbrev JBAffineSpaceMapSpecProperty (x : JBAffineSpaceMapSpec) : Prop := by
  rcases x with ⟨I,R,S,f⟩
  exact let e := AffineSpace.mapSpecMap (n := I) f; e.hom ≫ e.inv = 𝟙 _
end JBPolynomialSpaceSpectraModels
section JBAffineSpaceBaseMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism and an indexing set for affine coordinates -/
abbrev JBAffineSpaceTriangle : Type _ := Type × (Σ S : Scheme.{0}, Σ T : Scheme.{0}, S ⟶ T)
noncomputable abbrev JBAffineSpaceTriangleProperty (x : JBAffineSpaceTriangle) : Prop := by
  rcases x with ⟨I,S,T,f⟩
  exact AffineSpace.map I f ≫ AffineSpace.toSpecMvPoly I T = AffineSpace.toSpecMvPoly I S
/-- a map of base schemes and a coordinate indexing set -/
abbrev JBAffineSpaceSquare : Type _ := Type × (Σ S : Scheme.{0}, Σ T : Scheme.{0}, S ⟶ T)
noncomputable abbrev JBAffineSpaceSquareProperty (x : JBAffineSpaceSquare) : Prop := by
  rcases x with ⟨I,S,T,f⟩
  exact CategoryTheory.IsPullback ((AffineSpace.functor.obj (Opposite.op I)).map f) (AffineSpace.over I S).hom (AffineSpace.over I T).hom f
/-- global sections of a scheme over a base indexed by the affine coordinates -/
abbrev JBAffineSpaceCoordinateRecovery : Type _ := Σ I : Type, Σ S : Scheme.{0}, Σ X : Over S, I → Γ(X.left,⊤)
noncomputable abbrev JBAffineSpaceCoordinateRecoveryProperty (x : JBAffineSpaceCoordinateRecovery) : Prop := by
  rcases x with ⟨I,S,X,v⟩
  exact let e := AffineSpace.homOverEquiv (n := I) (S := S) (X := X.left); e (e.symm v) = v
end JBAffineSpaceBaseMapsModels
section JBRelativeNormalizationMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a quasi compact quasi separated morphism of schemes -/
abbrev JBNormalizationFactor : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (QuasiCompact f) × PLift (QuasiSeparated f)
noncomputable abbrev JBNormalizationFactorProperty (x : JBNormalizationFactor) : Prop := by
  rcases x with ⟨X,Y,f,h,k⟩
  exact letI := h.down; letI := k.down; (f.toNormalization : X ⟶ f.normalization) ≫ f.fromNormalization = f
/-- a quasi compact quasi separated morphism and an affine open in its target -/
abbrev JBNormalizationChart : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (QuasiCompact f) × PLift (QuasiSeparated f) × Y.affineOpens
noncomputable abbrev JBNormalizationChartProperty (x : JBNormalizationChart) : Prop := by
  rcases x with ⟨X,Y,f,h,k,U⟩
  exact letI := h.down; letI := k.down; f.fromNormalization ⁻¹ᵁ U.val = @Scheme.Hom.opensRange _ _ (f.normalizationOpenCover.f U) (f.normalizationOpenCover.map_prop U)
/-- a quasi compact quasi separated scheme map with a target affine chart -/
abbrev JBNormalizationSections : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (QuasiCompact f) × PLift (QuasiSeparated f) × Y.affineOpens
noncomputable abbrev JBNormalizationSectionsProperty (x : JBNormalizationSections) : Prop := by
  rcases x with ⟨X,Y,f,h,k,U⟩
  exact letI := h.down; letI := k.down; let e := f.normalizationObjIso U.property; e.hom ≫ e.inv = 𝟙 _
end JBRelativeNormalizationMapsModels
section JBNormalizationComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a quasi compact quasi separated morphism and a map into its target -/
abbrev JBNormalizationBaseChange : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (QuasiCompact f) × PLift (QuasiSeparated f) × Σ S : Scheme.{0}, S ⟶ Y
noncomputable abbrev JBNormalizationBaseChangeProperty (x : JBNormalizationBaseChange) : Prop := by
  rcases x with ⟨X,Y,f,h,k,S,g⟩
  exact letI := h.down; letI := k.down; f.normalizationPullback g ≫ pullback.snd _ _ = (pullback.snd f g).fromNormalization
/-- a factorization of a quasi compact quasi separated morphism through an integral map -/
abbrev JBNormalizationDesc : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (QuasiCompact f) × PLift (QuasiSeparated f) × Σ S : Scheme.{0}, Σ a : X ⟶ S, Σ b : S ⟶ Y, PLift (IsIntegralHom b) × PLift (f = a ≫ b)
noncomputable abbrev JBNormalizationDescProperty (x : JBNormalizationDesc) : Prop := by
  rcases x with ⟨X,Y,f,h,k,S,a,b,i,e⟩
  exact letI := h.down; letI := k.down; letI := i.down; f.normalizationDesc a b e.down ≫ b = f.fromNormalization
end JBNormalizationComparisonsModels
section JBNormalizationDiagramsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism and an inclusion of opens in its target -/
abbrev JBNormalizationNaturality : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × (Σ U : Y.Opens, Σ V : Y.Opens, V ⟶ U)
noncomputable abbrev JBNormalizationNaturalityProperty (x : JBNormalizationNaturality) : Prop := by
  rcases x with ⟨X,Y,f,U,V,i⟩
  exact Y.presheaf.map i.op ≫ f.normalizationDiagramMap.app (Opposite.op V) = f.normalizationDiagramMap.app (Opposite.op U) ≫ f.normalizationDiagram.map i.op
/-- an affine open in the target of a quasi compact quasi separated morphism -/
abbrev JBNormalizationGlued : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (QuasiCompact f) × PLift (QuasiSeparated f) × Y.affineOpens
noncomputable abbrev JBNormalizationGluedProperty (x : JBNormalizationGlued) : Prop := by
  rcases x with ⟨X,Y,f,h,k,U⟩
  exact letI := h.down; letI := k.down; f.normalizationGlueData.cover.f U = f.normalizationOpenCover.f U
/-- a quasi compact quasi separated morphism from a binary coproduct with quasi compact quasi separated inclusions -/
abbrev JBNormalizationCoproduct : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (QuasiCompact f) × PLift (QuasiSeparated f) × Σ U : Scheme.{0}, Σ V : Scheme.{0}, Σ i : U ⟶ X, Σ j : V ⟶ X, IsColimit (BinaryCofan.mk i j) × PLift (QuasiCompact i) × PLift (QuasiSeparated i) × PLift (QuasiCompact j) × PLift (QuasiSeparated j)
noncomputable abbrev JBNormalizationCoproductProperty (x : JBNormalizationCoproduct) : Prop := by
  rcases x with ⟨X,Y,f,h,k,U,V,i,j,e,a,b,c,d⟩
  exact letI := h.down; letI := k.down; letI := a.down; letI := b.down; letI := c.down; letI := d.down; let z := f.normalizationCoprodIso e; z.hom ≫ z.inv = 𝟙 _
end JBNormalizationDiagramsModels
section JBLocalFractionModulesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a section of the sheaf associated to a module on a spectrum -/
abbrev JBLocalFractionCriterion : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ U : TopologicalSpace.Opens (PrimeSpectrum.Top R), ↥(StructureSheaf.sectionsSubmodule M U)
noncomputable abbrev JBLocalFractionCriterionProperty (x : JBLocalFractionCriterion) : Prop := by
  rcases x with ⟨R,M,U,x⟩
  exact (StructureSheaf.isLocallyFraction R M).pred (U := U) x.val
/-- a module section over the algebra of local functions -/
abbrev JBLocalFractionSheaf : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ U : TopologicalSpace.Opens (PrimeSpectrum.Top R), ↥(StructureSheaf.sectionsSubalgebraSubmodule M U)
noncomputable abbrev JBLocalFractionSheafProperty (x : JBLocalFractionSheaf) : Prop := by
  rcases x with ⟨R,M,U,x⟩
  exact (StructureSheaf.isFractionPrelocal R M).sheafify.pred (U := U) x.val
/-- two regular functions on an open subset of an affine spectrum -/
abbrev JBLocalAlgebraProduct : Type _ := Σ R : CommRingCat.{0}, Σ U : TopologicalSpace.Opens (PrimeSpectrum.Top R), ↥(StructureSheaf.sectionsSubalgebra R U) × ↥(StructureSheaf.sectionsSubalgebra R U)
noncomputable abbrev JBLocalAlgebraProductProperty (x : JBLocalAlgebraProduct) : Prop := by
  rcases x with ⟨R,U,x,y⟩
  exact x.val * y.val ∈ StructureSheaf.sectionsSubalgebra R U
end JBLocalFractionModulesModels
section JBSpectrumStalkComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a prime of a commutative ring -/
abbrev JBRingStalkEquiv : Type _ := Σ R : CommRingCat.{0}, PrimeSpectrum R
noncomputable abbrev JBRingStalkEquivProperty (x : JBRingStalkEquiv) : Prop := by
  rcases x with ⟨R,x⟩
  exact Function.Bijective (StructureSheaf.stalkIso R x)
/-- a point of an affine spectrum with the regular module -/
abbrev JBModuleStalkEquiv : Type _ := Σ R : CommRingCat.{0}, PrimeSpectrum R
noncomputable abbrev JBModuleStalkEquivProperty (x : JBModuleStalkEquiv) : Prop := by
  rcases x with ⟨R,x⟩
  exact Function.Bijective (StructureSheaf.commRingCatStalkEquivModuleStalk R x)
/-- a commutative ring and its spectrum -/
abbrev JBStructureSections : Type _ := CommRingCat.{0}
noncomputable abbrev JBStructureSectionsProperty (x : JBStructureSections) : Prop := by
  let R := x
  exact let e := StructureSheaf.globalSectionsIso R; e.hom ≫ e.inv = 𝟙 _
end JBSpectrumStalkComparisonsModels
section JBLocalSectionMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a linear map, a local module section and a point of its domain -/
abbrev JBLocalSectionMap : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, (M →ₗ[R] N) × Σ U : TopologicalSpace.Opens (PrimeSpectrum.Top R), ↥(StructureSheaf.sectionsSubmodule M U) × ↥U
noncomputable abbrev JBLocalSectionMapProperty (x : JBLocalSectionMap) : Prop := by
  rcases x with ⟨R,M,N,f,U,x,y⟩
  exact StructureSheaf.comapFun f U U (by exact fun _ h => h) x.val y = StructureSheaf.Localizations.comapFun f y.val (x.val ⟨_, y.property⟩)
/-- a linear map between modules and a marked point in an open of the spectrum -/
abbrev JBLocalSectionZero : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, (M →ₗ[R] N) × Σ U : TopologicalSpace.Opens (PrimeSpectrum.Top R), ↥U
noncomputable abbrev JBLocalSectionZeroProperty (x : JBLocalSectionZero) : Prop := by
  rcases x with ⟨R,M,N,f,U,x⟩
  exact (StructureSheaf.comapₗ f U U (by exact fun _ h => h) 0).val x = 0
/-- an open in a spectrum with its ring of sections -/
abbrev JBSectionForget : Type _ := Σ R : CommRingCat.{0}, TopologicalSpace.Opens (PrimeSpectrum.Top R)
noncomputable abbrev JBSectionForgetProperty (x : JBSectionForget) : Prop := by
  rcases x with ⟨R,U⟩
  exact let e := (structurePresheafCompForget R).app (Opposite.op U); e.hom ≫ e.inv = 𝟙 _
end JBLocalSectionMapsModels
section JBSpectrumSpecializationOrdersModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two points of the spectrum of a ring -/
abbrev JBSpectrumOrder : Type _ := Σ R : CommRingCat.{0}, ↥(Spec R) × ↥(Spec R)
noncomputable abbrev JBSpectrumOrderProperty (x : JBSpectrumOrder) : Prop := by
  rcases x with ⟨R,x,y⟩
  exact specOrderIsoPrimeSpectrum R x ≤ specOrderIsoPrimeSpectrum R y ↔ x ≤ y
/-- two prime ideals of a commutative ring -/
abbrev JBPrimeOrder : Type _ := Σ R : CommRingCat.{0}, PrimeSpectrum R × PrimeSpectrum R
noncomputable abbrev JBPrimeOrderProperty (x : JBPrimeOrder) : Prop := by
  rcases x with ⟨R,x,y⟩
  exact primeSpectrumOrderIsoSpec R x ≤ primeSpectrumOrderIsoSpec R y ↔ x ≤ y
end JBSpectrumSpecializationOrdersModels
section JBUnderlyingSchemeHomeomorphismsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme isomorphism with a marked point in its source -/
abbrev JBIsoPointRecovery : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ≅ Y) × X
noncomputable abbrev JBIsoPointRecoveryProperty (x : JBIsoPointRecovery) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact (Scheme.homeoOfIso e).symm (e.hom.homeomorph x) = x
/-- a point and a scheme isomorphism defined at it -/
abbrev JBInverseHomeo : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ≅ Y) × X
noncomputable abbrev JBInverseHomeoProperty (x : JBInverseHomeo) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact e.symm.schemeIsoToHomeo (e.hom x) = x
/-- a scheme morphism and two equal points of its source -/
abbrev JBEqualStalkIso : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × (Σ x : X, {y : X // x = y})
noncomputable abbrev JBEqualStalkIsoProperty (x : JBEqualStalkIso) : Prop := by
  rcases x with ⟨X,Y,f,x,y,h⟩
  exact let e := f.arrowStalkMapIsoOfEq h; e.hom ≫ e.inv = 𝟙 _
end JBUnderlyingSchemeHomeomorphismsModels
section JBAffineSchemeStructureMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an algebra over a commutative ring -/
abbrev JBSchemeAlgebraMap : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S
noncomputable abbrev JBSchemeAlgebraMapProperty (x : JBSchemeAlgebraMap) : Prop := by
  rcases x with ⟨R,S,a⟩
  exact letI := a; Spec.algebraMap R S = Spec.map (CommRingCat.ofHom (algebraMap R S))
/-- a ring and the canonical identification through its affine spectrum -/
abbrev JBSchemeGlobalSpectrum : Type _ := CommRingCat.{0}
noncomputable abbrev JBSchemeGlobalSpectrumProperty (x : JBSchemeGlobalSpectrum) : Prop := by
  let R := x
  exact Scheme.SpecΓIdentity.app R = Scheme.ΓSpecIso R
/-- the spectrum of a commutative ring with its structure sheaf -/
abbrev JBStructureSchemeSheaf : Type _ := CommRingCat.{0}
noncomputable abbrev JBStructureSchemeSheafProperty (x : JBStructureSchemeSheaf) : Prop := by
  let R := x
  exact (Spec R).sheaf = Spec.structureSheaf R
end JBAffineSchemeStructureMapsModels
section JBSpectrumFunctorMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a homomorphism of commutative rings -/
abbrev JBSpectrumUnderlying : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, R ⟶ S
noncomputable abbrev JBSpectrumUnderlyingProperty (x : JBSpectrumUnderlying) : Prop := by
  rcases x with ⟨R,S,f⟩
  exact (Spec.sheafedSpaceMap f).hom.base = (Spec.topMap f : Spec.topObj S ⟶ Spec.topObj R)
/-- a ring map with the induced arrow of sheafed spectra -/
abbrev JBSheafedSpectrumFunctor : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, R ⟶ S
noncomputable abbrev JBSheafedSpectrumFunctorProperty (x : JBSheafedSpectrumFunctor) : Prop := by
  rcases x with ⟨R,S,f⟩
  exact Spec.toSheafedSpace.map f.op = (Spec.sheafedSpaceMap f : Spec.sheafedSpaceObj S ⟶ Spec.sheafedSpaceObj R)
/-- two composable ring maps and their maps on spectra -/
abbrev JBTopSpectrumComposition : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ T : CommRingCat.{0}, (R ⟶ S) × (S ⟶ T)
noncomputable abbrev JBTopSpectrumCompositionProperty (x : JBTopSpectrumComposition) : Prop := by
  rcases x with ⟨R,S,T,f,g⟩
  exact Spec.toTop.map (g.op ≫ f.op) = Spec.topMap g ≫ Spec.topMap f
end JBSpectrumFunctorMapsModels
section JBSpectrumStructureSectionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an algebra over a ring and a prime of the base ring -/
abbrev JBPushStalkHom : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S × PrimeSpectrum R
noncomputable abbrev JBPushStalkHomProperty (x : JBPushStalkHom) : Prop := by
  rcases x with ⟨R,S,h,p⟩
  exact letI := h; (StructureSheaf.toPushforwardStalkAlgHom R S p).toRingHom = (StructureSheaf.toPushforwardStalk (CommRingCat.ofHom (algebraMap R S)) p).hom
/-- a commutative ring considered through its locally ringed spectrum -/
abbrev JBSpectrumCounitMap : Type _ := CommRingCat.{0}
noncomputable abbrev JBSpectrumCounitMapProperty (x : JBSpectrumCounitMap) : Prop := by
  let R := x
  exact LocallyRingedSpace.SpecΓIdentity.inv.app R = AlgebraicGeometry.toSpecΓ R
end JBSpectrumStructureSectionsModels
section JBSchemeUnderlyingFunctionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism and an equal presentation of its underlying function -/
abbrev JBSchemeUnderlyingReplacement : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, {g : X → Y // f.base = g}
noncomputable abbrev JBSchemeUnderlyingReplacementProperty (x : JBSchemeUnderlyingReplacement) : Prop := by
  rcases x with ⟨X,Y,f,g,h⟩
  exact f.copyBase g h = f
/-- two morphisms from the empty scheme to the same scheme -/
abbrev JBSchemeEmptyFunctions : Type _ := Σ X : Scheme.{0}, (Scheme.empty.{0} ⟶ X) × (Scheme.empty.{0} ⟶ X)
noncomputable abbrev JBSchemeEmptyFunctionsProperty (x : JBSchemeEmptyFunctions) : Prop := by
  rcases x with ⟨X,f,g⟩
  exact f = g
end JBSchemeUnderlyingFunctionsModels
section JBInitialAndTerminalSpectraModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme with its canonical morphism to the spectra of the integers -/
abbrev JBTerminalSpectrum : Type _ := Scheme.{0}
noncomputable abbrev JBTerminalSpectrumProperty (x : JBTerminalSpectrum) : Prop := by
  let X := x
  exact ∀ g : X ⟶ Spec (.of ℤ), g = specZIsTerminal.from X
/-- a morphism into the spectrum of the lifted integers -/
abbrev JBLiftedIntegerSpectrum : Type _ := Σ X : Scheme.{0}, X ⟶ Spec (.of (ULift.{0} ℤ))
noncomputable abbrev JBLiftedIntegerSpectrumProperty (x : JBLiftedIntegerSpectrum) : Prop := by
  rcases x with ⟨X,f⟩
  exact f = specULiftZIsTerminal.from X
/-- a scheme receiving an arrow from the spectrum of the zero ring -/
abbrev JBZeroRingSpectrum : Type _ := Scheme.{0}
noncomputable abbrev JBZeroRingSpectrumProperty (x : JBZeroRingSpectrum) : Prop := by
  let X := x
  exact ∀ g : Spec (.of PUnit.{1}) ⟶ X, g = specPUnitIsInitial.to X
end JBInitialAndTerminalSpectraModels
section JBSchemeCoproductPointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a point of either summand of a binary coproduct of schemes -/
abbrev JBSchemeCoprodPoint : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, ↥X ⊕ ↥Y
noncomputable abbrev JBSchemeCoprodPointProperty (x : JBSchemeCoprodPoint) : Prop := by
  rcases x with ⟨X,Y,x⟩
  exact (coprodMk X Y).symm (coprodMk X Y x) = x
/-- a point of a specified scheme in an indexed family -/
abbrev JBSchemeSigmaPoint : Type _ := Σ I : Type, Σ X : I → Scheme.{0}, Σ i : I, X i
noncomputable abbrev JBSchemeSigmaPointProperty (x : JBSchemeSigmaPoint) : Prop := by
  rcases x with ⟨I,X,i,x⟩
  exact sigmaMk X ⟨i,x⟩ = (Limits.Sigma.ι X i) x
/-- a pair of schemes -/
abbrev JBSchemeSigmaIso : Type _ := Scheme.{0} × Scheme.{0}
noncomputable abbrev JBSchemeSigmaIsoProperty (x : JBSchemeSigmaIso) : Prop := by
  rcases x with ⟨X,Y⟩
  exact let e := coprodIsoSigma X Y; e.hom ≫ e.inv = 𝟙 _
end JBSchemeCoproductPointsModels
section JBProductsOfCoordinateRingsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a pair of commutative rings -/
abbrev JBBinaryProductSpectrum : Type _ := CommRingCat.{0} × CommRingCat.{0}
noncomputable abbrev JBBinaryProductSpectrumProperty (x : JBBinaryProductSpectrum) : Prop := by
  rcases x with ⟨R,S⟩
  exact coprod.inl ≫ coprodSpec R S = Spec.map (CommRingCat.ofHom (RingHom.fst R S))
/-- a family of commutative rings and a marked index -/
abbrev JBSigmaProductSpectrum : Type _ := Σ I : Type, (I → CommRingCat.{0}) × I
noncomputable abbrev JBSigmaProductSpectrumProperty (x : JBSigmaProductSpectrum) : Prop := by
  rcases x with ⟨I,R,i⟩
  exact Limits.Sigma.ι (fun j => Spec (R j)) i ≫ sigmaSpec R = Spec.map (CommRingCat.ofHom (Pi.evalRingHom _ i))
/-- an open subset of a disjoint union of two schemes -/
abbrev JBCoprodPresheafComparison : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⨿ Y).Opens
noncomputable abbrev JBCoprodPresheafComparisonProperty (x : JBCoprodPresheafComparison) : Prop := by
  rcases x with ⟨X,Y,U⟩
  exact let e := Scheme.coprodPresheafObjIso (X := X) (Y := Y) U; e.hom ≫ e.inv = 𝟙 _
end JBProductsOfCoordinateRingsModels
section JBInitialSchemeArrowsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme with the unique map from the empty scheme -/
abbrev JBInitialMap : Type _ := Scheme.{0}
noncomputable abbrev JBInitialMapProperty (x : JBInitialMap) : Prop := by
  let X := x
  exact emptyIsInitial.to X = Scheme.emptyTo X
/-- a morphism of schemes whose source has no points -/
abbrev JBInitialSchemeArrows : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, PLift (IsEmpty X) × (X ⟶ Y)
noncomputable abbrev JBInitialSchemeArrowsProperty (x : JBInitialSchemeArrows) : Prop := by
  rcases x with ⟨X,Y,h,f⟩
  exact letI := h.down; f = (isInitialOfIsEmpty (X := X)).to Y
end JBInitialSchemeArrowsModels
/-- Algebraic primitive element. -/
noncomputable abbrev PrimitiveAlgebraicGenerator (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  {x : E // IsIntegral F x ∧ IntermediateField.adjoin F {x} = ⊤ ∧ Algebra.adjoin F {x} = ⊤}
noncomputable abbrev PrimitiveFieldBasis {E F : Type} [Field F] [Field E] [Algebra F E] (x : PrimitiveAlgebraicGenerator F E) : PowerBasisData F E := PowerBasis.ofAdjoinSimpleEqTop x.property.1 x.property.2.1
noncomputable abbrev PrimitiveAlgebraBasis {E F : Type} [Field F] [Field E] [Algebra F E] (x : PrimitiveAlgebraicGenerator F E) : PowerBasisData F E := PowerBasis.ofAdjoinEqTop' x.property.1 x.property.2.2
noncomputable abbrev PowerBasisTransportedGenerator {E F : Type} [Field F] [Field E] [Algebra F E] (x : PowerBasisData F E) : E := PowerBasis.equivAdjoinSimple x (IntermediateField.AdjoinSimple.gen F x.gen)
noncomputable abbrev PrimitiveActualValue {E F : Type} [Field F] [Field E] [Algebra F E] (x : PrimitiveAlgebraicGenerator F E) : E := x.val
noncomputable abbrev PrimitiveFieldTransport {E F : Type} [Field F] [Field E] [Algebra F E] (x : PrimitiveAlgebraicGenerator F E) : E := PowerBasisTransportedGenerator (PrimitiveFieldBasis x)
noncomputable abbrev PrimitiveAlgebraTransport {E F : Type} [Field F] [Field E] [Algebra F E] (x : PrimitiveAlgebraicGenerator F E) : E := PowerBasisTransportedGenerator (PrimitiveAlgebraBasis x)
/-- Element of the monoid algebra of the square. -/
noncomputable abbrev MulProductSeries (M R : Type) [Monoid M] [CommRing R] : Type :=
  MonoidAlgebra R (M × M)
/-- Element of the iterated monoid algebra. -/
noncomputable abbrev MulNestedSeries (M R : Type) [Monoid M] [CommRing R] : Type :=
  MonoidAlgebra (MonoidAlgebra R M) M
noncomputable abbrev MulProductAdditive {R M : Type} [Monoid M] [CommRing R] (x : MulProductSeries M R) : MulNestedSeries M R := MonoidAlgebra.curryAddEquiv x
noncomputable abbrev MulProductRing {R M : Type} [Monoid M] [CommRing R] (x : MulProductSeries M R) : MulNestedSeries M R := MonoidAlgebra.curryRingEquiv x
noncomputable abbrev MulProductAlgebra {R M : Type} [Monoid M] [CommRing R] (x : MulProductSeries M R) : MulNestedSeries M R := MonoidAlgebra.curryAlgEquiv R x
noncomputable abbrev MulNestedRing {R M : Type} [Monoid M] [CommRing R] (x : MulNestedSeries M R) : MulNestedSeries M R := MonoidAlgebra.commRingEquiv x
noncomputable abbrev MulNestedAlgebra {R M : Type} [Monoid M] [CommRing R] (x : MulNestedSeries M R) : MulNestedSeries M R := MonoidAlgebra.commAlgEquiv R x
/-- Element of the additive monoid algebra of the square. -/
noncomputable abbrev AddProductSeries (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  AddMonoidAlgebra R (M × M)
/-- Element of the iterated additive monoid algebra. -/
noncomputable abbrev AddNestedSeries (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  AddMonoidAlgebra (AddMonoidAlgebra R M) M
noncomputable abbrev AddProductAdditive {R M : Type} [AddMonoid M] [CommRing R] (x : AddProductSeries M R) : AddNestedSeries M R := AddMonoidAlgebra.curryAddEquiv x
noncomputable abbrev AddProductRing {R M : Type} [AddMonoid M] [CommRing R] (x : AddProductSeries M R) : AddNestedSeries M R := AddMonoidAlgebra.curryRingEquiv x
noncomputable abbrev AddProductAlgebra {R M : Type} [AddMonoid M] [CommRing R] (x : AddProductSeries M R) : AddNestedSeries M R := AddMonoidAlgebra.curryAlgEquiv R x
noncomputable abbrev AddNestedRing {R M : Type} [AddMonoid M] [CommRing R] (x : AddNestedSeries M R) : AddNestedSeries M R := AddMonoidAlgebra.commRingEquiv x
noncomputable abbrev AddNestedAlgebra {R M : Type} [AddMonoid M] [CommRing R] (x : AddNestedSeries M R) : AddNestedSeries M R := AddMonoidAlgebra.commAlgEquiv R x
/-- Element of the trivial monoid algebra. -/
noncomputable abbrev MulTrivialSeries (M R : Type) [Monoid M] [CommRing R] : Type :=
  {_z : MonoidAlgebra R M // Subsingleton M}
noncomputable abbrev MulTrivialLinear {R M : Type} [Monoid M] [CommRing R] (x : MulTrivialSeries M R) : R := letI := x.property; MonoidAlgebra.uniqueLinearEquiv R M x.val
noncomputable abbrev MulTrivialRing {R M : Type} [Monoid M] [CommRing R] (x : MulTrivialSeries M R) : R := letI := x.property; MonoidAlgebra.uniqueRingEquiv M x.val
noncomputable abbrev MulTrivialAlgebra {R M : Type} [Monoid M] [CommRing R] (x : MulTrivialSeries M R) : R := letI := x.property; MonoidAlgebra.uniqueAlgEquiv R M x.val
/-- Element of the trivial additive monoid algebra. -/
noncomputable abbrev AddTrivialSeries (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  {_z : AddMonoidAlgebra R M // Subsingleton M}
noncomputable abbrev AddTrivialLinear {R M : Type} [AddMonoid M] [CommRing R] (x : AddTrivialSeries M R) : R := letI := x.property; AddMonoidAlgebra.uniqueLinearEquiv R M x.val
noncomputable abbrev AddTrivialRing {R M : Type} [AddMonoid M] [CommRing R] (x : AddTrivialSeries M R) : R := letI := x.property; AddMonoidAlgebra.uniqueRingEquiv M x.val
noncomputable abbrev AddTrivialAlgebra {R M : Type} [AddMonoid M] [CommRing R] (x : AddTrivialSeries M R) : R := letI := x.property; AddMonoidAlgebra.uniqueAlgEquiv R M x.val
/-- Monoid algebra element and index automorphism. -/
noncomputable abbrev MulSeriesByAuto (M R : Type) [Monoid M] [CommRing R] : Type :=
  MulAut M × MonoidAlgebra R M
noncomputable abbrev MulAutoReindexAdd {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesByAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapDomainAddEquiv R x.1.toEquiv x.2
noncomputable abbrev MulAutoReindexLinear {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesByAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapDomainLinearEquiv R R x.1.toEquiv x.2
noncomputable abbrev MulAutoReindexRing {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesByAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapDomainRingEquiv R x.1 x.2
noncomputable abbrev MulAutoReindexAlgebra {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesByAuto M R) : MonoidAlgebra R M := MonoidAlgebra.domCongr R R x.1 x.2
/-- Additive monoid algebra element and index automorphism. -/
noncomputable abbrev AddSeriesByAuto (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  AddAut M × AddMonoidAlgebra R M
noncomputable abbrev AddAutoReindexAdd {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesByAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapDomainAddEquiv R x.1.toEquiv x.2
noncomputable abbrev AddAutoReindexLinear {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesByAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapDomainLinearEquiv R R x.1.toEquiv x.2
noncomputable abbrev AddAutoReindexRing {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesByAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapDomainRingEquiv R x.1 x.2
noncomputable abbrev AddAutoReindexAlgebra {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesByAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.domCongr R R x.1 x.2
/-- Monoid algebra element and index injection. -/
noncomputable abbrev MulSeriesInjection (M R : Type) [Monoid M] [CommRing R] : Type :=
  (M ↪ M) × MonoidAlgebra R M
noncomputable abbrev MulInjectionPullback {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesInjection M R) : MonoidAlgebra R M := MonoidAlgebra.comapDomain x.1 x.1.injective x.2
noncomputable abbrev MulInjectionHom {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesInjection M R) : MonoidAlgebra R M := MonoidAlgebra.comapDomainAddMonoidHom x.1 x.1.injective x.2
/-- Additive monoid algebra element and index injection. -/
noncomputable abbrev AddSeriesInjection (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  (M ↪ M) × AddMonoidAlgebra R M
noncomputable abbrev AddInjectionPullback {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesInjection M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.comapDomain x.1 x.1.injective x.2
noncomputable abbrev AddInjectionHom {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesInjection M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.comapDomainAddMonoidHom x.1 x.1.injective x.2
/-- Monoid algebra element and marked index. -/
noncomputable abbrev MulSeriesMarkedTerm (M R : Type) [Monoid M] [CommRing R] : Type :=
  M × MonoidAlgebra R M
noncomputable abbrev MulSeriesEraseTerm {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesMarkedTerm M R) : MonoidAlgebra R M := MonoidAlgebra.erase x.1 x.2
noncomputable abbrev MulSeriesZeroTerm {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesMarkedTerm M R) : MonoidAlgebra R M := MonoidAlgebra.update x.1 0 x.2
noncomputable abbrev MulSeriesMarkedSummand {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesMarkedTerm M R) : MonoidAlgebra R M := MonoidAlgebra.singleDistribMulActionHom (R := R) x.1 (x.2.coeff x.1)
noncomputable abbrev MulSeriesMarkedTermSum {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesMarkedTerm M R) : MonoidAlgebra R M := MonoidAlgebra.single x.1 (x.2.coeff x.1)
/-- Additive monoid algebra element and marked index. -/
noncomputable abbrev AddSeriesMarkedTerm (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  M × AddMonoidAlgebra R M
noncomputable abbrev AddSeriesEraseTerm {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesMarkedTerm M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.erase x.1 x.2
noncomputable abbrev AddSeriesZeroTerm {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesMarkedTerm M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.update x.1 0 x.2
noncomputable abbrev AddSeriesMarkedSummand {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesMarkedTerm M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.singleDistribMulActionHom (R := R) x.1 (x.2.coeff x.1)
noncomputable abbrev AddSeriesMarkedTermSum {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesMarkedTerm M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.single x.1 (x.2.coeff x.1)
/-- Monoid algebra element and supporting set. -/
noncomputable abbrev MulSeriesOnSubset (M R : Type) [Monoid M] [CommRing R] : Type :=
  Σ s : Set M, ↥(MonoidAlgebra.supported R R s)
noncomputable abbrev MulSeriesCoeffFamily {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesOnSubset M R) : M →₀ R := MonoidAlgebra.coeffEquiv x.2.val
noncomputable abbrev MulSeriesCoeffAdd {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesOnSubset M R) : M →₀ R := MonoidAlgebra.coeffAddEquiv x.2.val
noncomputable abbrev MulSeriesCoeffLinear {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesOnSubset M R) : M →₀ R := MonoidAlgebra.coeffLinearEquiv R x.2.val
/-- Restricted coefficient family on the monoid. -/
noncomputable abbrev MulSeriesRestrictedFamily (M R : Type) [Monoid M] [CommRing R] : Type :=
  Σ s : Set M, ↥s →₀ R
noncomputable abbrev MulSeriesSupportedForward {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesOnSubset M R) : MulSeriesRestrictedFamily M R := ⟨x.1,MonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) x.1 x.2⟩
noncomputable abbrev MulSeriesSupportedInverse {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesRestrictedFamily M R) : MulSeriesOnSubset M R := ⟨x.1,(MonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) x.1).symm x.2⟩
noncomputable abbrev MulSeriesSupportedRecovery {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesOnSubset M R) : MulSeriesOnSubset M R := MulSeriesSupportedInverse (MulSeriesSupportedForward x)
/-- Additive monoid algebra element and supporting set. -/
noncomputable abbrev AddSeriesOnSubset (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  Σ s : Set M, ↥(AddMonoidAlgebra.supported R R s)
noncomputable abbrev AddSeriesCoeffFamily {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesOnSubset M R) : M →₀ R := AddMonoidAlgebra.coeffEquiv x.2.val
noncomputable abbrev AddSeriesCoeffAdd {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesOnSubset M R) : M →₀ R := AddMonoidAlgebra.coeffAddEquiv x.2.val
noncomputable abbrev AddSeriesCoeffLinear {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesOnSubset M R) : M →₀ R := AddMonoidAlgebra.coeffLinearEquiv R x.2.val
/-- Restricted coefficient family on the additive monoid. -/
noncomputable abbrev AddSeriesRestrictedFamily (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  Σ s : Set M, ↥s →₀ R
noncomputable abbrev AddSeriesSupportedForward {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesOnSubset M R) : AddSeriesRestrictedFamily M R := ⟨x.1,AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) x.1 x.2⟩
noncomputable abbrev AddSeriesSupportedInverse {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesRestrictedFamily M R) : AddSeriesOnSubset M R := ⟨x.1,(AddMonoidAlgebra.supportedEquivFinsupp (R := R) (S := R) x.1).symm x.2⟩
noncomputable abbrev AddSeriesSupportedRecovery {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesOnSubset M R) : AddSeriesOnSubset M R := AddSeriesSupportedInverse (AddSeriesSupportedForward x)
/-- Monoid algebra element and coefficient automorphism. -/
noncomputable abbrev MulSeriesCoeffAuto (M R : Type) [Monoid M] [CommRing R] : Type :=
  (R ≃ₐ[ℤ] R) × MonoidAlgebra R M
noncomputable abbrev MulAutoCoeffAdd {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesCoeffAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapAddEquiv M x.1.toRingEquiv.toAddEquiv x.2
noncomputable abbrev MulAutoCoeffRing {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesCoeffAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapRingEquiv M x.1.toRingEquiv x.2
noncomputable abbrev MulAutoCoeffAlgebra {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesCoeffAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapAlgEquiv ℤ M x.1 x.2
noncomputable abbrev MulAutoCoeffAut {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesCoeffAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapRangeAlgAut ℤ M x.1 x.2
noncomputable abbrev MulAutoCoeffHom {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesCoeffAuto M R) : MonoidAlgebra R M := MonoidAlgebra.mapAlgHom M x.1.toAlgHom x.2
/-- Additive monoid algebra element and coefficient automorphism. -/
noncomputable abbrev AddSeriesCoeffAuto (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  (R ≃ₐ[ℤ] R) × AddMonoidAlgebra R M
noncomputable abbrev AddAutoCoeffAdd {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesCoeffAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapAddEquiv M x.1.toRingEquiv.toAddEquiv x.2
noncomputable abbrev AddAutoCoeffRing {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesCoeffAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapRingEquiv M x.1.toRingEquiv x.2
noncomputable abbrev AddAutoCoeffAlgebra {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesCoeffAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapAlgEquiv ℤ M x.1 x.2
noncomputable abbrev AddAutoCoeffAut {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesCoeffAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapAlgAut ℤ M x.1 x.2
noncomputable abbrev AddAutoCoeffHom {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesCoeffAuto M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.mapAlgHom M x.1.toAlgHom x.2
/-- Sum in additive notation. -/
noncomputable abbrev MulSeriesRelabel (M R : Type) [Monoid M] [CommRing R] : Type :=
  AddMonoidAlgebra R (Additive M)
noncomputable abbrev MulSeriesChangeRing {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesRelabel M R) : MonoidAlgebra R M := (MonoidAlgebra.toAdditive R M).symm x
noncomputable abbrev MulSeriesChangeAlgebra {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesRelabel M R) : MonoidAlgebra R M := (MonoidAlgebra.toAdditiveAlgEquiv R R M).symm x
noncomputable abbrev MulSeriesConstantProjection {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesRelabel M R) : MonoidAlgebra R M := MonoidAlgebra.singleOneAlgHom (R := R) (x.coeff 0)
noncomputable abbrev MulSeriesConstantInsertion {R M : Type} [Monoid M] [CommRing R] (x : MulSeriesRelabel M R) : MonoidAlgebra R M := MonoidAlgebra.single 1 (x.coeff 0)
/-- Sum in multiplicative notation. -/
noncomputable abbrev AddSeriesRelabel (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  MonoidAlgebra R (Multiplicative M)
noncomputable abbrev AddSeriesChangeRing {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesRelabel M R) : AddMonoidAlgebra R M := (AddMonoidAlgebra.toMultiplicative R M).symm x
noncomputable abbrev AddSeriesChangeAlgebra {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesRelabel M R) : AddMonoidAlgebra R M := (AddMonoidAlgebra.toMultiplicativeAlgEquiv R R M).symm x
noncomputable abbrev AddSeriesConstantProjection {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesRelabel M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.singleZeroAlgHom (R := R) (x.coeff 1)
noncomputable abbrev AddSeriesConstantInsertion {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesRelabel M R) : AddMonoidAlgebra R M := AddMonoidAlgebra.single 0 (x.coeff 1)
/-- Element of the opposite ring of the monoid algebra. -/
noncomputable abbrev MulOppositeSeriesRing (M R : Type) [Monoid M] [Ring R] : Type :=
  MulOpposite (MonoidAlgebra R M)
/-- Element of the algebra of the opposite monoid. -/
noncomputable abbrev MulOppositeSeriesMonoid (M R : Type) [Monoid M] [Ring R] : Type :=
  MonoidAlgebra (MulOpposite R) (MulOpposite M)
noncomputable abbrev MulOppositeSeriesForward {R M : Type} [Monoid M] [Ring R] (x : MulOppositeSeriesRing M R) : MulOppositeSeriesMonoid M R := MonoidAlgebra.opRingEquiv x
noncomputable abbrev MulOppositeSeriesInverse {R M : Type} [Monoid M] [Ring R] (x : MulOppositeSeriesMonoid M R) : MulOppositeSeriesRing M R := MonoidAlgebra.opRingEquiv.symm x
noncomputable abbrev MulOppositeSeriesRound {R M : Type} [Monoid M] [Ring R] (x : MulOppositeSeriesRing M R) : MulOppositeSeriesRing M R := MulOppositeSeriesInverse (MulOppositeSeriesForward x)
/-- Element of the opposite ring of the additive monoid algebra. -/
noncomputable abbrev AddOppositeSeriesRing (M R : Type) [AddMonoid M] [Ring R] : Type :=
  MulOpposite (AddMonoidAlgebra R M)
/-- Element of the algebra of the opposite additive monoid. -/
noncomputable abbrev AddOppositeSeriesMonoid (M R : Type) [AddMonoid M] [Ring R] : Type :=
  AddMonoidAlgebra (MulOpposite R) (AddOpposite M)
noncomputable abbrev AddOppositeSeriesForward {R M : Type} [AddMonoid M] [Ring R] (x : AddOppositeSeriesRing M R) : AddOppositeSeriesMonoid M R := AddMonoidAlgebra.opRingEquiv x
noncomputable abbrev AddOppositeSeriesInverse {R M : Type} [AddMonoid M] [Ring R] (x : AddOppositeSeriesMonoid M R) : AddOppositeSeriesRing M R := AddMonoidAlgebra.opRingEquiv.symm x
noncomputable abbrev AddOppositeSeriesRound {R M : Type} [AddMonoid M] [Ring R] (x : AddOppositeSeriesRing M R) : AddOppositeSeriesRing M R := AddOppositeSeriesInverse (AddOppositeSeriesForward x)
/-- Element of the graded direct sum. -/
noncomputable abbrev AddSeriesDirectSum (M R : Type) [AddMonoid M] [CommRing R] : Type :=
  DirectSum M (fun _ => R)
noncomputable abbrev AddSeriesDirectSumSet {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesDirectSum M R) : AddMonoidAlgebra R M := by classical exact (addMonoidAlgebraEquivDirectSum).symm x
noncomputable abbrev AddSeriesDirectSumAdd {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesDirectSum M R) : AddMonoidAlgebra R M := by classical exact (addMonoidAlgebraAddEquivDirectSum).symm x
noncomputable abbrev AddSeriesDirectSumRing {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesDirectSum M R) : AddMonoidAlgebra R M := by classical exact (addMonoidAlgebraRingEquivDirectSum).symm x
noncomputable abbrev AddSeriesDirectSumAlgebra {R M : Type} [AddMonoid M] [CommRing R] (x : AddSeriesDirectSum M R) : AddMonoidAlgebra R M := by classical exact (addMonoidAlgebraAlgEquivDirectSum (R := R)).symm x
/-- Word in the chosen free group basis. -/
noncomputable abbrev MulChosenBasisWord (G : Type) [Group G] [IsFreeGroup G] : Type :=
  FreeGroup (IsFreeGroup.Generators G)
noncomputable abbrev MulWriteBasisWord {G : Type} [Group G] [IsFreeGroup G] (x : G) : MulChosenBasisWord G := IsFreeGroup.toFreeGroup G x
noncomputable abbrev MulReadBasisWord {G : Type} [Group G] [IsFreeGroup G] (x : MulChosenBasisWord G) : G := IsFreeGroup.mulEquiv G x
noncomputable abbrev MulLiftBasisWord {G : Type} [Group G] [IsFreeGroup G] (x : MulChosenBasisWord G) : G := FreeGroup.lift (IsFreeGroup.of (G := G)) x
noncomputable abbrev MulRoundBasisWord {G : Type} [Group G] [IsFreeGroup G] (x : G) : G := MulReadBasisWord (MulWriteBasisWord x)
/-- Word in the chosen free additive group basis. -/
noncomputable abbrev AddChosenBasisWord (G : Type) [AddGroup G] [IsFreeAddGroup G] : Type :=
  FreeAddGroup (IsFreeAddGroup.Generators G)
noncomputable abbrev AddWriteBasisWord {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : G) : AddChosenBasisWord G := IsFreeAddGroup.toFreeAddGroup G x
noncomputable abbrev AddReadBasisWord {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddChosenBasisWord G) : G := IsFreeAddGroup.addEquiv G x
noncomputable abbrev AddLiftBasisWord {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddChosenBasisWord G) : G := FreeAddGroup.lift (IsFreeAddGroup.of (G := G)) x
noncomputable abbrev AddRoundBasisWord {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : G) : G := AddReadBasisWord (AddWriteBasisWord x)
/-- Generator assignment and marked index in the free group basis. -/
noncomputable abbrev MulBasisAssignment (G : Type) [Group G] [IsFreeGroup G] : Type :=
  (IsFreeGroup.Generators G → G) × IsFreeGroup.Generators G
noncomputable abbrev MulAssignmentByLift {G : Type} [Group G] [IsFreeGroup G] (x : MulBasisAssignment G) : G := IsFreeGroup.lift x.1 (IsFreeGroup.of x.2)
noncomputable abbrev MulAssignmentByBasis {G : Type} [Group G] [IsFreeGroup G] (x : MulBasisAssignment G) : G := FreeGroupBasis.lift (IsFreeGroup.basis G) x.1 (IsFreeGroup.of x.2)
noncomputable abbrev MulAssignmentGiven {G : Type} [Group G] [IsFreeGroup G] (x : MulBasisAssignment G) : G := x.1 x.2
/-- Generator assignment and marked index in the free additive group basis. -/
noncomputable abbrev AddBasisAssignment (G : Type) [AddGroup G] [IsFreeAddGroup G] : Type :=
  (IsFreeAddGroup.Generators G → G) × IsFreeAddGroup.Generators G
noncomputable abbrev AddAssignmentByLift {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddBasisAssignment G) : G := IsFreeAddGroup.lift x.1 (IsFreeAddGroup.of x.2)
noncomputable abbrev AddAssignmentByBasis {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddBasisAssignment G) : G := FreeAddGroupBasis.lift (IsFreeAddGroup.basis G) x.1 (IsFreeAddGroup.of x.2)
noncomputable abbrev AddAssignmentGiven {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddBasisAssignment G) : G := x.1 x.2
/-- Marked change of the free group basis. -/
noncomputable abbrev MulBasisChange (G : Type) [Group G] [IsFreeGroup G] : Type :=
  Equiv.Perm (IsFreeGroup.Generators G) × MulAut G × (IsFreeGroup.Generators G)
noncomputable abbrev MulBasisChangeValue {G : Type} [Group G] [IsFreeGroup G] (x : MulBasisChange G) : G := FreeGroupBasis.map (FreeGroupBasis.reindex (IsFreeGroup.basis G) x.1) x.2.1 x.2.2
noncomputable abbrev MulBasisChangeRev {G : Type} [Group G] [IsFreeGroup G] (x : MulBasisChange G) : G := FreeGroupBasis.reindex (FreeGroupBasis.map (IsFreeGroup.basis G) x.2.1) x.1 x.2.2
noncomputable abbrev MulBasisChangeExplicit {G : Type} [Group G] [IsFreeGroup G] (x : MulBasisChange G) : G := x.2.1 ((IsFreeGroup.basis G) (x.1.symm x.2.2))
/-- Marked change of the free additive group basis. -/
noncomputable abbrev AddBasisChange (G : Type) [AddGroup G] [IsFreeAddGroup G] : Type :=
  Equiv.Perm (IsFreeAddGroup.Generators G) × AddAut G × (IsFreeAddGroup.Generators G)
noncomputable abbrev AddBasisChangeValue {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddBasisChange G) : G := FreeAddGroupBasis.map (FreeAddGroupBasis.reindex (IsFreeAddGroup.basis G) x.1) x.2.1 x.2.2
noncomputable abbrev AddBasisChangeRev {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddBasisChange G) : G := FreeAddGroupBasis.reindex (FreeAddGroupBasis.map (IsFreeAddGroup.basis G) x.2.1) x.1 x.2.2
noncomputable abbrev AddBasisChangeExplicit {G : Type} [AddGroup G] [IsFreeAddGroup G] (x : AddBasisChange G) : G := x.2.1 ((IsFreeAddGroup.basis G) (x.1.symm x.2.2))
/-- An indexed family with the free universal property and a marked index. -/
structure MulUniversalFamily (G : Type) [Group G] where
  I : Type
  gen : I → G
  law : ∀ {H : Type} [Group H] (f : I → H), ∃! F : G →* H, ∀ i, F (gen i) = f i
  i : I
/-- Marked universal generating system. -/
noncomputable abbrev MulUniversalGenerators (G : Type) [Group G] : Type 1 :=
  MulUniversalFamily G
noncomputable abbrev MulUniversalBasisEntry {G : Type} [Group G] (x : MulUniversalGenerators G) : G := FreeGroupBasis.ofUniqueLift x.I x.gen (@x.law) x.i
noncomputable abbrev MulUniversalBasisCanonical {G : Type} [Group G] (x : MulUniversalGenerators G) : G := FreeGroup.lift x.gen (FreeGroupBasis.ofFreeGroup x.I x.i)
/-- An indexed family with the free universal property and a marked index. -/
structure AddUniversalFamily (G : Type) [AddGroup G] where
  I : Type
  gen : I → G
  law : ∀ {H : Type} [AddGroup H] (f : I → H), ∃! F : G →+ H, ∀ i, F (gen i) = f i
  i : I
/-- Marked universal additive generating system. -/
noncomputable abbrev AddUniversalGenerators (G : Type) [AddGroup G] : Type 1 :=
  AddUniversalFamily G
noncomputable abbrev AddUniversalBasisEntry {G : Type} [AddGroup G] (x : AddUniversalGenerators G) : G := FreeAddGroupBasis.ofUniqueLift x.I x.gen (@x.law) x.i
noncomputable abbrev AddUniversalBasisCanonical {G : Type} [AddGroup G] (x : AddUniversalGenerators G) : G := FreeAddGroup.lift x.gen (FreeAddGroupBasis.ofFreeAddGroup x.I x.i)
/-- Word on one generator. -/
noncomputable abbrev OneLetterGroupWord : Type :=
  FreeGroup Unit
noncomputable abbrev OneLetterPowerWord (x : OneLetterGroupWord) : OneLetterGroupWord := FreeGroup.mulEquivIntOfUnique.symm (Multiplicative.ofAdd (FreeGroup.equivIntOfUnique x))
/-- Additive word on one generator. -/
noncomputable abbrev OneLetterAddWord : Type :=
  FreeAddGroup Unit
noncomputable abbrev OneLetterAddMultiple (x : OneLetterAddWord) : OneLetterAddWord := FreeAddGroup.addEquivIntOfUnique.symm (FreeAddGroup.addEquivIntOfUnique x)
/-- Abelian word on one generator. -/
noncomputable abbrev OneLetterAbelianWord : Type :=
  FreeAbelianGroup Unit
noncomputable abbrev OneLetterAbelianMultiple (x : OneLetterAbelianWord) : OneLetterAbelianWord := (FreeAbelianGroup.uniqueEquiv Unit).symm (FreeAbelianGroup.uniqueEquiv Unit x)
/-- Isomorphism from the free abelian group. -/
noncomputable abbrev AbelianWordIsomorphism (I M : Type) : Type :=
  FreeAbelianGroup I ≃+ FreeAbelianGroup M
/-- Isomorphism from the free group. -/
noncomputable abbrev FreeWordIsomorphism (I M : Type) : Type :=
  FreeGroup I ≃* FreeGroup M
noncomputable abbrev FreeRankViaGroup {M I : Type} (x : AbelianWordIsomorphism I M) : ChoiceOfBijection I M := Equiv.ofFreeAbelianGroupEquiv x
noncomputable abbrev FreeRankViaLinear {M I : Type} (x : AbelianWordIsomorphism I M) : ChoiceOfBijection I M := Equiv.ofFreeAbelianGroupLinearEquiv x.toIntLinearEquiv
noncomputable abbrev FreeRankViaBases {M I : Type} (x : AbelianWordIsomorphism I M) : ChoiceOfBijection I M := ((FreeAbelianGroup.basis I).map x.toIntLinearEquiv).indexEquiv (FreeAbelianGroup.basis M)
noncomputable abbrev FreeRankViaFreeGroup {M I : Type} (x : FreeWordIsomorphism I M) : ChoiceOfBijection I M := Equiv.ofFreeGroupEquiv x
noncomputable abbrev FreeRankViaAbelianization {M I : Type} (x : FreeWordIsomorphism I M) : ChoiceOfBijection I M := Equiv.ofFreeAbelianGroupEquiv (MulEquiv.toAdditive x.abelianizationCongr)
/-- Relabeling of a formal integer sum. -/
noncomputable abbrev AbelianRelabeling (I M : Type) : Type :=
  (I ≃ M) × FreeAbelianGroup I
noncomputable abbrev AbelianRelabelEquivalence {M I : Type} (x : AbelianRelabeling I M) : FreeAbelianGroup M := FreeAbelianGroup.equivOfEquiv x.1 x.2
noncomputable abbrev AbelianRelabelAction {M I : Type} (x : AbelianRelabeling I M) : FreeAbelianGroup M := FreeAbelianGroup.seqAddGroupHom (FreeAbelianGroup.of (x.1 : I → M)) x.2
section JBProjectiveChartPullbacksModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a section of the projective structure sheaf and a graded map defining a morphism -/
abbrev JBProjFractionPullback : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ S : CommRingCat.{0}, Σ B : ℕ → AddSubgroup S, Σ k : GradedRing B, letI := k; Σ f : GradedRingHom A B, PLift (HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map f) × Σ U : TopologicalSpace.Opens (ProjectiveSpectrum.top A), (ProjectiveSpectrum.Proj.structureSheaf A).obj.obj (Opposite.op U)
noncomputable abbrev JBProjFractionPullbackProperty (x : JBProjFractionPullback) : Prop := by
  rcases x with ⟨R,A,g,S,B,k,f,h,U,s⟩
  exact letI := g; letI := k; let V : TopologicalSpace.Opens (ProjectiveSpectrum B) := ⟨(ProjectiveSpectrum.comap f h.down) ⁻¹' U.carrier, U.isOpen.preimage (ProjectiveSpectrum.comap f h.down).continuous⟩; (ProjectiveSpectrum.StructureSheaf.isLocallyFraction B).pred (Proj.comapStructureSheafFun f h.down U V (by exact fun _ h => h) s.val)
/-- a homogeneous generating family for the irrelevant ideal and a projective point -/
abbrev JBProjGeneratedCharts : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ I : Type, Σ f : I → R, Σ n : I → ℕ, PLift (∀ i, f i ∈ A (n i)) × PLift (∀ i, 0 < n i) × PLift ((HomogeneousIdeal.irrelevant A).toIdeal ≤ Ideal.span (Set.range f)) × ↥(Proj A)
noncomputable abbrev JBProjGeneratedChartsProperty (x : JBProjGeneratedCharts) : Prop := by
  rcases x with ⟨R,A,g,I,f,n,d,k,h,x⟩
  exact letI := g; let U := Proj.affineOpenCoverOfIrrelevantLESpan A f d.down k.down h.down; x ∈ Set.range (U.f (U.idx x))
end JBProjectiveChartPullbacksModels
section JBAffineImageFactorizationsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of schemes with affine target -/
abbrev JBAffineImageFactor : Type _ := Σ X : Scheme.{0}, Σ A : CommRingCat.{0}, X ⟶ Spec A
noncomputable abbrev JBAffineImageFactorProperty (x : JBAffineImageFactor) : Prop := by
  rcases x with ⟨X,A,f⟩
  exact specTargetImageFactorization f ≫ Spec.map (specTargetImageRingHom f) = f
/-- the ring map from an affine target to the coordinate ring of the image -/
abbrev JBAffineImageQuotient : Type _ := Σ X : Scheme.{0}, Σ A : CommRingCat.{0}, X ⟶ Spec A
noncomputable abbrev JBAffineImageQuotientProperty (x : JBAffineImageQuotient) : Prop := by
  rcases x with ⟨X,A,f⟩
  exact Function.Surjective (specTargetImageRingHom f : A ⟶ specTargetImage f).hom
/-- a morphism into a spectrum with its image ideal -/
abbrev JBAffineImageKernel : Type _ := Σ X : Scheme.{0}, Σ A : CommRingCat.{0}, X ⟶ Spec A
noncomputable abbrev JBAffineImageKernelProperty (x : JBAffineImageKernel) : Prop := by
  rcases x with ⟨X,A,f⟩
  exact RingHom.ker (specTargetImageRingHom f).hom = specTargetImageIdeal f
end JBAffineImageFactorizationsModels
section JBAffineSchemeDualityModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a bundled affine scheme -/
abbrev JBAffineDuality : Type _ := AffineScheme.{0}
noncomputable abbrev JBAffineDualityProperty (x : JBAffineDuality) : Prop := by
  let X := x
  exact let e := AffineScheme.equivCommRingCat.unitIso.app X; e.hom ≫ e.inv = 𝟙 X
/-- a commutative ring considered through its affine spectrum -/
abbrev JBAffineRingRecovery : Type _ := CommRingCat.{0}
noncomputable abbrev JBAffineRingRecoveryProperty (x : JBAffineRingRecovery) : Prop := by
  let R := x
  exact Nonempty (AffineScheme.Γ.obj (Opposite.op (AffineScheme.Spec.obj (Opposite.op R))) ≅ R)
/-- a morphism between affine schemes -/
abbrev JBAffineBundledMap : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, PLift (IsAffine X) × PLift (IsAffine Y) × (X ⟶ Y)
noncomputable abbrev JBAffineBundledMapProperty (x : JBAffineBundledMap) : Prop := by
  rcases x with ⟨X,Y,h,k,f⟩
  exact letI := h.down; letI := k.down; let g : AffineScheme.mk X h.down ⟶ AffineScheme.of Y := AffineScheme.ofHom f; AffineScheme.forgetToScheme.map g = f
end JBAffineSchemeDualityModels
section JBAffineArrowDualityModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a homomorphism of commutative rings -/
abbrev JBRingArrowSpec : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, R ⟶ S
noncomputable abbrev JBRingArrowSpecProperty (x : JBRingArrowSpec) : Prop := by
  rcases x with ⟨R,S,f⟩
  exact let e := arrowIsoΓSpecOfIsAffine f; e.hom ≫ e.inv = 𝟙 _
/-- a morphism of affine schemes -/
abbrev JBSchemeArrowSpec : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, PLift (IsAffine X) × PLift (IsAffine Y) × (X ⟶ Y)
noncomputable abbrev JBSchemeArrowSpecProperty (x : JBSchemeArrowSpec) : Prop := by
  rcases x with ⟨X,Y,h,k,f⟩
  exact letI := h.down; letI := k.down; let e := arrowIsoSpecΓOfIsAffine f; e.hom ≫ e.inv = 𝟙 _
/-- a ring map and a prime of its codomain -/
abbrev JBSchemeStalkArrow : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, (R ⟶ S) × PrimeSpectrum S
noncomputable abbrev JBSchemeStalkArrowProperty (x : JBSchemeStalkArrow) : Prop := by
  rcases x with ⟨R,S,f,p⟩
  exact let e := Scheme.arrowStalkMapSpecIso f p; e.hom ≫ e.inv = 𝟙 _
end JBAffineArrowDualityModels
section JBAffineOpenIdentificationsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an affine scheme with its canonical map to the spectrum of global sections -/
abbrev JBSchemeSpecIdentity : Type _ := Σ X : Scheme.{0}, PLift (IsAffine X)
noncomputable abbrev JBSchemeSpecIdentityProperty (x : JBSchemeSpecIdentity) : Prop := by
  rcases x with ⟨X,h⟩
  exact letI := h.down; X.isoSpec.inv ≫ X.toSpecΓ = 𝟙 _
/-- an affine open in a scheme -/
abbrev JBSchemeOpenEvaluation : Type _ := Σ X : Scheme.{0}, X.affineOpens
noncomputable abbrev JBSchemeOpenEvaluationProperty (x : JBSchemeOpenEvaluation) : Prop := by
  rcases x with ⟨X,U⟩
  exact U.property.isoSpec.hom = U.val.toSpecΓ
/-- an open immersion and an affine open in its source -/
abbrev JBOpenImmersionAffines : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × X.affineOpens
noncomputable abbrev JBOpenImmersionAffinesProperty (x : JBOpenImmersionAffines) : Prop := by
  rcases x with ⟨X,Y,f,h,U⟩
  exact letI := h.down; let e := IsOpenImmersion.affineOpensEquiv f; e.symm (e U) = U
end JBAffineOpenIdentificationsModels
section JBAffineOpenCoverRingsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an affine open cover with a marked member -/
abbrev JBAffineCoverCharts : Type _ := Σ X : Scheme.{0}, Σ I : Type, Σ U : I → X.Opens, PLift (TopologicalSpace.IsOpenCover U) × PLift (∀ i, IsAffineOpen (U i)) × I
noncomputable abbrev JBAffineCoverChartsProperty (x : JBAffineCoverCharts) : Prop := by
  rcases x with ⟨X,I,U,h,k,i⟩
  exact (Scheme.AffineOpenCover.ofIsOpenCover U h.down k.down).X i = Γ(X, U i)
/-- a map into an affine scheme and an ideal annihilated by its map of global sections -/
abbrev JBSchemeQuotientLift : Type _ := Σ X : Scheme.{0}, Σ A : CommRingCat.{0}, Σ f : X ⟶ Spec A, {I : Ideal A // I ≤ RingHom.ker ((Scheme.ΓSpecIso A).inv ≫ f.appTop).hom}
noncomputable abbrev JBSchemeQuotientLiftProperty (x : JBSchemeQuotientLift) : Prop := by
  rcases x with ⟨X,A,f,I,h⟩
  exact f.liftQuotient I h ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)) = f
end JBAffineOpenCoverRingsModels
section JBPrincipalOpenComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a ring map and an element of the source ring -/
abbrev JBSpecRestrictionArrow : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, (R ⟶ S) × R
noncomputable abbrev JBSpecRestrictionArrowProperty (x : JBSpecRestrictionArrow) : Prop := by
  rcases x with ⟨R,S,f,r⟩
  exact let e := SpecMapRestrictBasicOpenIso f r; e.hom ≫ e.inv = 𝟙 _
/-- a scheme morphism and a section over an affine open with affine preimage -/
abbrev JBSchemeAwayArrow : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ U : Y.Opens, PLift (IsAffineOpen U) × PLift (IsAffineOpen (f ⁻¹ᵁ U)) × Γ(Y,U)
noncomputable abbrev JBSchemeAwayArrowProperty (x : JBSchemeAwayArrow) : Prop := by
  rcases x with ⟨X,Y,f,U,h,k,r⟩
  exact let e := IsAffineOpen.appBasicOpenIsoAwayMap f h.down k.down r; e.hom ≫ e.inv = 𝟙 _
end JBPrincipalOpenComparisonsModels
section JBOpenStalkComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a section over an affine open subset -/
abbrev JBAffineSectionSpec : Type _ := Σ X : Scheme.{0}, Σ U : X.affineOpens, Γ(X,U.val)
noncomputable abbrev JBAffineSectionSpecProperty (x : JBAffineSectionSpec) : Prop := by
  rcases x with ⟨X,U,f⟩
  exact IsIso (U.property.basicOpenSectionsToAffine f)
/-- an affine open in an open subscheme -/
abbrev JBAffineOpenRestrict : Type _ := Σ X : Scheme.{0}, Σ U : X.Opens, U.toScheme.affineOpens
noncomputable abbrev JBAffineOpenRestrictProperty (x : JBAffineOpenRestrict) : Prop := by
  rcases x with ⟨X,U,V⟩
  exact (affineOpensRestrict U).symm (affineOpensRestrict U V) = V
/-- a marked point with compatible affine neighborhoods for a map of schemes -/
abbrev JBAffineStalkCompare : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ U : Y.affineOpens, Σ V : X.affineOpens, PLift (V.val ≤ f ⁻¹ᵁ U.val) × ↥V.val
noncomputable abbrev JBAffineStalkCompareProperty (x : JBAffineStalkCompare) : Prop := by
  rcases x with ⟨X,Y,f,U,V,h,x⟩
  exact let e := IsAffineOpen.arrowStalkMapIso f U.val U.property V.val V.property h.down x.property; e.hom ≫ e.inv = 𝟙 _
end JBOpenStalkComparisonsModels
section JBSchemeImageMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of schemes with its scheme theoretic image -/
abbrev JBSchemeImageFactorization : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, X ⟶ Y
noncomputable abbrev JBSchemeImageFactorizationProperty (x : JBSchemeImageFactorization) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact (f.toImage : X ⟶ f.image) ≫ f.imageι = f
/-- a scheme morphism with the lift to its image obtained by gluing -/
abbrev JBSchemeImageGluing : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, X ⟶ Y
noncomputable abbrev JBSchemeImageGluingProperty (x : JBSchemeImageGluing) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact f.toImageAux = f.toImage
end JBSchemeImageMapsModels
section JBComponentIdealSheavesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an irreducible component of a Noetherian scheme -/
abbrev JBComponentIdealData : Type _ := Σ X : Scheme.{0}, PLift (IsNoetherian X) × {Z : Set X // Z ∈ irreducibleComponents X}
noncomputable abbrev JBComponentIdealDataProperty (x : JBComponentIdealData) : Prop := by
  rcases x with ⟨X,h,Z,k⟩
  exact letI := h.down; X.irreducibleComponentIdeal Z k = (X.irreducibleComponentOpen Z).ι.ker
/-- a component of a Noetherian scheme with its induced scheme structure -/
abbrev JBComponentClosedData : Type _ := Σ X : Scheme.{0}, PLift (IsNoetherian X) × {Z : Set X // Z ∈ irreducibleComponents X}
noncomputable abbrev JBComponentClosedDataProperty (x : JBComponentClosedData) : Prop := by
  rcases x with ⟨X,h,Z,k⟩
  exact letI := h.down; IsClosedImmersion (X.irreducibleComponentι Z k : X.irreducibleComponent Z k ⟶ X)
end JBComponentIdealSheavesModels
section JBRecoveringIdealSheavesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an ideal sheaf on an affine scheme -/
abbrev JBIdealAffineRecovery : Type _ := Σ X : Scheme.{0}, PLift (IsAffine X) × X.IdealSheafData
noncomputable abbrev JBIdealAffineRecoveryProperty (x : JBIdealAffineRecovery) : Prop := by
  rcases x with ⟨X,h,I⟩
  exact letI := h.down; let e := Scheme.IdealSheafData.equivOfIsAffine (X := X); e.symm (e I) = I
/-- an ideal sheaf with its ideals on all affine opens -/
abbrev JBIdealFamilyRecovery : Type _ := Σ X : Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBIdealFamilyRecoveryProperty (x : JBIdealFamilyRecovery) : Prop := by
  rcases x with ⟨X,I⟩
  exact Scheme.IdealSheafData.ofIdeals I.ideal = I
/-- an ideal sheaf and its subscheme inclusion -/
abbrev JBIdealKernelAdjunction : Type _ := Σ X : Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBIdealKernelAdjunctionProperty (x : JBIdealKernelAdjunction) : Prop := by
  rcases x with ⟨X,I⟩
  exact IsIso (X.kerAdjunction.unit.app I)
end JBRecoveringIdealSheavesModels
section JBSubschemeChartComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an ideal sheaf and its subscheme constructed by gluing -/
abbrev JBIdealGluedScheme : Type _ := Σ X : Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBIdealGluedSchemeProperty (x : JBIdealGluedScheme) : Prop := by
  rcases x with ⟨X,I⟩
  exact let e := I.subschemeIso; e.hom ≫ e.inv = 𝟙 _
/-- an ideal sheaf and an affine open of its ambient scheme -/
abbrev JBIdealChartRing : Type _ := Σ X : Scheme.{0}, X.IdealSheafData × X.affineOpens
noncomputable abbrev JBIdealChartRingProperty (x : JBIdealChartRing) : Prop := by
  rcases x with ⟨X,I,U⟩
  exact let e := I.subschemeObjIso U; e.hom ≫ e.inv = 𝟙 _
/-- an affine chart of a closed subscheme presented by an ideal sheaf -/
abbrev JBIdealChartSpace : Type _ := Σ X : Scheme.{0}, X.IdealSheafData × X.affineOpens
noncomputable abbrev JBIdealChartSpaceProperty (x : JBIdealChartSpace) : Prop := by
  rcases x with ⟨X,I,U⟩
  exact let e := I.glueDataObjCarrierIso U; e.hom ≫ e.inv = 𝟙 _
end JBSubschemeChartComparisonsModels
section JBSmallSiteGenerationModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme equipped with its small etale site -/
abbrev JBSmallEtaleSite : Type _ := Scheme.{0}
noncomputable abbrev JBSmallEtaleSiteProperty (x : JBSmallEtaleSite) : Prop := by
  let X := x
  exact X.smallEtaleTopology = X.smallEtalePretopology.toGrothendieck
/-- a scheme equipped with the site of open immersions -/
abbrev JBSmallOpenSite : Type _ := Scheme.{0}
noncomputable abbrev JBSmallOpenSiteProperty (x : JBSmallOpenSite) : Prop := by
  let X := x
  exact X.smallGrothendieckTopology (Q := @IsOpenImmersion) (P := @IsOpenImmersion) = (X.smallPretopology (P := @IsOpenImmersion) (Q := @IsOpenImmersion)).toGrothendieck
end JBSmallSiteGenerationModels
section JBQuasiCompactOpenCoversModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a quasi compact open covering of a scheme -/
abbrev JBQuasiCompactRecovery : Type _ := Σ S : Scheme.{0}, Scheme.Cover.{0} (Scheme.propQCPrecoverage (@IsOpenImmersion)) S
noncomputable abbrev JBQuasiCompactRecoveryProperty (x : JBQuasiCompactRecovery) : Prop := by
  rcases x with ⟨S,U⟩
  exact U.forgetQc.ofQuasiCompactCover = U
/-- a quasi compact open cover with its small replacement -/
abbrev JBQuasiCompactResize : Type _ := Σ S : Scheme.{0}, Scheme.Cover.{0} (Scheme.propQCPrecoverage (@IsOpenImmersion)) S
noncomputable abbrev JBQuasiCompactResizeProperty (x : JBQuasiCompactResize) : Prop := by
  rcases x with ⟨S,U⟩
  exact QuasiCompactCover U.forgetQc.qculift.toPreZeroHypercover
end JBQuasiCompactOpenCoversModels
section JBGeometricEtalePointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a geometric point of a scheme and an etale object over it -/
abbrev JBSmallEtalePoint : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsSepClosed K) × Σ S : Scheme.{0}, (Spec (.of K) ⟶ S) × S.Etale
noncomputable abbrev JBSmallEtalePointProperty (x : JBSmallEtalePoint) : Prop := by
  rcases x with ⟨K,k,h,S,s,X⟩
  exact letI := k; letI := h.down; Function.Surjective (Scheme.pointSmallEtaleFiberObjToPreimage s (s₀ := s default) rfl (X := X))
/-- a morphism of schemes with a geometric point on its source -/
abbrev JBBigEtalePoint : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsSepClosed K) × Σ S : Scheme.{0}, Σ T : Scheme.{0}, (S ⟶ T) × (Spec (.of K) ⟶ S)
noncomputable abbrev JBBigEtalePointProperty (x : JBBigEtalePoint) : Prop := by
  rcases x with ⟨K,k,h,S,T,f,s⟩
  exact letI := k; letI := h.down; (Scheme.geometricFiber K).fiber.map f s = s ≫ f
end JBGeometricEtalePointsModels
section JBEtaleCoefficientSheavesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an empty scheme together with a prime -/
abbrev JBAdicVanish : Type _ := Σ X : Scheme.{0}, PLift (IsEmpty X) × {p : ℕ // p.Prime}
noncomputable abbrev JBAdicVanishProperty (x : JBAdicVanish) : Prop := by
  rcases x with ⟨X,h,p,hp⟩
  exact letI := h.down; letI : Fact p.Prime := ⟨hp⟩; IsZero (X.ellAdicSheaf p)
/-- a topological target and a scheme -/
abbrev JBContinuousMapLift : Type _ := TopCat.{0} × Scheme.{0}
noncomputable abbrev JBContinuousMapLiftProperty (x : JBContinuousMapLift) : Prop := by
  rcases x with ⟨T,X⟩
  exact let e := (continuousMapPresheafIsoUlift T).app (Opposite.op X); e.hom ≫ e.inv = 𝟙 _
/-- a scheme with integer valued continuous sections -/
abbrev JBContinuousMapForget : Type _ := Scheme.{0}
noncomputable abbrev JBContinuousMapForgetProperty (x : JBContinuousMapForget) : Prop := by
  let X := x
  exact let e := (continuousMapPresheafAbForgetIso ℤ).app (Opposite.op X); e.inv ≫ e.hom = 𝟙 _
end JBEtaleCoefficientSheavesModels
section JBRelativeCoverSievesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open covering of a scheme over a base by schemes over the same base -/
abbrev JBRelativeSchemeSieve : Type _ := Σ S : Scheme.{0}, Σ X : Over S, Σ U : Scheme.OpenCover.{0} X.left, PLift (U.Over S)
noncomputable abbrev JBRelativeSchemeSieveProperty (x : JBRelativeSchemeSieve) : Prop := by
  rcases x with ⟨S,X,U,h⟩
  exact letI := h.down; Sieve.overEquiv X (Sieve.generate (Scheme.Cover.toPresieveOver (X := X) U)) = Sieve.ofArrows U.X U.f
/-- a sieve on an object of a site of open immersions -/
abbrev JBRelativeOpenSieve : Type _ := Σ S : Scheme.{0}, Σ X : MorphismProperty.Over (@IsOpenImmersion) ⊤ S, Sieve X
noncomputable abbrev JBRelativeOpenSieveProperty (x : JBRelativeOpenSieve) : Prop := by
  rcases x with ⟨S,X,R⟩
  exact R ∈ S.smallGrothendieckTopology (P := @IsOpenImmersion) X ↔ ∃ (U : Scheme.Cover.{0} (Scheme.precoverage (@IsOpenImmersion)) X.left) (v : U.Over S), letI := v; ∃ (h : ∀ j, IsOpenImmersion (U.X j ↘ S)), Scheme.Cover.toPresieveOverProp (X := X) U h ≤ R.arrows
end JBRelativeCoverSievesModels
section JBAffineCoveringFamiliesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open immersion of an affine scheme into a base scheme -/
abbrev JBAffineOverRecord : Type _ := Σ S : Scheme.{0}, Σ R : CommRingCat.{0}, { f : Spec R ⟶ S // IsOpenImmersion f }
noncomputable abbrev JBAffineOverRecordProperty (x : JBAffineOverRecord) : Prop := by
  rcases x with ⟨S,R,f,h⟩
  exact (Scheme.affineOverMk (P := @IsOpenImmersion) f h).hom = f
/-- a scheme equipped with its affine hypercover -/
abbrev JBAffineHypercover : Type _ := Scheme.{0}
noncomputable abbrev JBAffineHypercoverProperty (x : JBAffineHypercover) : Prop := by
  let X := x
  exact X.affineOneHypercover.toPreOneHypercover.sieve₀ ∈ Scheme.zariskiTopology X
/-- a family of morphisms with common target -/
abbrev JBQuasiCompactFamily : Type _ := Σ X : Scheme.{0}, PreZeroHypercover.{1} X
noncomputable abbrev JBQuasiCompactFamilyProperty (x : JBQuasiCompactFamily) : Prop := by
  rcases x with ⟨X,E⟩
  exact Scheme.qcCoverFamily E ↔ Scheme.qcCoverFamily E.shrink
end JBAffineCoveringFamiliesModels
section JBModulePresheafMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of sheaves of modules on a scheme -/
abbrev JBModuleUnderlyingArrow : Type _ := Σ X : Scheme.{0}, Σ M : X.Modules, Σ N : X.Modules, M ⟶ N
noncomputable abbrev JBModuleUnderlyingArrowProperty (x : JBModuleUnderlyingArrow) : Prop := by
  rcases x with ⟨X,M,N,f⟩
  exact Scheme.Modules.Hom.mapPresheaf f = (Scheme.Modules.toPresheaf X).map f
/-- a morphism between two sheaves of modules -/
abbrev JBModuleArrowRecovery : Type _ := Σ X : Scheme.{0}, Σ M : X.Modules, Σ N : X.Modules, M ⟶ N
noncomputable abbrev JBModuleArrowRecoveryProperty (x : JBModuleArrowRecovery) : Prop := by
  rcases x with ⟨X,M,N,f⟩
  exact (Scheme.Modules.fullyFaithfulToPresheafOfModules (X := X)).preimage ((Scheme.Modules.toPresheafOfModules X).map f) = f
/-- a sheaf of modules and an open subset of its base -/
abbrev JBModuleIdentityImage : Type _ := Σ X : Scheme.{0}, X.Modules × X.Opens
noncomputable abbrev JBModuleIdentityImageProperty (x : JBModuleIdentityImage) : Prop := by
  rcases x with ⟨X,M,U⟩
  exact ((Scheme.Modules.pushforwardId X).hom.app M).app U = 𝟙 _
end JBModulePresheafMapsModels
section JBModuleBaseChangeComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- equal scheme morphisms and a sheaf of modules on their source -/
abbrev JBModulePushCongr : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (f = g) × X.Modules
noncomputable abbrev JBModulePushCongrProperty (x : JBModulePushCongr) : Prop := by
  rcases x with ⟨X,Y,f,g,h,M⟩
  exact let e := (Scheme.Modules.pushforwardCongr h.down).app M; e.hom ≫ e.inv = 𝟙 _
/-- equal scheme morphisms and a sheaf of modules on their target -/
abbrev JBModulePullCongr : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (f = g) × Y.Modules
noncomputable abbrev JBModulePullCongrProperty (x : JBModulePullCongr) : Prop := by
  rcases x with ⟨X,Y,f,g,h,M⟩
  exact let e := (Scheme.Modules.pullbackCongr h.down).app M; e.hom ≫ e.inv = 𝟙 _
/-- equal open immersions and a sheaf of modules on the target -/
abbrev JBModuleRestrictCongr : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ g : X ⟶ Y, PLift (f = g) × PLift (IsOpenImmersion f) × Y.Modules
noncomputable abbrev JBModuleRestrictCongrProperty (x : JBModuleRestrictCongr) : Prop := by
  rcases x with ⟨X,Y,f,g,h,i,M⟩
  exact letI := i.down; letI : IsOpenImmersion g := h.down ▸ i.down; let e := (Scheme.Modules.restrictFunctorCongr h.down).app M; e.hom ≫ e.inv = 𝟙 _
end JBModuleBaseChangeComparisonsModels
section JBModuleRestrictionComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open immersion and a sheaf of modules on its source -/
abbrev JBRestrictPush : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × X.Modules
noncomputable abbrev JBRestrictPushProperty (x : JBRestrictPush) : Prop := by
  rcases x with ⟨X,Y,f,h,M⟩
  exact letI := h.down; let e := (Scheme.Modules.restrictFunctorAdjCounitIso f).app M; e.hom ≫ e.inv = 𝟙 _
/-- an open immersion and a sheaf of modules on its target -/
abbrev JBRestrictPull : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × Y.Modules
noncomputable abbrev JBRestrictPullProperty (x : JBRestrictPull) : Prop := by
  rcases x with ⟨X,Y,f,h,M⟩
  exact letI := h.down; let e := (Scheme.Modules.restrictFunctorIsoPullback f).app M; e.hom ≫ e.inv = 𝟙 _
/-- a point of an open subscheme and a sheaf of modules on the ambient scheme -/
abbrev JBRestrictStalk : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × X × Y.Modules
noncomputable abbrev JBRestrictStalkProperty (x : JBRestrictStalk) : Prop := by
  rcases x with ⟨X,Y,f,h,x,M⟩
  exact letI := h.down; let e := (Scheme.Modules.restrictStalkNatIso f x).app M; e.hom ≫ e.inv = 𝟙 _
end JBModuleRestrictionComparisonsModels
section JBModuleRestrictionLawsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open immersion equipped with the ambient structure sheaf -/
abbrev JBRestrictUnit : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f)
noncomputable abbrev JBRestrictUnitProperty (x : JBRestrictUnit) : Prop := by
  rcases x with ⟨X,Y,f,h⟩
  exact letI := h.down; let e := Scheme.Modules.restrictUnitIso f; e.hom ≫ e.inv = 𝟙 _
/-- a sheaf of modules on a scheme -/
abbrev JBRestrictId : Type _ := Σ X : Scheme.{0}, X.Modules
noncomputable abbrev JBRestrictIdProperty (x : JBRestrictId) : Prop := by
  rcases x with ⟨X,M⟩
  exact let e := (Scheme.Modules.restrictFunctorId (X := X)).app M; e.hom ≫ e.inv = 𝟙 _
/-- composable open immersions and a module on the ambient scheme -/
abbrev JBRestrictComp : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × Σ Z : Scheme.{0}, Σ g : Y ⟶ Z, PLift (IsOpenImmersion g) × Z.Modules
noncomputable abbrev JBRestrictCompProperty (x : JBRestrictComp) : Prop := by
  rcases x with ⟨X,Y,f,h,Z,g,k,M⟩
  exact letI := h.down; letI := k.down; let e := (Scheme.Modules.restrictFunctorComp f g).app M; e.hom ≫ e.inv = 𝟙 _
end JBModuleRestrictionLawsModels
section JBModuleSliceEquivalencesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a sheaf of modules on an open subscheme -/
abbrev JBModuleSliceCounit : Type _ := Σ X : Scheme.{0}, Σ U : X.Opens, U.toScheme.Modules
noncomputable abbrev JBModuleSliceCounitProperty (x : JBModuleSliceCounit) : Prop := by
  rcases x with ⟨X,U,M⟩
  exact let e := (Scheme.Modules.overEquiv U).counitIso.app M; e.hom ≫ e.inv = 𝟙 _
/-- an open subset and a module on the ambient scheme -/
abbrev JBModuleSliceRestrict : Type _ := Σ X : Scheme.{0}, X.Opens × X.Modules
noncomputable abbrev JBModuleSliceRestrictProperty (x : JBModuleSliceRestrict) : Prop := by
  rcases x with ⟨X,U,M⟩
  exact let e := (Scheme.Modules.overFunctorEquiv U).app M; e.hom ≫ e.inv = 𝟙 _
/-- nested open subsets and a module over the larger slice -/
abbrev JBModuleSliceCompare : Type _ := Σ X : Scheme.{0}, Σ U : X.Opens, Σ V : X.Opens, (V ⟶ U) × SheafOfModules.{0} (X.ringCatSheaf.over U)
noncomputable abbrev JBModuleSliceCompareProperty (x : JBModuleSliceCompare) : Prop := by
  rcases x with ⟨X,U,V,f,M⟩
  exact let e := (Scheme.Modules.overMapCompOverEquiv f).app M; e.hom ≫ e.inv = 𝟙 _
end JBModuleSliceEquivalencesModels
section JBModuleSectionActionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a local scalar and a module section over the same open set -/
abbrev JBModuleScalarApp : Type _ := Σ X : Scheme.{0}, Σ M : X.Modules, Σ U : X.Opens, Γ(X,U) × Γ(M,U)
noncomputable abbrev JBModuleScalarAppProperty (x : JBModuleScalarApp) : Prop := by
  rcases x with ⟨X,M,U,r,x⟩
  exact (M.smul r).hom x = r • x
/-- a morphism of schemes and an open subset of the target -/
abbrev JBModuleRingImage : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × Y.Opens
noncomputable abbrev JBModuleRingImageProperty (x : JBModuleRingImage) : Prop := by
  rcases x with ⟨X,Y,f,U⟩
  exact (f.toRingCatSheafHom.hom.app (Opposite.op U)).hom = (f.app U).hom
/-- an open immersion and a sheaf of modules on the open subscheme -/
abbrev JBModuleRestrictAdjunction : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × X.Modules
noncomputable abbrev JBModuleRestrictAdjunctionProperty (x : JBModuleRestrictAdjunction) : Prop := by
  rcases x with ⟨X,Y,f,h,M⟩
  exact letI := h.down; IsIso ((Scheme.Modules.restrictAdjunction f).counit.app M)
end JBModuleSectionActionsModels
section JBAffineModuleSheavesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a commutative ring and its associated structure sheaf -/
abbrev JBTildeSelfComparison : Type _ := CommRingCat.{0}
noncomputable abbrev JBTildeSelfComparisonProperty (x : JBTildeSelfComparison) : Prop := by
  let R := x
  exact let e := tildeSelf (R := R); e.hom ≫ e.inv = 𝟙 _
/-- a commutative ring and a basis indexing set -/
abbrev JBTildeFreeComparison : Type _ := CommRingCat.{0} × Type
noncomputable abbrev JBTildeFreeComparisonProperty (x : JBTildeFreeComparison) : Prop := by
  rcases x with ⟨R,I⟩
  exact let e := tildeFinsupp (R := R) I; e.hom ≫ e.inv = 𝟙 _
/-- a module over a commutative ring -/
abbrev JBTildeEquivalenceUnit : Type _ := Σ R : CommRingCat.{0}, ModuleCat.{0} R
noncomputable abbrev JBTildeEquivalenceUnitProperty (x : JBTildeEquivalenceUnit) : Prop := by
  rcases x with ⟨R,M⟩
  exact let e := (tildeEquiv (R := R)).unitIso.app M; e.hom ≫ e.inv = 𝟙 _
end JBAffineModuleSheavesModels
section JBAffineSheafComparisonMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of sheaves of modules on an affine scheme -/
abbrev JBAffineSheafFull : Type _ := Σ R : CommRingCat.{0}, Σ M : (Spec R).Modules, Σ N : (Spec R).Modules, M ⟶ N
noncomputable abbrev JBAffineSheafFullProperty (x : JBAffineSheafFull) : Prop := by
  rcases x with ⟨R,M,N,f⟩
  exact (SpecModulesToSheafFullyFaithful (R := R)).preimage (modulesSpecToSheaf.map f) = f
/-- a sheaf of modules on an affine scheme -/
abbrev JBAffineSheafCounit : Type _ := Σ R : CommRingCat.{0}, (Spec R).Modules
noncomputable abbrev JBAffineSheafCounitProperty (x : JBAffineSheafCounit) : Prop := by
  rcases x with ⟨R,M⟩
  exact (Scheme.Modules.fromTildeΓNatTrans (R := R)).app M = M.fromTildeΓ
/-- a ring map and a sheaf of modules on the spectrum of the codomain -/
abbrev JBAffinePushSheaf : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, (R ⟶ S) × (Spec S).Modules
noncomputable abbrev JBAffinePushSheafProperty (x : JBAffinePushSheaf) : Prop := by
  rcases x with ⟨R,S,f,M⟩
  exact let e := (pushforwardCompModulesSpecToSheafIso f).app M; e.hom ≫ e.inv = 𝟙 _
end JBAffineSheafComparisonMapsModels
section JBAffineSheafPresentationsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a module presentation by generators and relations over a commutative ring -/
abbrev JBSheafPresentationLift : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ s : Set M, Σ t : Set (s →₀ R), PLift (Submodule.span R s = ⊤) × PLift (Submodule.span R t = LinearMap.ker (Finsupp.linearCombination R ((↑) : s → M)))
noncomputable abbrev JBSheafPresentationLiftProperty (x : JBSheafPresentationLift) : Prop := by
  rcases x with ⟨R,M,s,t,h,k⟩
  exact Epi (presentationTilde M s h.down t k.down).generators.π
/-- an open immersion and a presentation of a sheaf of modules on the target -/
abbrev JBSheafRestrictionPres : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × Σ M : Y.Modules, SheafOfModules.Presentation M
noncomputable abbrev JBSheafRestrictionPresProperty (x : JBSheafRestrictionPres) : Prop := by
  rcases x with ⟨X,Y,f,h,M,p⟩
  exact letI := h.down; Epi (Scheme.Modules.presentationRestrict f p).generators.π
end JBAffineSheafPresentationsModels
section JBSheafFunctorComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme and its category of module sheaves -/
abbrev JBSchemeModuleObject : Type _ := Scheme.{0}
noncomputable abbrev JBSchemeModuleObjectProperty (x : JBSchemeModuleObject) : Prop := by
  let X := x
  exact (Scheme.Modules.pseudofunctor.obj ⟨Opposite.op X⟩).obj = Cat.of X.Modules
/-- a map of commutative rings and the associated morphism of spectra -/
abbrev JBSheafScalarPush : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, R ⟶ S
noncomputable abbrev JBSheafScalarPushProperty (x : JBSheafScalarPush) : Prop := by
  rcases x with ⟨R,S,f⟩
  exact let e := Scheme.Modules.sheafComposePushforwardComp.{0,0} f; e.hom ≫ e.inv = 𝟙 _
end JBSheafFunctorComparisonsModels
section JBRelativeAffineDiagramsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme equipped with its directed affine diagram -/
abbrev JBDirectedChartColimit : Type _ := Scheme.{0}
noncomputable abbrev JBDirectedChartColimitProperty (x : JBDirectedChartColimit) : Prop := by
  let X := x
  exact let U := X.directedAffineCover; U.isColimitCoconeOfLocallyDirected.desc U.coconeOfLocallyDirected = 𝟙 X
/-- a morphism between open subschemes over a base -/
abbrev JBOpenOverArrow : Type _ := Σ S : Scheme.{0}, Σ X : Over S, Σ Y : Over S, (X ⟶ Y) × PLift (IsOpenImmersion X.hom) × PLift (IsOpenImmersion Y.hom)
noncomputable abbrev JBOpenOverArrowProperty (x : JBOpenOverArrow) : Prop := by
  rcases x with ⟨S,X,Y,f,h,k⟩
  exact let a : X.left.asOverProp S (P := @IsOpenImmersion) h.down ⟶ Y.left.asOverProp S (P := @IsOpenImmersion) k.down := f.left.asOverProp S; a.left = f.left
end JBRelativeAffineDiagramsModels
section JBLocalHomogeneousFractionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a section of the underlying sheaf on a projective open subset -/
abbrev JBProjSheafFractions : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ U : TopologicalSpace.Opens (ProjectiveSpectrum.top A), (ProjectiveSpectrum.StructureSheaf.structureSheafInType A).1.obj (Opposite.op U)
noncomputable abbrev JBProjSheafFractionsProperty (x : JBProjSheafFractions) : Prop := by
  rcases x with ⟨R,A,g,U,s⟩
  exact letI := g; (ProjectiveSpectrum.StructureSheaf.isFractionPrelocal A).sheafify.pred (U := U) s.val
/-- a homogeneous fraction at a point of the projective spectrum -/
abbrev JBProjFractionGerm : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ x : ProjectiveSpectrum.top A, letI := x.isPrime; HomogeneousLocalization.NumDenSameDeg A x.asHomogeneousIdeal.toIdeal.primeCompl
noncomputable abbrev JBProjFractionGermProperty (x : JBProjFractionGerm) : Prop := by
  rcases x with ⟨R,A,g,x,f⟩
  exact letI := g; letI := x.isPrime; (Proj.stalkIso' A x).symm (.mk f) = (ProjectiveSpectrum.Proj.structureSheaf A).presheaf.germ _ x (mem_basicOpen_den A x f) (sectionInBasicOpen A x f)
end JBLocalHomogeneousFractionsModels
section JBHomogeneousChartCorrespondenceModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a prime ideal of the degree zero localization at a positive degree homogeneous element -/
abbrev JBProjRecoverPrime : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ n : ℕ, Σ f : R, PLift (f ∈ A (n+1)) × PrimeSpectrum (HomogeneousLocalization.Away A f)
noncomputable abbrev JBProjRecoverPrimeProperty (x : JBProjRecoverPrime) : Prop := by
  rcases x with ⟨R,A,g,n,f,h,q⟩
  exact letI := g; ProjIsoSpecTopComponent.ToSpec.toFun f (ProjIsoSpecTopComponent.FromSpec.toFun h.down (Nat.succ_pos n) q) = q
/-- a point of a basic projective chart defined by an element of positive degree -/
abbrev JBProjRecoverPoint : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ n : ℕ, Σ f : R, PLift (f ∈ A (n+1)) × ↥(ProjectiveSpectrum.basicOpen A f)
noncomputable abbrev JBProjRecoverPointProperty (x : JBProjRecoverPoint) : Prop := by
  rcases x with ⟨R,A,g,n,f,h,q⟩
  exact letI := g; ProjIsoSpecTopComponent.fromSpec h.down (Nat.succ_pos n) (ProjIsoSpecTopComponent.toSpec A f q) = q
end JBHomogeneousChartCorrespondenceModels
section JBMapsFromGlobalSectionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a graded coordinate system whose irrelevant ideal generates the unit ideal on a pointed scheme -/
abbrev JBProjGlobalCover : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ X : Scheme.{0}, Σ f : R →+* Γ(X,⊤), PLift ((HomogeneousIdeal.irrelevant A).toIdeal.map f = ⊤) × X
noncomputable abbrev JBProjGlobalCoverProperty (x : JBProjGlobalCover) : Prop := by
  rcases x with ⟨R,A,g,X,f,h,x⟩
  exact letI := g; let U := Proj.openCoverOfMapIrrelevantEqTop A f h.down; x ∈ Set.range (U.f (U.idx x))
/-- a base point free graded coordinate system with a marked element of positive degree -/
abbrev JBProjGlobalChart : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ X : Scheme.{0}, Σ f : R →+* Γ(X,⊤), PLift ((HomogeneousIdeal.irrelevant A).toIdeal.map f = ⊤) × Σ n : ℕ, {r : R // r ∈ A (n+1)}
noncomputable abbrev JBProjGlobalChartProperty (x : JBProjGlobalChart) : Prop := by
  rcases x with ⟨R,A,g,X,f,h,n,r,k⟩
  exact letI := g; (Proj.fromOfGlobalSections A f h.down).resLE _ _ (Proj.fromOfGlobalSections_preimage_basicOpen A f h.down (Nat.succ_pos n) k).ge = Proj.toBasicOpenOfGlobalSections A f rfl (Nat.succ_pos n) k
end JBMapsFromGlobalSectionsModels
section JBHomogeneousSectionMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two elements of a homogeneous localization at a single element -/
abbrev JBProjAwayAdd : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ f : R, HomogeneousLocalization.Away A f × HomogeneousLocalization.Away A f
noncomputable abbrev JBProjAwayAddProperty (x : JBProjAwayAdd) : Prop := by
  rcases x with ⟨R,A,g,f,x,y⟩
  exact letI := g; let e := (ProjectiveSpectrum.Proj.awayToSection A f).hom; e (x + y) = e x + e y
/-- two fractions in a homogeneous localization -/
abbrev JBProjAwayMul : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ f : R, HomogeneousLocalization.Away A f × HomogeneousLocalization.Away A f
noncomputable abbrev JBProjAwayMulProperty (x : JBProjAwayMul) : Prop := by
  rcases x with ⟨R,A,g,f,x,y⟩
  exact letI := g; let e := (ProjectiveSpectrum.Proj.awayToΓ A f).hom; e (x * y) = e x * e y
end JBHomogeneousSectionMapsModels
section JBGradedSchemeMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a graded map satisfying the irrelevant ideal condition and a point of the target ring spectrum -/
abbrev JBProjBaseComparison : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ S : CommRingCat.{0}, Σ B : ℕ → AddSubgroup S, Σ k : GradedRing B, letI := k; Σ f : GradedRingHom A B, PLift (HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map f) × ProjectiveSpectrum B
noncomputable abbrev JBProjBaseComparisonProperty (x : JBProjBaseComparison) : Prop := by
  rcases x with ⟨R,A,g,S,B,k,f,h,x⟩
  exact letI := g; letI := k; let m : Proj.toSheafedSpace B ⟶ Proj.toSheafedSpace A := Proj.sheafedSpaceMap f h.down; m.hom.base x = ProjectiveSpectrum.comap f h.down x
/-- a graded map inducing a projective morphism and a point of the source scheme -/
abbrev JBProjInducedCover : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ S : CommRingCat.{0}, Σ B : ℕ → AddSubgroup S, Σ k : GradedRing B, letI := k; Σ f : GradedRingHom A B, PLift (HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map f) × ↥(Proj B)
noncomputable abbrev JBProjInducedCoverProperty (x : JBProjInducedCover) : Prop := by
  rcases x with ⟨R,A,g,S,B,k,f,h,x⟩
  exact letI := g; letI := k; let U := Proj.mapAffineOpenCover f h.down; x ∈ Set.range (U.f (U.idx x))
end JBGradedSchemeMapsModels
section
open CategoryTheory
/-- A module sheaf over a site with sheafification on slices. -/
structure SliceSheafData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : ∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
  [b : ∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
/-- A module sheaf with specified local finite presentations. -/
structure FiniteLocalPresentationData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : ∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
  [b : ∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  q : SheafOfModules.QuasicoherentData.{0} M
  [h : SheafOfModules.QuasicoherentData.IsFinitePresentation q]
/-- System of finite local presentations. -/
noncomputable abbrev FiniteLocalPresentation (X : Type) [SmallCategory X] : Type 1 :=
  FiniteLocalPresentationData X
/-- Module sheaf on a site admitting slice sheafification. -/
noncomputable abbrev SliceSheafModule (X : Type) [SmallCategory X] : Type 1 :=
  SliceSheafData X
noncomputable abbrev FiniteLocalUnderlying {X : Type} [SmallCategory X] (x : FiniteLocalPresentation X) : SliceSheafModule X := letI := x.a; letI := x.b; ⟨x.J,x.R,x.M⟩
noncomputable abbrev SliceModuleQuasicoherent {X : Type} [SmallCategory X]  (x : SliceSheafModule X) : Prop := letI := x.a; letI := x.b; SheafOfModules.isQuasicoherent x.R x.M
noncomputable abbrev SliceModuleFinitelyPresented {X : Type} [SmallCategory X]  (x : SliceSheafModule X) : Prop := letI := x.a; letI := x.b; SheafOfModules.isFinitePresentation x.R x.M
end
/-- Element of the inverse limit of finite galois groups. -/
noncomputable abbrev GaloisLimitPoint (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  ↥(ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor F E))
noncomputable abbrev GaloisLimitForward {E F : Type} [Field F] [Field E] [Algebra F E] (x : ChosenAlgebraAuto F E) : GaloisLimitPoint F E := InfiniteGalois.algEquivToLimit F E x
noncomputable abbrev GaloisLimitInverse {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : GaloisLimitPoint F E) : ChosenAlgebraAuto F E := InfiniteGalois.limitToAlgEquiv x
noncomputable abbrev GaloisLimitContinuous {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : ChosenAlgebraAuto F E) : GaloisLimitPoint F E := InfiniteGalois.continuousMulEquivToLimit F E x
noncomputable abbrev GaloisLimitAlgebraic {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : ChosenAlgebraAuto F E) : GaloisLimitPoint F E := InfiniteGalois.mulEquivToLimit F E x
/-- Marked finite stage of the galois limit. -/
noncomputable abbrev GaloisMarkedProjection (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  FiniteGaloisIntermediateField F E × ↥(ProfiniteGrp.limit (InfiniteGalois.asProfiniteGaloisGroupFunctor F E))
/-- Automorphism at a finite galois stage. -/
noncomputable abbrev GaloisProjectionResult (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ L : FiniteGaloisIntermediateField F E, ↥(FiniteGaloisIntermediateField.finGaloisGroup L)
noncomputable abbrev GaloisProjectionDirect {E F : Type} [Field F] [Field E] [Algebra F E] (x : GaloisMarkedProjection F E) : GaloisProjectionResult F E := ⟨x.1,InfiniteGalois.proj x.1 x.2⟩
noncomputable abbrev GaloisProjectionComponent {E F : Type} [Field F] [Field E] [Algebra F E] (x : GaloisMarkedProjection F E) : GaloisProjectionResult F E := ⟨x.1,(show ↥((finGaloisGroupFunctor F E).obj (Opposite.op x.1)) from x.2.val (Opposite.op x.1))⟩
/-- A position in the well ordered basis filtration of an infinite algebraic extension. -/
structure AlgebraicFiltrationDatum (F E : Type) [Field F] [Field E] [Algebra F E] where
  [inf : Fact (Cardinal.aleph0 ≤ Module.rank F E)]
  [alg : Algebra.IsAlgebraic F E]
  i : (Module.rank F E).ord.ToType
/-- Basis filtration stage. -/
noncomputable abbrev AlgebraicFiltrationStage (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  AlgebraicFiltrationDatum F E
noncomputable abbrev AlgebraicFiltrationBefore {E F : Type} [Field F] [Field E] [Algebra F E] (x : AlgebraicFiltrationStage F E) : ChoiceOfIntermediateField F E := letI := x.inf; letI := x.alg; Field.Emb.Cardinal.filtration (F := F) (E := E) (x.i : WithTop (Module.rank F E).ord.ToType)
noncomputable abbrev AlgebraicFiltrationInitial {E F : Type} [Field F] [Field E] [Algebra F E] (x : AlgebraicFiltrationStage F E) : ChoiceOfIntermediateField F E := letI := x.inf; letI := x.alg; IntermediateField.adjoin F ((Field.Emb.Cardinal.wellOrderedBasis F E) '' Set.Iio (Field.Emb.Cardinal.leastExt F E x.i))
noncomputable abbrev AlgebraicFiltrationGenerator {E F : Type} [Field F] [Field E] [Algebra F E] (x : AlgebraicFiltrationStage F E) : E := letI := x.inf; letI := x.alg; Field.Emb.Cardinal.wellOrderedBasis F E (Field.Emb.Cardinal.leastExt F E x.i)
noncomputable abbrev AlgebraicFiltrationSuccessor {E F : Type} [Field F] [Field E] [Algebra F E] (x : AlgebraicFiltrationStage F E) : ChoiceOfIntermediateField F E := letI := x.inf; letI := x.alg; Field.Emb.Cardinal.filtration (F := F) (E := E) (↑(Order.succ x.i) : WithTop (Module.rank F E).ord.ToType)
noncomputable abbrev AlgebraicFiltrationAdjoined {E F : Type} [Field F] [Field E] [Algebra F E] (x : AlgebraicFiltrationStage F E) : ChoiceOfIntermediateField F E := (IntermediateField.adjoin (AlgebraicFiltrationBefore x) ({AlgebraicFiltrationGenerator x} : Set E)).restrictScalars F
/-- A chain of three ordered stages and an embedding at the last stage. -/
structure FiltrationEmbeddingContext (F E : Type) [Field F] [Field E] [Algebra F E] where
  [inf : Fact (Cardinal.aleph0 ≤ Module.rank F E)]
  [alg : Algebra.IsAlgebraic F E]
  i : WithTop (Module.rank F E).ord.ToType
  j : WithTop (Module.rank F E).ord.ToType
  k : WithTop (Module.rank F E).ord.ToType
  h : i ≤ j
  l : j ≤ k
  f : ↥(Field.Emb.Cardinal.filtration (F := F) (E := E) k) →ₐ[F] AlgebraicClosure E
/-- Marked chain of basis filtration stages. -/
noncomputable abbrev FiltrationEmbeddingChain (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  FiltrationEmbeddingContext F E
/-- Embedding at the first filtration stage. -/
noncomputable abbrev FiltrationEmbeddingTarget (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  Σ x : FiltrationEmbeddingContext F E, letI := x.inf; letI := x.alg; ↥(Field.Emb.Cardinal.filtration (F := F) (E := E) x.i) →ₐ[F] AlgebraicClosure E
noncomputable abbrev FiltrationEmbeddingDirect {E F : Type} [Field F] [Field E] [Algebra F E] (x : FiltrationEmbeddingChain F E) : FiltrationEmbeddingTarget F E := letI := x.inf; letI := x.alg; ⟨x,Field.Emb.Cardinal.embFunctor F E (x.h.trans x.l) x.f⟩
noncomputable abbrev FiltrationEmbeddingTwoSteps {E F : Type} [Field F] [Field E] [Algebra F E] (x : FiltrationEmbeddingChain F E) : FiltrationEmbeddingTarget F E := letI := x.inf; letI := x.alg; ⟨x,Field.Emb.Cardinal.embFunctor F E x.h (Field.Emb.Cardinal.embFunctor F E x.l x.f)⟩
/-- A root and an ambient automorphism for a polynomial split by the extension. -/
structure GaloisRootMark (F E : Type) [Field F] [Field E] [Algebra F E] where
  p : Polynomial F
  [split : Fact ((p.map (algebraMap F E)).Splits)]
  root : p.rootSet E
  aut : E ≃ₐ[F] E
/-- Marked root and automorphism. -/
noncomputable abbrev MarkedGaloisRoot (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  GaloisRootMark F E
noncomputable abbrev GaloisRootRestricted {E F : Type} [Field F] [Field E] [Algebra F E] (x : MarkedGaloisRoot F E) : E := letI := x.split; (Polynomial.Gal.galActionHom x.p E (Polynomial.Gal.restrict x.p E x.aut) x.root).val
noncomputable abbrev GaloisRootAmbient {E F : Type} [Field F] [Field E] [Algebra F E] (x : MarkedGaloisRoot F E) : E := x.aut x.root.val
noncomputable abbrev GaloisRootTransport {E F : Type} [Field F] [Field E] [Algebra F E] (x : MarkedGaloisRoot F E) : E := letI := x.split; let e := Polynomial.Gal.rootsEquivRootsAux x.p E; (Polynomial.Gal.mapRoots x.p E (Polynomial.Gal.restrict x.p E x.aut • e.symm x.root)).val
section
open Polynomial
/-- Galois automorphism of a nonzero polynomial product. -/
noncomputable abbrev PolynomialProductAction (X : Type) [Field X] : Type :=
  Σ d : {t : Polynomial X × Polynomial X // t.1 * t.2 ≠ 0}, (d.val.1 * d.val.2).Gal
/-- Pair of polynomial galois automorphisms. -/
noncomputable abbrev PolynomialFactorActions (X : Type) [Field X] : Type :=
  Σ t : Polynomial X × Polynomial X, t.1.Gal × t.2.Gal
noncomputable abbrev GaloisProductRestriction {X : Type} [Field X] (x : PolynomialProductAction X) : PolynomialFactorActions X := ⟨x.1.val, Polynomial.Gal.restrictProd _ _ x.2⟩
noncomputable abbrev GaloisSeparateRestrictions {X : Type} [Field X] (x : PolynomialProductAction X) : PolynomialFactorActions X := ⟨x.1.val, Polynomial.Gal.restrictDvd (dvd_mul_right _ _) x.2, Polynomial.Gal.restrictDvd (dvd_mul_left _ _) x.2⟩
end
section
open Polynomial AlgebraicClosure
/-- Splitting relation index. -/
noncomputable abbrev SplittingCoefficientIndex (X : Type) [Field X] : Type :=
  Monics X × ℕ
/-- Polynomial in formal roots. -/
noncomputable abbrev FormalRootPolynomial (X : Type) [Field X] : Type :=
  MvPolynomial (Vars X) X
noncomputable abbrev SplittingRelationCoefficient {X : Type} [Field X] (x : SplittingCoefficientIndex X) : FormalRootPolynomial X := (AlgebraicClosure.subProdXSubC x.1).coeff x.2
noncomputable abbrev SplittingInSpan {X : Type} [Field X]  (x : FormalRootPolynomial X) : Prop := x ∈ AlgebraicClosure.spanCoeffs X
noncomputable abbrev SplittingInMax {X : Type} [Field X]  (x : FormalRootPolynomial X) : Prop := x ∈ AlgebraicClosure.maxIdeal X
end
/-- Algebraic element. -/
noncomputable abbrev SimpleAlgebraicElement (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  {x : E // IsIntegral F x}
noncomputable abbrev SimpleElementValue {E F : Type} [Field F] [Field E] [Algebra F E] (x : SimpleAlgebraicElement F E) : E := x.val
noncomputable abbrev SimpleElementFieldPower {E F : Type} [Field F] [Field E] [Algebra F E] (x : SimpleAlgebraicElement F E) : E := (IntermediateField.adjoin.powerBasis x.property).gen.val
noncomputable abbrev SimpleElementAlgebraPower {E F : Type} [Field F] [Field E] [Algebra F E] (x : SimpleAlgebraicElement F E) : E := (Algebra.adjoin.powerBasis' x.property).gen.val
noncomputable abbrev SimpleElementFieldRoot {E F : Type} [Field F] [Field E] [Algebra F E] (x : SimpleAlgebraicElement F E) : E := (IntermediateField.adjoinRootEquivAdjoin F x.property (AdjoinRoot.root (minpoly F x.val))).val
noncomputable abbrev SimpleElementAlgebraRoot {E F : Type} [Field F] [Field E] [Algebra F E] (x : SimpleAlgebraicElement F E) : E := (minpoly.equivAdjoin x.property (AdjoinRoot.root (minpoly F x.val))).val
section JBAffineDirectedGluingModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism restricted to all affine opens of its source -/
abbrev JBAffineDirectedGlue : Type _ := Σ X Y : Scheme.{0}, X ⟶ Y
noncomputable abbrev JBAffineDirectedGlueProperty (x : JBAffineDirectedGlue) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact let U := X.directedAffineCover; U.glueMorphismsOfLocallyDirected (fun i => U.f i ≫ f) (by intros; rw [← Category.assoc,U.trans_map]) = f
/-- a morphism of schemes over a base and the directed affine cover of its source -/
abbrev JBAffineDirectedRelative : Type _ := Σ S : Scheme.{0}, Σ X Y : Over S, X ⟶ Y
noncomputable abbrev JBAffineDirectedRelativeProperty (x : JBAffineDirectedRelative) : Prop := by
  rcases x with ⟨S,X,Y,f⟩
  exact let U := X.left.directedAffineCover; Scheme.OpenCover.glueMorphismsOverOfLocallyDirected (X := X) (Y := Y) U (fun i => U.f i ≫ f.left) (by intros; rw [← Category.assoc,U.trans_map]) (by intro i; rw [Category.assoc,Over.w]) = f
end JBAffineDirectedGluingModels
section JBSchemeCoverReindexingModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open cover of a scheme and a point of the scheme -/
abbrev JBCoverLift : Type _ := Σ X : Scheme.{0}, Scheme.OpenCover.{0} X × X
noncomputable abbrev JBCoverLiftProperty (x : JBCoverLift) : Prop := by
  rcases x with ⟨X,U,x⟩
  exact x ∈ Set.range (U.ulift.f x)
/-- a cover by open subschemes, a permutation of the indices and a point -/
abbrev JBCoverPermute : Type _ := Σ X : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Equiv.Perm U.I₀ × X
noncomputable abbrev JBCoverPermuteProperty (x : JBCoverPermute) : Prop := by
  rcases x with ⟨X,U,e,x⟩
  exact let V := U.copy U.I₀ (fun i => U.X (e i)) (fun i => U.f (e i)) e (fun _ => Iso.refl _) (by simp); ∃ i, x ∈ Set.range (V.f i)
end JBSchemeCoverReindexingModels
section JBAffineCoverRefinementsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a member of the affine refinement of an open cover -/
abbrev JBAffineChartRefinement : Type _ := Σ X : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, U.affineRefinement.I₀
noncomputable abbrev JBAffineChartRefinementProperty (x : JBAffineChartRefinement) : Prop := by
  rcases x with ⟨X,U,i⟩
  exact U.fromAffineRefinement.h₀ i ≫ U.f (U.fromAffineRefinement.s₀ i) = U.affineRefinement.f i
/-- a morphism into a covered scheme and a member of its affine refinement -/
abbrev JBAffineChartPullback : Type _ := Σ X Y : Scheme.{0}, Σ U : Scheme.OpenCover.{0} Y, (X ⟶ Y) × U.affineRefinement.I₀
noncomputable abbrev JBAffineChartPullbackProperty (x : JBAffineChartPullback) : Prop := by
  rcases x with ⟨X,Y,U,f,i⟩
  exact let e := U.pullbackCoverAffineRefinementObjIso f i; e.inv ≫ (U.affineRefinement.openCover.pullback₁ f).f i = ((U.X i.1).affineCover.pullback₁ (U.pullbackHom f i.1)).f i.2 ≫ (U.pullback₁ f).f i.1
end JBAffineCoverRefinementsModels
section JBSchemeCoproductCoversModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a cover for a multiplicative property local at the source, with one of its indices -/
abbrev JBCoproductCoverMap : Type _ := Σ S : Scheme.{0}, Σ P : MorphismProperty Scheme.{0}, Σ h : PLift (IsZariskiLocalAtSource P), Σ k : PLift P.IsMultiplicative, have := h.down; have := k.down; Σ U : Scheme.Cover.{0} (Scheme.precoverage P) S, U.I₀
noncomputable abbrev JBCoproductCoverMapProperty (x : JBCoproductCoverMap) : Prop := by
  rcases x with ⟨S,P,h,k,U,i⟩
  exact have := h.down; have := k.down; U.toSigma.h₀ i ≫ U.sigma.f (U.toSigma.s₀ i) = U.f i
/-- composable refinements for a multiplicative property local at the source -/
abbrev JBCoproductCoverComposition : Type _ := Σ S : Scheme.{0}, Σ P : MorphismProperty Scheme.{0}, Σ h : PLift (IsZariskiLocalAtSource P), Σ k : PLift P.IsMultiplicative, have := h.down; have := k.down; Σ U V W : Scheme.Cover.{0} (Scheme.precoverage P) S, (U ⟶ V) × (V ⟶ W)
noncomputable abbrev JBCoproductCoverCompositionProperty (x : JBCoproductCoverComposition) : Prop := by
  rcases x with ⟨S,P,h,k,U,V,W,f,g⟩
  exact have := h.down; have := k.down; (Scheme.Cover.sigmaFunctor (S := S) (P := P)).map (f ≫ g) = Scheme.Cover.Hom.sigma f ≫ Scheme.Cover.Hom.sigma g
end JBSchemeCoproductCoversModels
section JBQuasiCompactRefinementsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a quasi-compact cover of a scheme -/
abbrev JBQCRefinement : Type _ := Σ S : Scheme.{0}, {U : PreZeroHypercover.{0} S // QuasiCompactCover U}
noncomputable abbrev JBQCRefinementProperty (x : JBQCRefinement) : Prop := by
  rcases x with ⟨S,U,h⟩
  exact have := h; S.quasiCompactCover (QuasiCompactCover.ulift U)
/-- a member of the canonical refinement of a quasi-compact cover -/
abbrev JBQCChart : Type _ := Σ S : Scheme.{0}, Σ U : PreZeroHypercover.{0} S, Σ h : PLift (QuasiCompactCover U), have := h.down; (QuasiCompactCover.ulift U).I₀
noncomputable abbrev JBQCChartProperty (x : JBQCChart) : Prop := by
  rcases x with ⟨S,U,h,i⟩
  exact have := h.down; let e := QuasiCompactCover.uliftHom U; e.h₀ i ≫ U.f (e.s₀ i) = (QuasiCompactCover.ulift U).f i
end JBQuasiCompactRefinementsModels
section JBSchemeCoverPropertiesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open cover and a selected point in the base scheme -/
abbrev JBCoverByCharts : Type _ := Σ X : Scheme.{0}, Scheme.OpenCover.{0} X × X
noncomputable abbrev JBCoverByChartsProperty (x : JBCoverByCharts) : Prop := by
  rcases x with ⟨X,U,x⟩
  exact let V := Scheme.Cover.mkOfCovers (P := @IsOpenImmersion) U.I₀ U.X U.f U.exists_eq U.map_prop; x ∈ Set.range (V.f (V.idx x))
/-- an open cover whose charts satisfy a given property and a point of the scheme -/
abbrev JBCoverChangeProperty : Type _ := Σ X : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Σ Q : MorphismProperty Scheme.{0}, PLift (∀ i, Q (U.f i)) × X
noncomputable abbrev JBCoverChangePropertyProperty (x : JBCoverChangeProperty) : Prop := by
  rcases x with ⟨X,U,Q,h,x⟩
  exact let V := U.changeProp h.down; ∃ i, x ∈ Set.range (V.f i)
/-- a morphism into a covered scheme and a chart of the target -/
abbrev JBCoverPullbackHom : Type _ := Σ X Y : Scheme.{0}, Σ U : Scheme.OpenCover.{0} Y, (X ⟶ Y) × U.I₀
noncomputable abbrev JBCoverPullbackHomProperty (x : JBCoverPullbackHom) : Prop := by
  rcases x with ⟨X,Y,U,f,i⟩
  exact U.pullbackHom f i ≫ U.f i = (U.pullback₁ f).f i ≫ f
end JBSchemeCoverPropertiesModels
section JBSchemeRelativePullbacksModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a relative open cover, a morphism over the base and a point in the new base scheme -/
abbrev JBRelativeCoverFirst : Type _ := Σ S X W : Scheme.{0}, Σ a : X.Over S, Σ b : W.Over S, letI := a; letI := b; Σ U : Scheme.OpenCover.{0} X, Σ f : W ⟶ X, U.Over S × PLift (f.IsOver S) × W
noncomputable abbrev JBRelativeCoverFirstProperty (x : JBRelativeCoverFirst) : Prop := by
  rcases x with ⟨S,X,W,a,b,U,f,c,h,x⟩
  exact letI := a; letI := b; letI := c; have := h.down; let V := U.pullbackCoverOver S f; ∃ i, x ∈ Set.range (V.f i)
/-- a relative open cover, a morphism over the base and a point in the new base scheme -/
abbrev JBRelativeCoverSecond : Type _ := Σ S X W : Scheme.{0}, Σ a : X.Over S, Σ b : W.Over S, letI := a; letI := b; Σ U : Scheme.OpenCover.{0} X, Σ f : W ⟶ X, U.Over S × PLift (f.IsOver S) × W
noncomputable abbrev JBRelativeCoverSecondProperty (x : JBRelativeCoverSecond) : Prop := by
  rcases x with ⟨S,X,W,a,b,U,f,c,h,x⟩
  exact letI := a; letI := b; letI := c; have := h.down; let V := U.pullbackCoverOver' S f; ∃ i, x ∈ Set.range (V.f i)
end JBSchemeRelativePullbacksModels
section JBSchemeRelativePullbacksPropModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a relative open cover, a morphism over the base and a point in the new base scheme -/
abbrev JBRelativeCoverPropFirst : Type _ := Σ S X W : Scheme.{0}, Σ a : X.Over S, Σ b : W.Over S, letI := a; letI := b; Σ U : Scheme.OpenCover.{0} X, Σ f : W ⟶ X, U.Over S × PLift (f.IsOver S) × W
noncomputable abbrev JBRelativeCoverPropFirstProperty (x : JBRelativeCoverPropFirst) : Prop := by
  rcases x with ⟨S,X,W,a,b,U,f,c,h,x⟩
  exact letI := a; letI := b; letI := c; have := h.down; let V := U.pullbackCoverOverProp S f (Q := ⊤) (by trivial) (by trivial) (fun _ => by trivial); ∃ i, x ∈ Set.range (V.f i)
/-- a relative open cover, a morphism over the base and a point in the new base scheme -/
abbrev JBRelativeCoverPropSecond : Type _ := Σ S X W : Scheme.{0}, Σ a : X.Over S, Σ b : W.Over S, letI := a; letI := b; Σ U : Scheme.OpenCover.{0} X, Σ f : W ⟶ X, U.Over S × PLift (f.IsOver S) × W
noncomputable abbrev JBRelativeCoverPropSecondProperty (x : JBRelativeCoverPropSecond) : Prop := by
  rcases x with ⟨S,X,W,a,b,U,f,c,h,x⟩
  exact letI := a; letI := b; letI := c; have := h.down; let V := U.pullbackCoverOverProp' S f (Q := ⊤) (by trivial) (by trivial) (fun _ => by trivial); ∃ i, x ∈ Set.range (V.f i)
end JBSchemeRelativePullbacksPropModels
section JBAffineSitePresievesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a section of the structure sheaf on an affine open -/
abbrev JBAffineBasicOpen : Type _ := Σ X : Scheme.{0}, Σ U : X.AffineZariskiSite, Γ(X, U.toOpens)
noncomputable abbrev JBAffineBasicOpenProperty (x : JBAffineBasicOpen) : Prop := by
  rcases x with ⟨X,U,f⟩
  exact U.basicOpen f ≤ U
/-- a presieve on an object of the affine Zariski site -/
abbrev JBAffinePresieve : Type _ := Σ X : Scheme.{0}, Σ U : X.AffineZariskiSite, Presieve U
noncomputable abbrev JBAffinePresieveProperty (x : JBAffinePresieve) : Prop := by
  rcases x with ⟨X,U,P⟩
  exact Scheme.AffineZariskiSite.presieveOfSections U (Scheme.AffineZariskiSite.sectionsOfPresieve P) = P
/-- a sieve on an affine open in the affine site -/
abbrev JBAffineSieve : Type _ := Σ X : Scheme.{0}, Σ U : X.AffineZariskiSite, Sieve U
noncomputable abbrev JBAffineSieveProperty (x : JBAffineSieve) : Prop := by
  rcases x with ⟨X,U,P⟩
  exact P ∈ Scheme.AffineZariskiSite.grothendieckTopology X U ↔ ∀ x ∈ U.toOpens, ∃ (V : X.AffineZariskiSite) (f : V ⟶ U), P.arrows f ∧ x ∈ V.toOpens
end JBAffineSitePresievesModels
section JBAffineSiteColimitsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme as a colimit of the spectra of rings of sections of its affine opens -/
abbrev JBAffineSiteColimit : Type _ := Scheme.{0}
noncomputable abbrev JBAffineSiteColimitProperty (x : JBAffineSiteColimit) : Prop := by
  let S := x
  exact (Scheme.AffineZariskiSite.isColimitCocone S).desc (Scheme.AffineZariskiSite.cocone S) = 𝟙 S
/-- an affine open with its comparison to the spectrum of sections -/
abbrev JBAffineSiteChart : Type _ := Σ X : Scheme.{0}, X.AffineZariskiSite
noncomputable abbrev JBAffineSiteChartProperty (x : JBAffineSiteChart) : Prop := by
  rcases x with ⟨X,U⟩
  exact let e := (Scheme.AffineZariskiSite.restrictIsoSpec X).app U; e.hom ≫ e.inv = 𝟙 _
/-- a point of a scheme -/
abbrev JBAffineSiteDirected : Type _ := Σ X : Scheme.{0}, X
noncomputable abbrev JBAffineSiteDirectedProperty (x : JBAffineSiteDirected) : Prop := by
  rcases x with ⟨X,x⟩
  exact let U := Scheme.AffineZariskiSite.directedCover X; x ∈ Set.range (U.f (U.idx x))
end JBAffineSiteColimitsModels
section JBSchemeSiteEquivalencesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a sheaf of sets on the underlying space of a scheme -/
abbrev JBZariskiSheafComparison : Type _ := Σ S : Scheme.{0}, TopCat.Sheaf (Type 0) S
noncomputable abbrev JBZariskiSheafComparisonProperty (x : JBZariskiSheafComparison) : Prop := by
  rcases x with ⟨S,F⟩
  exact let e := (Scheme.AffineZariskiSite.sheafEquiv (X := S) (A := Type 0)).counitIso.app F; e.inv ≫ e.hom = 𝟙 F
/-- a sheaf of sets on the small étale site -/
abbrev JBEtaleSheafComparison : Type _ := Σ S : Scheme.{0}, Sheaf S.smallEtaleTopology (Type 0)
noncomputable abbrev JBEtaleSheafComparisonProperty (x : JBEtaleSheafComparison) : Prop := by
  rcases x with ⟨S,F⟩
  exact let e := (Scheme.AffineEtale.sheafEquiv S (Type 0)).counitIso.app F; e.inv ≫ e.hom = 𝟙 F
/-- a sheaf of sets on the affine étale site -/
abbrev JBEtaleSheafUnit : Type _ := Σ S : Scheme.{0}, Sheaf (Scheme.AffineEtale.topology S) (Type 0)
noncomputable abbrev JBEtaleSheafUnitProperty (x : JBEtaleSheafUnit) : Prop := by
  rcases x with ⟨S,F⟩
  exact let e := (Scheme.AffineEtale.sheafEquiv S (Type 0)).unitIso.app F; e.hom ≫ e.inv = 𝟙 F
end JBSchemeSiteEquivalencesModels
section JBProEtaleForgettingModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism in the pro-étale site of a scheme -/
abbrev JBProEtaleMap : Type _ := Σ S : Scheme.{0}, Σ X Y : S.ProEt, X ⟶ Y
noncomputable abbrev JBProEtaleMapProperty (x : JBProEtaleMap) : Prop := by
  rcases x with ⟨S,X,Y,f⟩
  exact (Scheme.ProEt.forgetFullyFaithful S).preimage ((Scheme.ProEt.forget S).map f) = f
/-- an object of the pro-étale site of an empty scheme -/
abbrev JBProEtaleEmpty : Type _ := Σ S : Scheme.{0}, PLift (IsEmpty S) × S.ProEt
noncomputable abbrev JBProEtaleEmptyProperty (x : JBProEtaleEmpty) : Prop := by
  rcases x with ⟨S,h,X⟩
  exact have := h.down; let e := (Scheme.ProEt.equivOfIsEmpty.{0,0} S).unitIso.app X; e.hom ≫ e.inv = 𝟙 X
/-- a scheme equipped with its pro-étale precoverage -/
abbrev JBProEtaleTopology : Type _ := Scheme.{0}
noncomputable abbrev JBProEtaleTopologyProperty (x : JBProEtaleTopology) : Prop := by
  let S := x
  exact Scheme.ProEt.topology S = (Scheme.ProEt.precoverage S).toGrothendieck
end JBProEtaleForgettingModels
section JBSchemeSiteChartsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an étale morphism from the spectrum of a ring into a scheme -/
abbrev JBAffineEtaleChart : Type _ := Σ S : Scheme.{0}, Σ R : CommRingCat.{0}, {f : Spec R ⟶ S // Etale f}
noncomputable abbrev JBAffineEtaleChartProperty (x : JBAffineEtaleChart) : Prop := by
  rcases x with ⟨S,R,f,h⟩
  exact have := h; ((Scheme.AffineEtale.Spec S).obj (Scheme.AffineEtale.mk f)).hom = f
/-- a quasi-coherent algebra on the affine site and a section defining a basic open -/
abbrev JBSiteRelativeGluing : Type _ := Σ X : Scheme.{0}, Σ F : X.AffineZariskiSiteᵒᵖ ⥤ CommRingCat.{0}, Σ a : (Scheme.AffineZariskiSite.toOpensFunctor X).op ⋙ X.presheaf ⟶ F, PLift a.Coequifibered × (Σ U : X.AffineZariskiSite, Γ(X,U.toOpens))
noncomputable abbrev JBSiteRelativeGluingProperty (x : JBSiteRelativeGluing) : Prop := by
  rcases x with ⟨X,F,a,h,U,r⟩
  exact ((Scheme.AffineZariskiSite.relativeGluingData h.down).functor.map (homOfLE (U.basicOpen_le r))).opensRange = PrimeSpectrum.basicOpen (a.app (.op U) r)
end JBSchemeSiteChartsModels
section JBOpenChartRepresentabilityModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a family of relatively representable open immersions into a Zariski sheaf with a distinguished index -/
abbrev JBSchemeSheafGluing : Type _ := Σ F : Sheaf Scheme.zariskiTopology.{0} (Type 0), Σ I : Type, Σ X : I → Scheme.{0}, Σ f : (i : I) → yoneda.obj (X i) ⟶ F.1, PLift (∀ i, IsOpenImmersion.presheaf (f i)) × I
noncomputable abbrev JBSchemeSheafGluingProperty (x : JBSchemeSheafGluing) : Prop := by
  rcases x with ⟨F,I,X,f,h,i⟩
  exact yoneda.map (Scheme.LocalRepresentability.toGlued (F := F) (f := f) h.down i) ≫ (Scheme.LocalRepresentability.yonedaGluedToSheaf (F := F) (f := f) h.down).hom = f i
/-- a locally surjective family of relatively representable open immersions into a Zariski sheaf -/
abbrev JBSchemeSheafGlued : Type _ := Σ F : Sheaf Scheme.zariskiTopology.{0} (Type 0), Σ I : Type, Σ X : I → Scheme.{0}, Σ f : (i : I) → yoneda.obj (X i) ⟶ F.1, PLift (∀ i, IsOpenImmersion.presheaf (f i)) × PLift (Presheaf.IsLocallySurjective Scheme.zariskiTopology (Limits.Sigma.desc f))
noncomputable abbrev JBSchemeSheafGluedProperty (x : JBSchemeSheafGlued) : Prop := by
  rcases x with ⟨F,I,X,f,h,s⟩
  exact letI := s.down; let e := Scheme.LocalRepresentability.yonedaIsoSheaf (F := F) (f := f) h.down; e.inv ≫ Scheme.LocalRepresentability.yonedaGluedToSheaf (F := F) (f := f) h.down = 𝟙 F
end JBOpenChartRepresentabilityModels
section
open CategoryTheory
/-- A natural transformation with small source and target values, marked at a source element. -/
structure GrpCatSmallTransformation (X : Type) [SmallCategory X] where
  F : X ⥤ GrpCat.{1}
  G : X ⥤ GrpCat.{1}
  [smallF : ∀ U, Small.{0} (F.obj U)]
  [smallG : ∀ U, Small.{0} (G.obj U)]
  τ : F ⟶ G
  U : X
  u : F.obj U
/-- Marked transformation of objectwise small group diagrams. -/
noncomputable abbrev GrpCatSmallNaturalDatum (X : Type) [SmallCategory X] : Type 2 :=
  GrpCatSmallTransformation X
/-- Element of a reduced group diagram. -/
noncomputable abbrev GrpCatShrunkElement (X : Type) [SmallCategory X] : Type 2 :=
  Σ d : GrpCatSmallTransformation X, letI := d.smallG; ↥((GrpCat.shrinkFunctor.{0} d.G).obj d.U)
noncomputable abbrev GrpCatSmallAfter {X : Type} [SmallCategory X] (x : GrpCatSmallNaturalDatum X) : GrpCatShrunkElement X := letI := x.smallF; letI := x.smallG; ⟨x,((GrpCat.shrinkFunctorMap.{0} x.τ).app x.U) (Shrink.mulEquiv.symm x.u)⟩
noncomputable abbrev GrpCatSmallBefore {X : Type} [SmallCategory X] (x : GrpCatSmallNaturalDatum X) : GrpCatShrunkElement X := letI := x.smallF; letI := x.smallG; ⟨x,Shrink.mulEquiv.symm ((x.τ.app x.U) x.u)⟩
end
section
open CategoryTheory
/-- A natural transformation with small source and target values, marked at a source element. -/
structure MonCatSmallTransformation (X : Type) [SmallCategory X] where
  F : X ⥤ MonCat.{1}
  G : X ⥤ MonCat.{1}
  [smallF : ∀ U, Small.{0} (F.obj U)]
  [smallG : ∀ U, Small.{0} (G.obj U)]
  τ : F ⟶ G
  U : X
  u : F.obj U
/-- Marked transformation of objectwise small monoid diagrams. -/
noncomputable abbrev MonCatSmallNaturalDatum (X : Type) [SmallCategory X] : Type 2 :=
  MonCatSmallTransformation X
/-- Element of a reduced monoid diagram. -/
noncomputable abbrev MonCatShrunkElement (X : Type) [SmallCategory X] : Type 2 :=
  Σ d : MonCatSmallTransformation X, letI := d.smallG; ↥((MonCat.shrinkFunctor.{0} d.G).obj d.U)
noncomputable abbrev MonCatSmallAfter {X : Type} [SmallCategory X] (x : MonCatSmallNaturalDatum X) : MonCatShrunkElement X := letI := x.smallF; letI := x.smallG; ⟨x,((MonCat.shrinkFunctorMap.{0} x.τ).app x.U) (Shrink.mulEquiv.symm x.u)⟩
noncomputable abbrev MonCatSmallBefore {X : Type} [SmallCategory X] (x : MonCatSmallNaturalDatum X) : MonCatShrunkElement X := letI := x.smallF; letI := x.smallG; ⟨x,Shrink.mulEquiv.symm ((x.τ.app x.U) x.u)⟩
end
section
open CategoryTheory Opposite
/-- Composable pair of morphisms of commutative groups. -/
noncomputable abbrev CommGrpCatPostcomposition : Type 1 :=
  Σ G H K : CommGrpCat.{0}, Quiver.Hom G H × Quiver.Hom H K
/-- Function between the outer commutative groups of a composable pair. -/
noncomputable abbrev CommGrpCatPostcompositionValue : Type 1 :=
  Σ d : CommGrpCatPostcomposition, ↥d.1 → ↥d.2.2.1
noncomputable abbrev CommGrpCatPostcompositionHom (x : CommGrpCatPostcomposition) : CommGrpCatPostcompositionValue := ⟨x,fun z => (show ↥x.1 →* ↥x.2.2.1 from ((CommGrpCat.coyoneda.obj (op x.1)).map x.2.2.2.2) x.2.2.2.1.hom) z⟩
noncomputable abbrev CommGrpCatPostcompositionFun (x : CommGrpCatPostcomposition) : CommGrpCatPostcompositionValue := ⟨x,((CommGrpCat.coyonedaType.obj (op ↥x.1)).map x.2.2.2.2) (fun z => x.2.2.2.1 z)⟩
noncomputable abbrev CommGrpCatPostcompositionDirect (x : CommGrpCatPostcomposition) : CommGrpCatPostcompositionValue := ⟨x,fun z => (x.2.2.2.1 ≫ x.2.2.2.2) z⟩
/-- Composable pair of morphisms of abelian groups. -/
noncomputable abbrev AddCommGrpCatPostcomposition : Type 1 :=
  Σ G H K : AddCommGrpCat.{0}, Quiver.Hom G H × Quiver.Hom H K
/-- Function between the outer abelian groups of a composable pair. -/
noncomputable abbrev AddCommGrpCatPostcompositionValue : Type 1 :=
  Σ d : AddCommGrpCatPostcomposition, ↥d.1 → ↥d.2.2.1
noncomputable abbrev AddCommGrpCatPostcompositionHom (x : AddCommGrpCatPostcomposition) : AddCommGrpCatPostcompositionValue := ⟨x,fun z => (show ↥x.1 →+ ↥x.2.2.1 from ((AddCommGrpCat.coyoneda.obj (op x.1)).map x.2.2.2.2) x.2.2.2.1.hom) z⟩
noncomputable abbrev AddCommGrpCatPostcompositionFun (x : AddCommGrpCatPostcomposition) : AddCommGrpCatPostcompositionValue := ⟨x,((AddCommGrpCat.coyonedaType.obj (op ↥x.1)).map x.2.2.2.2) (fun z => x.2.2.2.1 z)⟩
noncomputable abbrev AddCommGrpCatPostcompositionDirect (x : AddCommGrpCatPostcomposition) : AddCommGrpCatPostcompositionValue := ⟨x,fun z => (x.2.2.2.1 ≫ x.2.2.2.2) z⟩
end
section
open CategoryTheory Opposite
/-- Function from a singleton to a commutative ring. -/
noncomputable abbrev CommRingPowerFunction : Type 1 :=
  Σ R : CommRingCat.{0}, Unit → ↥R
/-- Element of a commutative ring object. -/
noncomputable abbrev CommRingPowerValue : Type 1 :=
  Σ R : CommRingCat.{0}, ↥R
noncomputable abbrev CommRingPowerDirect (x : CommRingPowerFunction) : CommRingPowerValue := ⟨x.1,x.2 ()⟩
noncomputable abbrev CommRingPowerByIso (x : CommRingPowerFunction) : CommRingPowerValue := ⟨x.1,((CommRingCat.coyonedaUnique (n := Unit)).hom.app x.1) x.2⟩
noncomputable abbrev CommRingPowerByAdjunction (x : CommRingPowerFunction) : CommRingPowerValue := ⟨x.1,(show Quiver.Hom (CommRingCat.of (Unit → ↥x.1)) x.1 from ((CommRingCat.coyonedaAdj x.1).unit.app Unit) ()) x.2⟩
noncomputable abbrev CommRingPowerByProduct (x : CommRingPowerFunction) : CommRingPowerValue := ⟨x.1,let f : ↥((CommRingCat.coyoneda.obj (op Unit)).obj x.1) := x.2; f ()⟩
end
section
open CategoryTheory
/-- Group homomorphism from the infinite cyclic group. -/
noncomputable abbrev GrpCatCyclicArrow (G : Type) [Group G] : Type :=
  Quiver.Hom (GrpCat.of (ULift.{0} (Multiplicative ℤ))) (GrpCat.of G)
noncomputable def GrpCatCyclicArrowOf {G : Type} [Group G] (x : G) : GrpCatCyclicArrow G := (GrpCat.coyonedaObjIsoForget.inv.app (GrpCat.of G)) x
noncomputable def GrpCatCyclicArrowElement {G : Type} [Group G] (x : GrpCatCyclicArrow G) : G := (GrpCat.coyonedaObjIsoForget.hom.app (GrpCat.of G)) x
/-- Abelian group homomorphism from the infinite cyclic group. -/
noncomputable abbrev CommGrpCatCyclicArrow (G : Type) [CommGroup G] : Type :=
  Quiver.Hom (CommGrpCat.of (ULift.{0} (Multiplicative ℤ))) (CommGrpCat.of G)
noncomputable def CommGrpCatCyclicArrowOf {G : Type} [CommGroup G] (x : G) : CommGrpCatCyclicArrow G := (CommGrpCat.coyonedaObjIsoForget.inv.app (CommGrpCat.of G)) x
noncomputable def CommGrpCatCyclicArrowElement {G : Type} [CommGroup G] (x : CommGrpCatCyclicArrow G) : G := (CommGrpCat.coyonedaObjIsoForget.hom.app (CommGrpCat.of G)) x
/-- Additive group homomorphism from the infinite cyclic group. -/
noncomputable abbrev AddGrpCatCyclicArrow (G : Type) [AddGroup G] : Type :=
  Quiver.Hom (AddGrpCat.of (ULift.{0} ℤ)) (AddGrpCat.of G)
noncomputable def AddGrpCatCyclicArrowOf {G : Type} [AddGroup G] (x : G) : AddGrpCatCyclicArrow G := (AddGrpCat.coyonedaObjIsoForget.inv.app (AddGrpCat.of G)) x
noncomputable def AddGrpCatCyclicArrowElement {G : Type} [AddGroup G] (x : AddGrpCatCyclicArrow G) : G := (AddGrpCat.coyonedaObjIsoForget.hom.app (AddGrpCat.of G)) x
/-- Additive abelian group homomorphism from the infinite cyclic group. -/
noncomputable abbrev AddCommGrpCatCyclicArrow (G : Type) [AddCommGroup G] : Type :=
  Quiver.Hom (AddCommGrpCat.of (ULift.{0} ℤ)) (AddCommGrpCat.of G)
noncomputable def AddCommGrpCatCyclicArrowOf {G : Type} [AddCommGroup G] (x : G) : AddCommGrpCatCyclicArrow G := (AddCommGrpCat.coyonedaObjIsoForget.inv.app (AddCommGrpCat.of G)) x
noncomputable def AddCommGrpCatCyclicArrowElement {G : Type} [AddCommGroup G] (x : AddCommGrpCatCyclicArrow G) : G := (AddCommGrpCat.coyonedaObjIsoForget.hom.app (AddCommGrpCat.of G)) x
end
section
open CategoryTheory CategoryTheory.Limits
/-- A map from a free module sheaf with a marked generator. -/
structure FreeModuleEvaluationData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasWeakSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  I : Type
  i : I
  M : SheafOfModules.{0} R
  f : SheafOfModules.free I ⟶ M
/-- Map from a free module sheaf marked at a generator. -/
noncomputable abbrev FreeModuleEvaluation (X : Type) [SmallCategory X] : Type 1 :=
  FreeModuleEvaluationData X
/-- Section in the target of a marked free sheaf map. -/
noncomputable abbrev FreeModuleSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : FreeModuleEvaluationData X, d.M.sections
noncomputable abbrev FreeModuleByEquiv {X : Type} [SmallCategory X] (x : FreeModuleEvaluation X) : FreeModuleSection X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.freeHomEquiv x.M x.f x.i⟩
noncomputable abbrev FreeModuleByDirect {X : Type} [SmallCategory X] (x : FreeModuleEvaluation X) : FreeModuleSection X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.sectionsMap x.f (SheafOfModules.freeSection x.i)⟩
noncomputable abbrev FreeModuleByUnit {X : Type} [SmallCategory X] (x : FreeModuleEvaluation X) : FreeModuleSection X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.unitHomEquiv x.M (SheafOfModules.ιFree x.i ≫ x.f)⟩
noncomputable abbrev FreeModuleByCofan {X : Type} [SmallCategory X] (x : FreeModuleEvaluation X) : FreeModuleSection X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.unitHomEquiv x.M ((SheafOfModules.freeCofan x.I).inj x.i ≫ x.f)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A function between sets of generators, marked in its domain. -/
structure FreeModuleReindexData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasWeakSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  I : Type
  i : I
  K : Type
  f : I → K
/-- Marked change of free sheaf generators. -/
noncomputable abbrev FreeModuleReindex (X : Type) [SmallCategory X] : Type 1 :=
  FreeModuleReindexData X
/-- Section after a change of free sheaf generators. -/
noncomputable abbrev FreeModuleReindexed (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : FreeModuleReindexData X, letI := x.a; letI := x.b; (SheafOfModules.free (R := x.R) x.K).sections
/-- Map between free sheaves after a change of generators. -/
noncomputable abbrev FreeModuleReindexMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : FreeModuleReindexData X, letI := x.a; letI := x.b; Quiver.Hom (SheafOfModules.free (R := x.R) x.I) (SheafOfModules.free (R := x.R) x.K)
noncomputable abbrev FreeModuleIndexDirect {X : Type} [SmallCategory X] (x : FreeModuleReindex X) : FreeModuleReindexed X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.freeSection (R := x.R) (x.f x.i)⟩
noncomputable abbrev FreeModuleIndexImage {X : Type} [SmallCategory X] (x : FreeModuleReindex X) : FreeModuleReindexed X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.sectionsMap (SheafOfModules.freeMap (R := x.R) x.f) (SheafOfModules.freeSection x.i)⟩
noncomputable abbrev FreeModuleIndexInduced {X : Type} [SmallCategory X] (x : FreeModuleReindex X) : FreeModuleReindexMap X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.freeMap (R := x.R) x.f⟩
noncomputable abbrev FreeModuleIndexFunctor {X : Type} [SmallCategory X] (x : FreeModuleReindex X) : FreeModuleReindexMap X := letI := x.a; letI := x.b; ⟨x,(SheafOfModules.freeFunctor (R := x.R)).map (↾x.f)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A coproduct preserving functor between categories of modules and an identification of units. -/
structure FreeSheafTransportData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasWeakSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  I : Type
  Y : Type
  [cat : SmallCategory Y]
  K : GrothendieckTopology Y
  S : Sheaf K RingCat.{0}
  [e : HasSheafify K AddCommGrpCat.{0}]
  [w : K.WEqualsLocallyBijective AddCommGrpCat.{0}]
  F : SheafOfModules.{0} R ⥤ SheafOfModules.{0} S
  [p : PreservesColimitsOfShape (Discrete I) F]
  η : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)
/-- Transport datum for a free module sheaf. -/
noncomputable abbrev FreeSheafTransport (X : Type) [SmallCategory X] : Type 1 :=
  FreeSheafTransportData X
/-- Comparison map for a transported free sheaf. -/
noncomputable abbrev FreeSheafTransportArrow (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : FreeSheafTransportData X, letI := x.a; letI := x.b; letI := x.cat; letI := x.e; letI := x.w; Quiver.Hom (SheafOfModules.free (R := x.S) x.I) (x.F.obj (SheafOfModules.free (R := x.R) x.I))
noncomputable abbrev FreeSheafTransportDirect {X : Type} [SmallCategory X] (x : FreeSheafTransport X) : FreeSheafTransportArrow X := letI := x.a; letI := x.b; letI := x.cat; letI := x.e; letI := x.w; ⟨x,SheafOfModules.mapFree x.F x.I x.η.hom⟩
noncomputable abbrev FreeSheafTransportViaIso {X : Type} [SmallCategory X] (x : FreeSheafTransport X) : FreeSheafTransportArrow X := letI := x.a; letI := x.b; letI := x.cat; letI := x.e; letI := x.w; letI := x.p; ⟨x,(SheafOfModules.mapFreeIso x.F x.I x.η).hom⟩
end
section
open CategoryTheory
/-- A presheaf of modules over a presheaf of rings with a specified ring sheafification. -/
structure CanonicalSheafificationData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R₀ : Xᵒᵖ ⥤ RingCat.{0}
  R : Sheaf J RingCat.{0}
  M : PresheafOfModules.{0} R₀
  α : R₀ ⟶ R.obj
  [ai : Presheaf.IsLocallyInjective J α]
  [asu : Presheaf.IsLocallySurjective J α]
  [w : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [s : HasWeakSheafify J AddCommGrpCat.{0}]
/-- Module presheaf over rings marked for sheafification. -/
noncomputable abbrev CanonicalSheafificationInput (X : Type) [SmallCategory X] : Type 1 :=
  CanonicalSheafificationData X
/-- Additive sheaf over marked rings. -/
noncomputable abbrev CanonicalSheafificationOutput (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : CanonicalSheafificationData X, Sheaf d.J AddCommGrpCat.{0}
/-- Additive map into the associated sheaf. -/
noncomputable abbrev CanonicalSheafificationArrow (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : CanonicalSheafificationData X, letI := x.s; Quiver.Hom x.M.presheaf (CategoryTheory.sheafify x.J x.M.presheaf)
noncomputable abbrev CanonicalSheafificationAfter {X : Type} [SmallCategory X] (x : CanonicalSheafificationInput X) : CanonicalSheafificationOutput X := letI := x.ai; letI := x.asu; letI := x.w; letI := x.s; ⟨x,(SheafOfModules.toSheaf x.R).obj ((PresheafOfModules.sheafification (R := x.R) x.α).obj x.M)⟩
noncomputable abbrev CanonicalSheafificationBefore {X : Type} [SmallCategory X] (x : CanonicalSheafificationInput X) : CanonicalSheafificationOutput X := letI := x.ai; letI := x.asu; letI := x.w; letI := x.s; ⟨x,(presheafToSheaf x.J AddCommGrpCat).obj x.M.presheaf⟩
noncomputable abbrev CanonicalSheafificationAdjunctionUnit {X : Type} [SmallCategory X] (x : CanonicalSheafificationInput X) : CanonicalSheafificationArrow X := letI := x.ai; letI := x.asu; letI := x.w; letI := x.s; ⟨x,(PresheafOfModules.toPresheaf x.R₀).map ((PresheafOfModules.sheafificationAdjunction (R := x.R) x.α).unit.app x.M)⟩
noncomputable abbrev CanonicalSheafificationAdditiveUnit {X : Type} [SmallCategory X] (x : CanonicalSheafificationInput X) : CanonicalSheafificationArrow X := letI := x.ai; letI := x.asu; letI := x.w; letI := x.s; ⟨x,CategoryTheory.toSheafify x.J x.M.presheaf⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A global presentation of a sheaf of modules over a variable ringed site. -/
structure GlobalPresentationData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasWeakSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  p : M.Presentation
/-- Global presentation of a module sheaf. -/
noncomputable abbrev GlobalModulePresentation (X : Type) [SmallCategory X] : Type 1 :=
  GlobalPresentationData X
/-- Generating system attached to a module presentation. -/
noncomputable abbrev GlobalGeneratingSystem (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : GlobalPresentationData X, letI := x.a; letI := x.b; Σ N : SheafOfModules.{0} x.R, N.GeneratingSections
noncomputable abbrev GlobalPresentationGenerators {X : Type} [SmallCategory X] (x : GlobalModulePresentation X) : GlobalGeneratingSystem X := letI := x.a; letI := x.b; ⟨x,x.M,x.p.generators⟩
noncomputable abbrev GlobalPresentationRelations {X : Type} [SmallCategory X] (x : GlobalModulePresentation X) : GlobalGeneratingSystem X := letI := x.a; letI := x.b; ⟨x,kernel x.p.generators.π,x.p.relations⟩
noncomputable abbrev GlobalPresentationFinite {X : Type} [SmallCategory X]  (x : GlobalModulePresentation X) : Prop := letI := x.a; letI := x.b; SheafOfModules.Presentation.IsFinite x.p
noncomputable abbrev GlobalGeneratingFinite {X : Type} [SmallCategory X]  (x : GlobalGeneratingSystem X) : Prop := letI := x.1.a; letI := x.1.b; SheafOfModules.GeneratingSections.IsFiniteType x.2.2
end
section
open CategoryTheory CategoryTheory.Limits
/-- A sheaf of modules exhibited as a cokernel of a map between free module sheaves. -/
structure FreeCokernelData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  I : Type
  K : Type
  M : SheafOfModules.{0} R
  f : SheafOfModules.free (R := R) I ⟶ SheafOfModules.free (R := R) K
  g : SheafOfModules.free (R := R) K ⟶ M
  h : f ≫ g = 0
  l : IsColimit (CokernelCofork.ofπ g h)
/-- Cokernel diagram of free module sheaves. -/
noncomputable abbrev FreeCokernelInput (X : Type) [SmallCategory X] : Type 1 :=
  FreeCokernelData X
/-- Presentation attached to a free cokernel diagram. -/
noncomputable abbrev FreeCokernelOutput (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : FreeCokernelData X, letI := x.a; letI := x.b; x.M.Presentation
noncomputable abbrev FreeCokernelPresentation {X : Type} [SmallCategory X] (x : FreeCokernelInput X) : FreeCokernelOutput X := letI := x.a; letI := x.b; ⟨x,SheafOfModules.presentationOfIsCokernelFree x.f x.g x.h x.l⟩
noncomputable abbrev FreeCokernelExplicit {X : Type} [SmallCategory X] (x : FreeCokernelInput X) : FreeCokernelOutput X := letI := x.a; letI := x.b; ⟨x,⟨SheafOfModules.generatorsOfIsCokernelFree x.f x.g x.h x.l,SheafOfModules.relationsOfIsCokernelFree x.f x.g x.h x.l⟩⟩
end
section
open CategoryTheory
/-- A module sheaf with specified local bases. -/
structure ModuleLocalBasisData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  [a : ∀ U, HasSheafify (J.over U) AddCommGrpCat.{0}]
  [b : ∀ U, (J.over U).WEqualsLocallyBijective AddCommGrpCat.{0}]
  M : SheafOfModules.{0} R
  q : SheafOfModules.LocalGeneratorsData.{0} M
  [h : SheafOfModules.LocalGeneratorsData.IsLocallyFreeData q]
/-- System of local bases of a module sheaf. -/
noncomputable abbrev ModuleLocalBasis (X : Type) [SmallCategory X] : Type 1 :=
  ModuleLocalBasisData X
/-- System of generators attached to local bases. -/
noncomputable abbrev ModuleBasisGenerators (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : ModuleLocalBasisData X, letI := x.a; letI := x.b; SheafOfModules.LocalGeneratorsData.{0} x.M
/-- Presentation system attached to local bases. -/
noncomputable abbrev ModuleBasisPresentation (X : Type) [SmallCategory X] : Type 1 :=
  Σ x : ModuleLocalBasisData X, letI := x.a; letI := x.b; SheafOfModules.QuasicoherentData.{0} x.M
noncomputable abbrev ModuleBasisForget {X : Type} [SmallCategory X] (x : ModuleLocalBasis X) : ModuleBasisGenerators X := letI := x.a; letI := x.b; ⟨x,x.q⟩
noncomputable abbrev ModuleBasisPresent {X : Type} [SmallCategory X] (x : ModuleLocalBasis X) : ModuleBasisPresentation X := letI := x.a; letI := x.b; letI := x.h; ⟨x,SheafOfModules.LocalGeneratorsData.quasiCoherentData x.q⟩
noncomputable abbrev ModuleBasisPresentForget {X : Type} [SmallCategory X] (x : ModuleBasisPresentation X) : ModuleBasisGenerators X := letI := x.1.a; letI := x.1.b; ⟨x.1,SheafOfModules.QuasicoherentData.localGeneratorsData x.2⟩
end
section JBProjectiveChartIntersectionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a chart determined by a positive degree homogeneous element -/
abbrev JBProjBaseMap : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n : ℕ, {f : R // f ∈ A (n+1)})
noncomputable abbrev JBProjBaseMapProperty (x : JBProjBaseMap) : Prop := by
  rcases x with ⟨R,A,g,n,f,h⟩
  exact letI := g; Proj.awayι A f h (Nat.succ_pos n) ≫ Proj.toSpecZero A = Spec.map (CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom A (Submonoid.powers f)))
/-- two homogeneous elements of positive degree in a graded ring -/
abbrev JBProjIntersection : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n m : ℕ, {f : R // f ∈ A (n+1)} × {y : R // y ∈ A (m+1)})
noncomputable abbrev JBProjIntersectionProperty (x : JBProjIntersection) : Prop := by
  rcases x with ⟨R,A,g,n,m,⟨f,h⟩,y,k⟩
  exact letI := g; let e := Proj.pullbackAwayιIso A h (Nat.succ_pos n) k (Nat.succ_pos m) (x := f*y) rfl; e.hom ≫ e.inv = 𝟙 _
end JBProjectiveChartIntersectionsModels
section JBProjectiveStalkComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a section of the projective structure sheaf and a point of its open set -/
abbrev JBProjStalkGerm : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ U : TopologicalSpace.Opens (ProjectiveSpectrum.top A), U × (ProjectiveSpectrum.Proj.structureSheaf A).obj.obj (Opposite.op U)
noncomputable abbrev JBProjStalkGermProperty (x : JBProjStalkGerm) : Prop := by
  rcases x with ⟨R,A,g,U,x,s⟩
  exact letI := g; Proj.stalkIso' A x.val ((ProjectiveSpectrum.Proj.structureSheaf A).presheaf.germ U x.val x.property s) = s.val x
/-- a stalk element on the projective spectrum -/
abbrev JBProjStalkInverse : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ x : ProjectiveSpectrum.top A, (ProjectiveSpectrum.Proj.structureSheaf A).presheaf.stalk x
noncomputable abbrev JBProjStalkInverseProperty (x : JBProjStalkInverse) : Prop := by
  rcases x with ⟨R,A,g,x,s⟩
  exact letI := g; homogeneousLocalizationToStalk A x (Proj.stalkIso' A x s) = s
end JBProjectiveStalkComparisonsModels
section JBProjectiveChartPointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a homogeneous element of positive degree and the map to the degree zero spectrum -/
abbrev JBProjPointBijection : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n : ℕ, {f : R // f ∈ A (n+1)})
noncomputable abbrev JBProjPointBijectionProperty (x : JBProjPointBijection) : Prop := by
  rcases x with ⟨R,A,g,n,f,h⟩
  exact letI := g; Function.Bijective (ProjIsoSpecTopComponent.toSpec A f)
/-- the two point maps for a positive degree homogeneous element -/
abbrev JBProjPointReturn : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n : ℕ, {f : R // f ∈ A (n+1)})
noncomputable abbrev JBProjPointReturnProperty (x : JBProjPointReturn) : Prop := by
  rcases x with ⟨R,A,g,n,f,h⟩
  exact letI := g; ProjIsoSpecTopComponent.fromSpec h (Nat.succ_pos n) ≫ ProjIsoSpecTopComponent.toSpec A f = 𝟙 _
/-- the topological chart comparison for a positive degree homogeneous element -/
abbrev JBProjChartHomeo : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n : ℕ, {f : R // f ∈ A (n+1)})
noncomputable abbrev JBProjChartHomeoProperty (x : JBProjChartHomeo) : Prop := by
  rcases x with ⟨R,A,g,n,f,h⟩
  exact letI := g; let e := projIsoSpecTopComponent h (Nat.succ_pos n); e.hom ≫ e.inv = 𝟙 _
end JBProjectiveChartPointsModels
section JBHomogeneousChartIdealsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a positive degree homogeneous element and a prime of its degree zero localization -/
abbrev JBProjCarrierZero : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ n : ℕ, Σ f : R, PLift (f ∈ A (n+1)) × PrimeSpectrum (HomogeneousLocalization.Away A f)
noncomputable abbrev JBProjCarrierZeroProperty (x : JBProjCarrierZero) : Prop := by
  rcases x with ⟨R,A,g,n,f,h,q⟩
  exact letI := g; (0 : R) ∈ ProjIsoSpecTopComponent.FromSpec.carrier h.down q
/-- an affine point and the ideal reconstructed from it -/
abbrev JBProjCarrierPrime : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ n : ℕ, Σ f : R, PLift (f ∈ A (n+1)) × PrimeSpectrum (HomogeneousLocalization.Away A f)
noncomputable abbrev JBProjCarrierPrimeProperty (x : JBProjCarrierPrime) : Prop := by
  rcases x with ⟨R,A,g,n,f,h,q⟩
  exact letI := g; (ProjIsoSpecTopComponent.FromSpec.carrier.asIdeal h.down (Nat.succ_pos n) q).IsPrime
/-- an affine point and the associated homogeneous ideal -/
abbrev JBProjCarrierRelevant : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ n : ℕ, Σ f : R, PLift (f ∈ A (n+1)) × PrimeSpectrum (HomogeneousLocalization.Away A f)
noncomputable abbrev JBProjCarrierRelevantProperty (x : JBProjCarrierRelevant) : Prop := by
  rcases x with ⟨R,A,g,n,f,h,q⟩
  exact letI := g; ¬HomogeneousIdeal.irrelevant A ≤ ProjIsoSpecTopComponent.FromSpec.carrier.asHomogeneousIdeal h.down (Nat.succ_pos n) q
end JBHomogeneousChartIdealsModels
section JBProjectiveSectionRingsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open subset of the projective spectrum of a graded ring -/
abbrev JBProjSubring : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; TopologicalSpace.Opens (ProjectiveSpectrum.top A)
noncomputable abbrev JBProjSubringProperty (x : JBProjSubring) : Prop := by
  rcases x with ⟨R,A,g,U⟩
  exact letI := g; (0 : _) ∈ ProjectiveSpectrum.StructureSheaf.sectionsSubring (Opposite.op U) ∧ (1 : _) ∈ ProjectiveSpectrum.StructureSheaf.sectionsSubring (Opposite.op U)
/-- the ring valued and set valued structure presheaves on a projective open -/
abbrev JBProjForget : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; TopologicalSpace.Opens (ProjectiveSpectrum.top A)
noncomputable abbrev JBProjForgetProperty (x : JBProjForget) : Prop := by
  rcases x with ⟨R,A,g,U⟩
  exact letI := g; let e := (ProjectiveSpectrum.StructureSheaf.structurePresheafCompForget A).app (Opposite.op U); e.hom ≫ e.inv = 𝟙 ((ProjectiveSpectrum.StructureSheaf.structurePresheafInCommRing A ⋙ forget CommRingCat).obj (Opposite.op U))
end JBProjectiveSectionRingsModels
section JBProjectiveGermEvaluationModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a point in an open subset of a projective spectrum -/
abbrev JBProjStalkMap : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ U : TopologicalSpace.Opens (ProjectiveSpectrum.top A), U
noncomputable abbrev JBProjStalkMapProperty (x : JBProjStalkMap) : Prop := by
  rcases x with ⟨R,A,g,U,x⟩
  exact letI := g; (ProjectiveSpectrum.Proj.structureSheaf A).presheaf.germ U x.val x.property ≫ stalkToFiberRingHom A x.val = openToLocalization A U x.val x.property
/-- a section of the projective structure sheaf over an open subset -/
abbrev JBProjFractionFamily : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ U : TopologicalSpace.Opens (ProjectiveSpectrum.top A), (ProjectiveSpectrum.Proj.structureSheaf A).obj.obj (Opposite.op U)
noncomputable abbrev JBProjFractionFamilyProperty (x : JBProjFractionFamily) : Prop := by
  rcases x with ⟨R,A,g,U,s⟩
  exact letI := g; (ProjectiveSpectrum.StructureSheaf.isLocallyFraction A).pred (U := U) s.val
end JBProjectiveGermEvaluationModels
section JBAffineBasisChartsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme and an index for its affine basis cover -/
abbrev JBAffineBasisRing : Type _ := Σ X : Scheme.{0}, X.affineBasisCover.I₀
noncomputable abbrev JBAffineBasisRingProperty (x : JBAffineBasisRing) : Prop := by
  rcases x with ⟨X,i⟩
  exact X.affineBasisCover.X i = Spec (X.affineBasisCoverRing i)
/-- a scheme with its canonical cover by affine opens -/
abbrev JBAffineOpenCover : Type _ := Scheme.{0}
noncomputable abbrev JBAffineOpenCoverProperty (x : JBAffineOpenCover) : Prop := by
  let X := x
  exact X.affineOpenCover.openCover = X.affineCover
/-- a prime point on an affine scheme -/
abbrev JBAffineLocalizationCover : Type _ := Σ R : CommRingCat.{0}, ↑(Spec R)
noncomputable abbrev JBAffineLocalizationCoverProperty (x : JBAffineLocalizationCover) : Prop := by
  rcases x with ⟨R,x⟩
  exact let U := Scheme.affineBasisCoverOfAffine R; x ∈ Set.range (U.f (U.idx x))
end JBAffineBasisChartsModels
section JBDirectedAffineCoversModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an inclusion between affine opens in the directed cover of a scheme -/
abbrev JBDirectedAffineTransition : Type _ := Σ X : Scheme.{0}, Σ i j : X.directedAffineCover.I₀, i ⟶ j
noncomputable abbrev JBDirectedAffineTransitionProperty (x : JBDirectedAffineTransition) : Prop := by
  rcases x with ⟨X,i,j,h⟩
  exact X.directedAffineCover.trans h ≫ X.directedAffineCover.f j = X.directedAffineCover.f i
/-- an arrow of the directed affine cover and its canonical cocone -/
abbrev JBDirectedAffineCocone : Type _ := Σ X : Scheme.{0}, Σ i j : X.directedAffineCover.I₀, i ⟶ j
noncomputable abbrev JBDirectedAffineCoconeProperty (x : JBDirectedAffineCocone) : Prop := by
  rcases x with ⟨X,i,j,h⟩
  exact let U := X.directedAffineCover; U.functorOfLocallyDirected.map h ≫ U.coconeOfLocallyDirected.ι.app j = U.functorOfLocallyDirectedHomBase.app i
/-- a point of an intersection of two affine charts -/
abbrev JBDirectedAffineIntersection : Type _ := Σ X : Scheme.{0}, Σ i j : X.directedAffineCover.I₀, ↑(pullback (X.directedAffineCover.f i) (X.directedAffineCover.f j))
noncomputable abbrev JBDirectedAffineIntersectionProperty (x : JBDirectedAffineIntersection) : Prop := by
  rcases x with ⟨X,i,j,x⟩
  exact let U := X.directedAffineCover.intersectionOfLocallyDirected i j; ∃ k, x ∈ Set.range (U.f k)
end JBDirectedAffineCoversModels
section
open CategoryTheory CategoryTheory.Limits
/-- Marked system of commutative rings indexed. -/
noncomputable abbrev CommRingProductIndex (I : Type) : Type 1 :=
  (I → CommRingCat.{0}) × I
/-- Map from a product ring to a factor indexed. -/
noncomputable abbrev CommRingProductProjection (I : Type) : Type 1 :=
  Σ f : I → CommRingCat.{0}, Σ j : I, Quiver.Hom (CommRingCat.of (∀ i, ↥(f i))) (f j)
noncomputable abbrev RingProductByCoordinate {I : Type} (x : CommRingProductIndex I) : CommRingProductProjection I := ⟨x.1,x.2,CommRingCat.ofHom (Pi.evalRingHom (fun i => ↥(x.1 i)) x.2)⟩
noncomputable abbrev RingProductByCone {I : Type} (x : CommRingProductIndex I) : CommRingProductProjection I := ⟨x.1,x.2,(CommRingCat.piFan x.1).π.app ⟨x.2⟩⟩
noncomputable abbrev RingProductViaLimit {I : Type} (x : CommRingProductIndex I) : CommRingProductProjection I := ⟨x.1,x.2,(CommRingCat.piIsoPi x.1).inv ≫ CategoryTheory.Limits.Pi.π x.1 x.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Factorization through a monomorphism of abelian groups. -/
noncomputable abbrev AbelianMonoFactor : Type 1 :=
  Σ G H : AddCommGrpCat.{0}, Σ f : Quiver.Hom G H, MonoFactorisation f
/-- Map from the image to the codomain of an abelian group map. -/
noncomputable abbrev AbelianImageArrow : Type 1 :=
  Σ d : AbelianMonoFactor, Quiver.Hom (AddCommGrpCat.image d.2.2.1) d.2.1
noncomputable abbrev AbelianImageInclusion (x : AbelianMonoFactor) : AbelianImageArrow := ⟨x,AddCommGrpCat.image.ι x.2.2.1⟩
noncomputable abbrev AbelianImageLift (x : AbelianMonoFactor) : AbelianImageArrow := ⟨x,AddCommGrpCat.image.lift x.2.2.2 ≫ x.2.2.2.m⟩
noncomputable abbrev AbelianImageUniversal (x : AbelianMonoFactor) : AbelianImageArrow := ⟨x,(AddCommGrpCat.isImage x.2.2.1).lift x.2.2.2 ≫ x.2.2.2.m⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked cocone of abelian groups. -/
noncomputable abbrev AbelianMarkedCocone (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : X ⥤ AddCommGrpCat.{0}, Cocone F × (Σ j : X, ↥(F.obj j))
/-- Value at a marked abelian cocone vertex. -/
noncomputable abbrev AbelianCoconeValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : AbelianMarkedCocone X, ↥d.2.1.pt
noncomputable abbrev AbelianCoconeImage {X : Type} [SmallCategory X] (x : AbelianMarkedCocone X) : AbelianCoconeValue X := ⟨x,(x.2.1.ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev AbelianCoconeQuotient {X : Type} [SmallCategory X] (x : AbelianMarkedCocone X) : AbelianCoconeValue X := letI := Classical.typeDecidableEq X; ⟨x,AddCommGrpCat.Colimits.Quot.desc x.1 x.2.1 (AddCommGrpCat.Colimits.Quot.ι x.1 x.2.2.1 x.2.2.2)⟩
noncomputable abbrev AbelianCoconeRebuilt {X : Type} [SmallCategory X] (x : AbelianMarkedCocone X) : AbelianCoconeValue X := letI := Classical.typeDecidableEq X; ⟨x,((AddCommGrpCat.Colimits.toCocone x.1 (AddCommGrpCat.Colimits.Quot.desc x.1 x.2.1)).ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev AbelianCoconeUniversal {X : Type} [SmallCategory X] (x : AbelianMarkedCocone X) : AbelianCoconeValue X := letI := Classical.typeDecidableEq X; ⟨x,((AddCommGrpCat.Colimits.colimitCoconeIsColimit x.1).desc x.2.1) (((AddCommGrpCat.Colimits.colimitCocone x.1).ι.app x.2.2.1) x.2.2.2)⟩
end
section
open CategoryTheory
/-- Marked filtered diagram of groups. -/
noncomputable abbrev GrpCatSystemElement (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ GrpCat.{0}, Σ j : X, ↥(F.obj j)
/-- Class in a filtered colimit of groups. -/
noncomputable abbrev GrpCatSystemClass (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ GrpCat.{0}, ↥(GrpCat.FilteredColimits.colimit.{0,0} F)
noncomputable abbrev GrpCatSystemRepresentative {X : Type} [SmallCategory X] [IsFiltered X] (x : GrpCatSystemElement X) : GrpCatSystemClass X := ⟨x.1,GrpCat.FilteredColimits.G.mk.{0,0} x.1 x.2⟩
noncomputable abbrev GrpCatSystemViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : GrpCatSystemElement X) : GrpCatSystemClass X := ⟨x.1,((GrpCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.1) x.2.2⟩
noncomputable abbrev GrpCatSystemViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : GrpCatSystemElement X) : GrpCatSystemClass X := ⟨x.1,((MonCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ GrpCat MonCat)).ι.app x.2.1) x.2.2⟩
/-- Marked filtered diagram of additive groups. -/
noncomputable abbrev AddGrpCatSystemElement (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ AddGrpCat.{0}, Σ j : X, ↥(F.obj j)
/-- Class in a filtered colimit of additive groups. -/
noncomputable abbrev AddGrpCatSystemClass (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ AddGrpCat.{0}, ↥(AddGrpCat.FilteredColimits.colimit.{0,0} F)
noncomputable abbrev AddGrpCatSystemRepresentative {X : Type} [SmallCategory X] [IsFiltered X] (x : AddGrpCatSystemElement X) : AddGrpCatSystemClass X := ⟨x.1,AddGrpCat.FilteredColimits.G.mk.{0,0} x.1 x.2⟩
noncomputable abbrev AddGrpCatSystemViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : AddGrpCatSystemElement X) : AddGrpCatSystemClass X := ⟨x.1,((AddGrpCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.1) x.2.2⟩
noncomputable abbrev AddGrpCatSystemViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : AddGrpCatSystemElement X) : AddGrpCatSystemClass X := ⟨x.1,((AddMonCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ AddGrpCat AddMonCat)).ι.app x.2.1) x.2.2⟩
end
section
open CategoryTheory
/-- Marked filtered cocone of commutative groups. -/
noncomputable abbrev CommGrpCatFilteredCoconeDatum (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ CommGrpCat.{0}, CategoryTheory.Limits.Cocone F × (Σ j : X, ↥(F.obj j))
/-- Value at a filtered cocone vertex of commutative groups. -/
noncomputable abbrev CommGrpCatFilteredVertex (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ d : CommGrpCatFilteredCoconeDatum X, ↥d.2.1.pt
noncomputable abbrev CommGrpCatFilteredDirect {X : Type} [SmallCategory X] [IsFiltered X] (x : CommGrpCatFilteredCoconeDatum X) : CommGrpCatFilteredVertex X := ⟨x,(x.2.1.ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev CommGrpCatFilteredViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : CommGrpCatFilteredCoconeDatum X) : CommGrpCatFilteredVertex X := ⟨x,((CommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((CommGrpCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.2.1) x.2.2.2)⟩
noncomputable abbrev CommGrpCatFilteredViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : CommGrpCatFilteredCoconeDatum X) : CommGrpCatFilteredVertex X := ⟨x,((CommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((GrpCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ CommGrpCat GrpCat)).ι.app x.2.2.1) x.2.2.2)⟩
/-- Marked filtered cocone of abelian groups. -/
noncomputable abbrev AddCommGrpCatFilteredCoconeDatum (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ AddCommGrpCat.{0}, CategoryTheory.Limits.Cocone F × (Σ j : X, ↥(F.obj j))
/-- Value at a filtered cocone vertex of abelian groups. -/
noncomputable abbrev AddCommGrpCatFilteredVertex (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ d : AddCommGrpCatFilteredCoconeDatum X, ↥d.2.1.pt
noncomputable abbrev AddCommGrpCatFilteredDirect {X : Type} [SmallCategory X] [IsFiltered X] (x : AddCommGrpCatFilteredCoconeDatum X) : AddCommGrpCatFilteredVertex X := ⟨x,(x.2.1.ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev AddCommGrpCatFilteredViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : AddCommGrpCatFilteredCoconeDatum X) : AddCommGrpCatFilteredVertex X := ⟨x,((AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((AddCommGrpCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.2.1) x.2.2.2)⟩
noncomputable abbrev AddCommGrpCatFilteredViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : AddCommGrpCatFilteredCoconeDatum X) : AddCommGrpCatFilteredVertex X := ⟨x,((AddCommGrpCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((AddGrpCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ AddCommGrpCat AddGrpCat)).ι.app x.2.2.1) x.2.2.2)⟩
end
section
open CategoryTheory
/-- Marked filtered cocone of rings. -/
noncomputable abbrev RingCatFilteredCoconeDatum (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ RingCat.{0}, CategoryTheory.Limits.Cocone F × (Σ j : X, ↥(F.obj j))
/-- Value at a filtered cocone vertex of rings. -/
noncomputable abbrev RingCatFilteredVertex (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ d : RingCatFilteredCoconeDatum X, ↥d.2.1.pt
noncomputable abbrev RingCatFilteredDirect {X : Type} [SmallCategory X] [IsFiltered X] (x : RingCatFilteredCoconeDatum X) : RingCatFilteredVertex X := ⟨x,(x.2.1.ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev RingCatFilteredViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : RingCatFilteredCoconeDatum X) : RingCatFilteredVertex X := ⟨x,((RingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((RingCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.2.1) x.2.2.2)⟩
noncomputable abbrev RingCatFilteredViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : RingCatFilteredCoconeDatum X) : RingCatFilteredVertex X := ⟨x,((RingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((SemiRingCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ RingCat SemiRingCat)).ι.app x.2.2.1) x.2.2.2)⟩
/-- Marked filtered cocone of commutative rings. -/
noncomputable abbrev CommRingCatFilteredCoconeDatum (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ CommRingCat.{0}, CategoryTheory.Limits.Cocone F × (Σ j : X, ↥(F.obj j))
/-- Value at a filtered cocone vertex of commutative rings. -/
noncomputable abbrev CommRingCatFilteredVertex (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ d : CommRingCatFilteredCoconeDatum X, ↥d.2.1.pt
noncomputable abbrev CommRingCatFilteredDirect {X : Type} [SmallCategory X] [IsFiltered X] (x : CommRingCatFilteredCoconeDatum X) : CommRingCatFilteredVertex X := ⟨x,(x.2.1.ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev CommRingCatFilteredViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : CommRingCatFilteredCoconeDatum X) : CommRingCatFilteredVertex X := ⟨x,((CommRingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((CommRingCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.2.1) x.2.2.2)⟩
noncomputable abbrev CommRingCatFilteredViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : CommRingCatFilteredCoconeDatum X) : CommRingCatFilteredVertex X := ⟨x,((CommRingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((RingCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ CommRingCat RingCat)).ι.app x.2.2.1) x.2.2.2)⟩
end
section
open CategoryTheory
/-- Marked filtered cocone of semirings. -/
noncomputable abbrev SemiRingCatFilteredCoconeDatum (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ SemiRingCat.{0}, CategoryTheory.Limits.Cocone F × (Σ j : X, ↥(F.obj j))
/-- Value at a filtered cocone vertex of semirings. -/
noncomputable abbrev SemiRingCatFilteredVertex (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ d : SemiRingCatFilteredCoconeDatum X, ↥d.2.1.pt
noncomputable abbrev SemiRingCatFilteredDirect {X : Type} [SmallCategory X] [IsFiltered X] (x : SemiRingCatFilteredCoconeDatum X) : SemiRingCatFilteredVertex X := ⟨x,(x.2.1.ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev SemiRingCatFilteredViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : SemiRingCatFilteredCoconeDatum X) : SemiRingCatFilteredVertex X := ⟨x,((SemiRingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((SemiRingCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.2.1) x.2.2.2)⟩
noncomputable abbrev SemiRingCatFilteredViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : SemiRingCatFilteredCoconeDatum X) : SemiRingCatFilteredVertex X := ⟨x,((SemiRingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((MonCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ SemiRingCat MonCat)).ι.app x.2.2.1) x.2.2.2)⟩
/-- Marked filtered cocone of commutative semirings. -/
noncomputable abbrev CommSemiRingCatFilteredCoconeDatum (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ F : X ⥤ CommSemiRingCat.{0}, CategoryTheory.Limits.Cocone F × (Σ j : X, ↥(F.obj j))
/-- Value at a filtered cocone vertex of commutative semirings. -/
noncomputable abbrev CommSemiRingCatFilteredVertex (X : Type) [SmallCategory X] [IsFiltered X] : Type 1 :=
  Σ d : CommSemiRingCatFilteredCoconeDatum X, ↥d.2.1.pt
noncomputable abbrev CommSemiRingCatFilteredDirect {X : Type} [SmallCategory X] [IsFiltered X] (x : CommSemiRingCatFilteredCoconeDatum X) : CommSemiRingCatFilteredVertex X := ⟨x,(x.2.1.ι.app x.2.2.1) x.2.2.2⟩
noncomputable abbrev CommSemiRingCatFilteredViaLeg {X : Type} [SmallCategory X] [IsFiltered X] (x : CommSemiRingCatFilteredCoconeDatum X) : CommSemiRingCatFilteredVertex X := ⟨x,((CommSemiRingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((CommSemiRingCat.FilteredColimits.colimitCocone.{0,0} x.1).ι.app x.2.2.1) x.2.2.2)⟩
noncomputable abbrev CommSemiRingCatFilteredViaForget {X : Type} [SmallCategory X] [IsFiltered X] (x : CommSemiRingCatFilteredCoconeDatum X) : CommSemiRingCatFilteredVertex X := ⟨x,((CommSemiRingCat.FilteredColimits.colimitCoconeIsColimit.{0,0} x.1).desc x.2.1) (((SemiRingCat.FilteredColimits.colimitCocone.{0,0} (x.1 ⋙ forget₂ CommSemiRingCat SemiRingCat)).ι.app x.2.2.1) x.2.2.2)⟩
end
section JBSpectrumFractionRestrictionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
/-- a restriction of a family of stalk elements on the prime spectrum -/
abbrev JBAffineFraction : Type _ := Σ R : CommRingCat.{0}, Σ U V : Opens (PrimeSpectrum.Top R), (U ⟶ V) × (∀ x : V, StructureSheaf.Localizations R x.val)
noncomputable abbrev JBAffineFractionProperty (x : JBAffineFraction) : Prop := by
  rcases x with ⟨R,U,V,i,f⟩
  exact StructureSheaf.IsFraction f → StructureSheaf.IsFraction (fun x : U => f (i x))
/-- a restriction of a family of stalk elements on the projective spectrum of a graded ring -/
abbrev JBProjectiveFraction : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ U V : Opens (ProjectiveSpectrum.top A), (U ⟶ V) × (∀ x : V, letI := ProjectiveSpectrum.isPrime x.val; HomogeneousLocalization.AtPrime A (HomogeneousIdeal.toIdeal (ProjectiveSpectrum.asHomogeneousIdeal x.val)))
noncomputable abbrev JBProjectiveFractionProperty (x : JBProjectiveFraction) : Prop := by
  rcases x with ⟨R,A,g,U,V,i,f⟩
  exact letI := g; ProjectiveSpectrum.StructureSheaf.IsFraction f → ProjectiveSpectrum.StructureSheaf.IsFraction (fun x : U => f (i x))
end JBSpectrumFractionRestrictionsModels
/-- three points of a nonempty finite chain -/
abbrev JBChainImplication : Type _ := Σ n : ℕ, Fin (n+1) × Fin (n+1) × Fin (n+1)
noncomputable abbrev JBChainLatticeAxioms (n : ℕ) :=
  Fintype.toCompleteDistribLatticeMinimalAxioms (Fin (n+1))
noncomputable abbrev JBChainImplicationProperty (x : JBChainImplication) : Prop := by
  rcases x with ⟨n,a,b,c⟩
  exact let L : CompleteDistribLattice (Fin (n+1)) := .ofMinimalAxioms (JBChainLatticeAxioms n); letI := L; a ≤ (b ⇨ c) ↔ a ⊓ b ≤ c
/-- a point of a nonempty finite chain -/
abbrev JBChainSelfImplication : Type _ := Σ n : ℕ, Fin (n+1)
noncomputable abbrev JBChainSelfImplicationProperty (x : JBChainSelfImplication) : Prop := by
  rcases x with ⟨n,a⟩
  exact let L : CompleteDistribLattice (Fin (n+1)) := .ofMinimalAxioms (JBChainLatticeAxioms n); letI := L; (a ⇨ a) = ⊤
section JBCondensedPresentationMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a profinite space equipped with its canonical Stonean presentation -/
abbrev JBStoneanPresentation : Type _ := Profinite.{0}
noncomputable abbrev JBStoneanPresentationProperty (x : JBStoneanPresentation) : Prop := by
  let S := x
  exact Function.Surjective (Condensed.StoneanProfinite.stoneanToProfiniteEffectivePresentation S).f
/-- a continuous map between compact Hausdorff spaces, represented in a higher universe -/
abbrev JBYonedaLift : Type _ := Σ X Y : CompHaus.{0}, X ⟶ Y
noncomputable abbrev JBYonedaLiftProperty (x : JBYonedaLift) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact Condensed.ulift.preimage (Condensed.ulift.map (compHausToCondensed'.map f)) = compHausToCondensed'.map f
end JBCondensedPresentationMapsModels
section JBRationalSchemeRepresentativesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a rational map between schemes -/
abbrev JBRationalRep : Type _ := Σ X Y : Scheme.{0}, X.RationalMap Y
noncomputable abbrev JBRationalRepProperty (x : JBRationalRep) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact f.representative.toRationalMap = f
/-- a partial map of schemes -/
abbrev JBPartialRep : Type _ := Σ X Y : Scheme.{0}, X.PartialMap Y
noncomputable abbrev JBPartialRepProperty (x : JBPartialRep) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact f.toRationalMap.representative.equiv f
/-- a scheme morphism viewed on its whole domain -/
abbrev JBPartialIdentity : Type _ := Σ X Y : Scheme.{0}, X ⟶ Y
noncomputable abbrev JBPartialIdentityProperty (x : JBPartialIdentity) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact (Scheme.PartialMap.id X).compHom f = f.toPartialMap
end JBRationalSchemeRepresentativesModels
section JBRationalRestrictionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a partial map and a dense open in its domain -/
abbrev JBPartialDomain : Type _ := Σ X Y : Scheme.{0}, Σ f : X.PartialMap Y, {U : X.Opens // Dense (U : Set X) ∧ U ≤ f.domain}
noncomputable abbrev JBPartialDomainProperty (x : JBPartialDomain) : Prop := by
  rcases x with ⟨X,Y,f,U,h,k⟩
  exact (f.restrict U h k).toRationalMap = f.toRationalMap
/-- a partial map, a dense open of its domain and a point of the open -/
abbrev JBPartialStalk : Type _ := Σ X Y : Scheme.{0}, Σ f : X.PartialMap Y, Σ U : X.Opens, PLift (Dense (U : Set X)) × PLift (U ≤ f.domain) × U
noncomputable abbrev JBPartialStalkProperty (x : JBPartialStalk) : Prop := by
  rcases x with ⟨X,Y,f,U,h,k,x⟩
  exact (f.restrict U h.down k.down).fromSpecStalkOfMem x.property = f.fromSpecStalkOfMem (k.down x.property)
end JBRationalRestrictionsModels
section JBRationalGenericPointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a partial map of schemes with irreducible source -/
abbrev JBSchemeGenericPoint : Type _ := Σ X Y : Scheme.{0}, PLift (IrreducibleSpace X) × X.PartialMap Y
noncomputable abbrev JBSchemeGenericPointProperty (x : JBSchemeGenericPoint) : Prop := by
  rcases x with ⟨X,Y,h,f⟩
  exact haveI := h.down; f.toRationalMap.fromFunctionField = f.fromFunctionField
/-- a rational map with reduced source and separated target -/
abbrev JBSchemeMaximalDomain : Type _ := Σ X Y : Scheme.{0}, PLift (IsReduced X) × PLift Y.IsSeparated × X.RationalMap Y
noncomputable abbrev JBSchemeMaximalDomainProperty (x : JBSchemeMaximalDomain) : Prop := by
  rcases x with ⟨X,Y,h,k,f⟩
  exact haveI := h.down; haveI := k.down; f.toPartialMap.toRationalMap = f
/-- schemes birational over a common base -/
abbrev JBSchemeBirationalOver : Type _ := Σ X Y S : Scheme.{0}, Σ a : X ⟶ S, Σ b : Y ⟶ S, PLift (Scheme.BirationalOver a b)
noncomputable abbrev JBSchemeBirationalOverProperty (x : JBSchemeBirationalOver) : Prop := by
  rcases x with ⟨X,Y,S,a,b,h⟩
  exact h.down.partialIso.IsOver a b
end JBRationalGenericPointsModels
section JBSchemeImmersionDomainsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a dominant open immersion of schemes -/
abbrev JBDominantOpenPartial : Type _ := Σ X Y : Scheme.{0}, {f : X ⟶ Y // IsOpenImmersion f ∧ IsDominant f}
noncomputable abbrev JBDominantOpenPartialProperty (x : JBDominantOpenPartial) : Prop := by
  rcases x with ⟨X,Y,f,h,k⟩
  exact haveI := h; haveI := k; f.partialIso.source = ⊤ ∧ f.partialIso.target = f.opensRange
/-- a scheme with a dense open subscheme -/
abbrev JBSchemeDenseOpen : Type _ := Σ X : Scheme.{0}, {U : X.Opens // Dense (U : Set X)}
noncomputable abbrev JBSchemeDenseOpenProperty (x : JBSchemeDenseOpen) : Prop := by
  rcases x with ⟨X,U,h⟩
  exact (U.partialIsoOfDense h).target = U
end JBSchemeImmersionDomainsModels
section JBSchemeStalkExtensionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a relative morphism on a stalk spectrum with irreducible source scheme, injective germs and target locally of finite type -/
abbrev JBStalkExtension : Type _ := Σ X Y S : Scheme.{0}, Σ a : X ⟶ S, Σ b : Y ⟶ S, Σ x : X, PLift (IrreducibleSpace X) × PLift (LocallyOfFiniteType b) × PLift (X.IsGermInjectiveAt x) × {f : Spec (X.presheaf.stalk x) ⟶ Y // f ≫ b = X.fromSpecStalk x ≫ a}
noncomputable abbrev JBStalkExtensionProperty (x : JBStalkExtension) : Prop := by
  rcases x with ⟨X,Y,S,a,b,x,h,k,t,f,e⟩
  exact haveI := h.down; haveI := k.down; haveI := t.down; let g := Scheme.PartialMap.ofFromSpecStalk a b f e; x ∈ g.domain ∧ g.hom ≫ b = g.domain.ι ≫ a
end JBSchemeStalkExtensionsModels
section JBRationalIdentityCompositionModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a partial map with irreducible source -/
abbrev JBPartialMapCompositionIdentity : Type _ := Σ X Y : Scheme.{0}, PLift (IrreducibleSpace X) × X.PartialMap Y
noncomputable abbrev JBPartialMapCompositionIdentityProperty (x : JBPartialMapCompositionIdentity) : Prop := by
  rcases x with ⟨X,Y,h,f⟩
  exact haveI := h.down; (Scheme.PartialMap.id X).comp f = f
/-- a rational map with irreducible source -/
abbrev JBRationalMapCompositionIdentity : Type _ := Σ X Y : Scheme.{0}, PLift (IrreducibleSpace X) × X.RationalMap Y
noncomputable abbrev JBRationalMapCompositionIdentityProperty (x : JBRationalMapCompositionIdentity) : Prop := by
  rcases x with ⟨X,Y,h,f⟩
  exact haveI := h.down; (Scheme.RationalMap.id X).comp f = f
end JBRationalIdentityCompositionModels
section JBSchemeCoverReconstructionModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open cover and one of its members -/
abbrev JBSchemeCoverComparison : Type _ := Σ X : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, U.I₀
noncomputable abbrev JBSchemeCoverComparisonProperty (x : JBSchemeCoverComparison) : Prop := by
  rcases x with ⟨X,U,i⟩
  exact U.gluedCover.ι i ≫ U.fromGlued = U.f i
/-- an open cover of a scheme -/
abbrev JBSchemeGlueInjection : Type _ := Σ X : Scheme.{0}, Scheme.OpenCover.{0} X
noncomputable abbrev JBSchemeGlueInjectionProperty (x : JBSchemeGlueInjection) : Prop := by
  rcases x with ⟨X,U⟩
  exact Function.Injective U.fromGlued
/-- a gluing datum with two chart indices -/
abbrev JBSchemeGluingLift : Type _ := Σ D : Scheme.GlueData.{0}, D.J × D.J
noncomputable abbrev JBSchemeGluingLiftProperty (x : JBSchemeGluingLift) : Prop := by
  rcases x with ⟨D,i,j⟩
  exact (D.vPullbackConeIsLimit i j).lift (D.vPullbackCone i j) = 𝟙 _
end JBSchemeCoverReconstructionModels
section JBAffineSheafMorphismsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of module sheaves on an affine scheme -/
abbrev JBAffineSheafRecovery : Type _ := Σ R : CommRingCat.{0}, Σ M N : (Spec R).Modules, M ⟶ N
noncomputable abbrev JBAffineSheafRecoveryProperty (x : JBAffineSheafRecovery) : Prop := by
  rcases x with ⟨R,M,N,f⟩
  exact SpecModulesToSheafFullyFaithful.preimage (modulesSpecToSheaf.map f) = f
/-- a morphism and the comparison from the sheaf of global sections -/
abbrev JBAffineSheafTriangle : Type _ := Σ R : CommRingCat.{0}, Σ M N : (Spec R).Modules, M ⟶ N
noncomputable abbrev JBAffineSheafTriangleProperty (x : JBAffineSheafTriangle) : Prop := by
  rcases x with ⟨R,M,N,f⟩
  exact let c := Scheme.Modules.fromTildeΓNatTrans (R := R); (moduleSpecΓFunctor ⋙ tilde.functor R).map f ≫ c.app N = c.app M ≫ f
end JBAffineSheafMorphismsModels
section JBAffineFreeSheavesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a commutative ring regarded as a module over itself -/
abbrev JBAffineRankOne : Type _ := CommRingCat.{0}
noncomputable abbrev JBAffineRankOneProperty (x : JBAffineRankOne) : Prop := by
  let R := x
  exact let e := tildeSelf (R := R); e.hom ≫ e.inv = 𝟙 _
/-- a commutative ring and a basis index set -/
abbrev JBAffineFreeModule : Type _ := CommRingCat.{0} × Type
noncomputable abbrev JBAffineFreeModuleProperty (x : JBAffineFreeModule) : Prop := by
  rcases x with ⟨R,I⟩
  exact let e := tildeFinsupp (R := R) I; e.inv ≫ e.hom = 𝟙 _
/-- a module compared to the global sections of its associated sheaf -/
abbrev JBAffineUnit : Type _ := Σ R : CommRingCat.{0}, ModuleCat.{0} R
noncomputable abbrev JBAffineUnitProperty (x : JBAffineUnit) : Prop := by
  rcases x with ⟨R,M⟩
  exact let e := (tildeEquiv (R := R)).unitIso.app M; e.hom ≫ e.inv = 𝟙 M
end JBAffineFreeSheavesModels
section JBGluingOverlapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a gluing datum with two indices of its associated hypercover -/
abbrev JBChartHypercover : Type _ := Σ D : Scheme.GlueData.{0}, D.J × D.J
noncomputable abbrev JBChartHypercoverProperty (x : JBChartHypercover) : Prop := by
  rcases x with ⟨D,i,j⟩
  exact D.oneHypercover.p₁ (i₁ := i) (i₂ := j) PUnit.unit ≫ D.ι i = D.oneHypercover.p₂ (i₁ := i) (i₂ := j) PUnit.unit ≫ D.ι j
/-- a family of chart maps to another scheme agreeing on all overlaps -/
abbrev JBChartRestrictions : Type _ := Σ X Y : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, Σ f : ∀ i, U.X i ⟶ Y, PLift (∀ i j, pullback.fst (U.f i) (U.f j) ≫ f i = pullback.snd _ _ ≫ f j)
noncomputable abbrev JBChartRestrictionsProperty (x : JBChartRestrictions) : Prop := by
  rcases x with ⟨X,Y,U,f,h⟩
  exact ∀ i, U.f i ≫ U.glueMorphisms f h.down = f i
end JBGluingOverlapsModels
section JBProjectiveCoordinatesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a graded ring with a homogeneous element of positive degree -/
abbrev JBProjOpenImage : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n : ℕ, {f : R // f ∈ A (n+1)})
noncomputable abbrev JBProjOpenImageProperty (x : JBProjOpenImage) : Prop := by
  rcases x with ⟨R,A,g,n,f,h⟩
  exact letI := g; (Proj.awayι A f h (Nat.succ_pos n)).opensRange = Proj.basicOpen A f
/-- a homogeneous element determining an affine chart on the projective spectrum -/
abbrev JBProjOpenSpec : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n : ℕ, {f : R // f ∈ A (n+1)})
noncomputable abbrev JBProjOpenSpecProperty (x : JBProjOpenSpec) : Prop := by
  rcases x with ⟨R,A,g,n,f,h⟩
  exact letI := g; (Proj.basicOpenIsoSpec A f h (Nat.succ_pos n)).inv ≫ Proj.basicOpenToSpec A f = 𝟙 _
/-- a homogeneous element and its degree zero localization -/
abbrev JBProjOpenAway : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, GradedRing A × (Σ n : ℕ, {f : R // f ∈ A (n+1)})
noncomputable abbrev JBProjOpenAwayProperty (x : JBProjOpenAway) : Prop := by
  rcases x with ⟨R,A,g,n,f,h⟩
  exact letI := g; Proj.awayToSection A f ≫ (Proj.basicOpenIsoAway A f h (Nat.succ_pos n)).inv = 𝟙 _
end JBProjectiveCoordinatesModels
/-- Rational continued fraction coefficient pair. -/
noncomputable abbrev RationalPairCoefficients : Type :=
  GenContFract.Pair ℚ
/-- Real continued fraction coefficient pair. -/
noncomputable abbrev RealPairCoefficients : Type :=
  GenContFract.Pair ℝ
/-- Generalized continued fraction over the rationals. -/
noncomputable abbrev RationalPartialExpansion : Type :=
  GenContFract ℚ
/-- Generalized continued fraction over the reals. -/
noncomputable abbrev RealPartialExpansion : Type :=
  GenContFract ℝ
/-- Integer-rational pair. -/
noncomputable abbrev RationalFloorData : Type :=
  GenContFract.IntFractPair ℚ
noncomputable abbrev RationalToRealPair (x : RationalPairCoefficients) : RealPairCoefficients := letI : Coe ℚ ℝ := ⟨fun q => (q : ℝ)⟩; GenContFract.Pair.coeFn x
noncomputable abbrev RationalMapRealPair (x : RationalPairCoefficients) : RealPairCoefficients := GenContFract.Pair.map (fun q : ℚ => (q : ℝ)) x
noncomputable abbrev RationalToRealExpansion (x : RationalPartialExpansion) : RealPartialExpansion := letI : Coe ℚ ℝ := ⟨fun q => (q : ℝ)⟩; GenContFract.coeFn x
noncomputable abbrev RationalMapRealExpansion (x : RationalPartialExpansion) : RealPartialExpansion := ⟨x.h, x.s.map (GenContFract.Pair.map (fun q : ℚ => (q : ℝ)))⟩
noncomputable abbrev RationalToRealFloor (x : RationalFloorData) : IntegerFractionData := letI : Coe ℚ ℝ := ⟨fun q => (q : ℝ)⟩; GenContFract.IntFractPair.coeFn x
noncomputable abbrev RationalMapRealFloor (x : RationalFloorData) : IntegerFractionData := GenContFract.IntFractPair.mapFr (fun q : ℚ => (q : ℝ)) x
section
open CategoryTheory CategoryTheory.Limits TensorProduct
/-- Commutative algebras S, A over a common ring R, with S as the new base. -/
structure UnderExtensionContext (R : Type) [CommRing R] where
  S : CommRingCat.{0}
  [algebra : Algebra (CommRingCat.of R) S]
  A : Under (CommRingCat.of R)
/-- Base change datum for commutative rings. -/
noncomputable abbrev UnderExtension (R : Type) [CommRing R] : Type 1 :=
  UnderExtensionContext R
/-- Object under the new scalar ring. -/
noncomputable abbrev UnderExtensionResult (R : Type) [CommRing R] : Type 1 :=
  Σ d : UnderExtensionContext R, Under d.S
/-- Isomorphism under the new scalar ring. -/
noncomputable abbrev UnderExtensionComparison (R : Type) [CommRing R] : Type 1 :=
  Σ d : UnderExtensionContext R, Σ U V : Under d.S, U ≅ V
noncomputable abbrev UnderExtensionTensor {R : Type} [CommRing R] (x : UnderExtension R) : UnderExtensionResult R := letI := x.algebra; ⟨x,(CommRingCat.tensorProd (CommRingCat.of R) x.S).obj x.A⟩
noncomputable abbrev UnderExtensionExplicit {R : Type} [CommRing R] (x : UnderExtension R) : UnderExtensionResult R := letI := x.algebra; letI : Algebra (CommRingCat.of R) (↥x.A.right) := RingHom.toAlgebra x.A.hom.hom; ⟨x,CommRingCat.mkUnder x.S (x.S ⊗[CommRingCat.of R] x.A)⟩
noncomputable abbrev UnderExtensionPushout {R : Type} [CommRing R] (x : UnderExtension R) : UnderExtensionResult R := letI := x.algebra; ⟨x,(Under.pushout (CommRingCat.ofHom (algebraMap (CommRingCat.of R) x.S))).obj x.A⟩
noncomputable abbrev UnderExtensionIso {R : Type} [CommRing R] (x : UnderExtension R) : UnderExtensionComparison R := letI := x.algebra; ⟨x,_,_,CommRingCat.tensorProdObjIsoPushoutObj x.S x.A⟩
noncomputable abbrev UnderExtensionSource {R : Type} [CommRing R] (x : UnderExtensionComparison R) : UnderExtensionResult R := ⟨x.1,x.2.1⟩
noncomputable abbrev UnderExtensionTarget {R : Type} [CommRing R] (x : UnderExtensionComparison R) : UnderExtensionResult R := ⟨x.1,x.2.2.1⟩
end
section
open CategoryTheory CategoryTheory.Limits TensorProduct
/-- Ordered pair of commutative rings. -/
noncomputable abbrev CommRingProductDatum : Type 1 :=
  CommRingCat.{0} × CommRingCat.{0}
noncomputable abbrev CommRingBinaryCoproduct (x : CommRingProductDatum) : LZCommRingCatOf := (CommRingCat.coproductCocone x.1 x.2).pt
noncomputable abbrev CommRingBinaryIntegerPushout (x : CommRingProductDatum) : LZCommRingCatOf := (CommRingCat.pushoutCocone ℤ x.1 x.2).pt
noncomputable abbrev CommRingBinaryUniversal (x : CommRingProductDatum) : LZCommRingCatOf := (CommRingCat.coproductColimitCocone x.1 x.2).cocone.pt
noncomputable abbrev CommRingBinaryTensor (x : CommRingProductDatum) : LZCommRingCatOf := CommRingCat.of (↥x.1 ⊗[ℤ] ↥x.2)
noncomputable abbrev CommRingBinaryFan (x : CommRingProductDatum) : LZCommRingCatOf := (CommRingCat.prodFan x.1 x.2).pt
noncomputable abbrev CommRingBinaryCartesian (x : CommRingProductDatum) : LZCommRingCatOf := CommRingCat.of (↥x.1 × ↥x.2)
end
section
open CategoryTheory CategoryTheory.Limits
/-- Cospan of commutative rings. -/
noncomputable abbrev CommRingPullbackPair : Type 1 :=
  Σ A B C : CommRingCat.{0}, Quiver.Hom A C × Quiver.Hom B C
/-- Parallel pair of commutative ring maps. -/
noncomputable abbrev CommRingParallelMaps : Type 1 :=
  Σ A B : CommRingCat.{0}, Quiver.Hom A B × Quiver.Hom A B
noncomputable abbrev RingPullbackParallel (x : CommRingPullbackPair) : CommRingParallelMaps := ⟨CommRingCat.of (↥x.1 × ↥x.2.1),x.2.2.1,CommRingCat.ofHom (x.2.2.2.1.hom.comp (RingHom.fst x.1 x.2.1)),CommRingCat.ofHom (x.2.2.2.2.hom.comp (RingHom.snd x.1 x.2.1))⟩
noncomputable abbrev RingEqualizerPoint (x : CommRingParallelMaps) : LZCommRingCatOf := (CommRingCat.equalizerFork x.2.2.1 x.2.2.2).pt
noncomputable abbrev RingPullbackPoint (x : CommRingPullbackPair) : LZCommRingCatOf := (CommRingCat.pullbackCone x.2.2.2.1 x.2.2.2.2).pt
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked diagram of monoids. -/
noncomputable abbrev MonDiagramSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : MonDiagramData X, Σ j : X, ↥(F.obj j)
/-- Formal expression over a cocone of monoids. -/
noncomputable abbrev MonDiagramCoconeTerm (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : MonDiagramData X, Cocone F × MonCat.Colimits.Prequotient F
/-- Element at a cocone vertex of monoids. -/
noncomputable abbrev MonDiagramVertexElement (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : MonDiagramData X, Σ s : Cocone F, ↥s.pt
noncomputable abbrev MonDiagramByFunction {X : Type} [SmallCategory X] (x : MonDiagramSection X) : MonDiagramPoint X := ⟨x.1,MonCat.Colimits.coconeFun x.1 x.2.1 x.2.2⟩
noncomputable abbrev MonDiagramByHom {X : Type} [SmallCategory X] (x : MonDiagramSection X) : MonDiagramPoint X := ⟨x.1,(MonCat.Colimits.coconeMorphism x.1 x.2.1) x.2.2⟩
noncomputable abbrev MonDiagramByLeg {X : Type} [SmallCategory X] (x : MonDiagramSection X) : MonDiagramPoint X := ⟨x.1,((MonCat.Colimits.colimitCocone x.1).ι.app x.2.1) x.2.2⟩
noncomputable abbrev MonDiagramLift {X : Type} [SmallCategory X] (x : MonDiagramCoconeTerm X) : MonDiagramVertexElement X := ⟨x.1,x.2.1,MonCat.Colimits.descFunLift x.1 x.2.1 x.2.2⟩
noncomputable abbrev MonDiagramFactor {X : Type} [SmallCategory X] (x : MonDiagramCoconeTerm X) : MonDiagramVertexElement X := ⟨x.1,x.2.1,MonCat.Colimits.descFun x.1 x.2.1 (show ↥(MonCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
noncomputable abbrev MonDiagramDesc {X : Type} [SmallCategory X] (x : MonDiagramCoconeTerm X) : MonDiagramVertexElement X := ⟨x.1,x.2.1,(MonCat.Colimits.descMorphism x.1 x.2.1) (show ↥(MonCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
noncomputable abbrev MonDiagramUniversal {X : Type} [SmallCategory X] (x : MonDiagramCoconeTerm X) : MonDiagramVertexElement X := ⟨x.1,x.2.1,((MonCat.Colimits.colimitIsColimit x.1).desc x.2.1) (show ↥(MonCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked diagram of rings. -/
noncomputable abbrev RingDiagramSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : RingDiagramData X, Σ j : X, ↥(F.obj j)
/-- Formal expression over a cocone of rings. -/
noncomputable abbrev RingDiagramCoconeTerm (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : RingDiagramData X, Cocone F × RingCat.Colimits.Prequotient F
/-- Element at a cocone vertex of rings. -/
noncomputable abbrev RingDiagramVertexElement (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : RingDiagramData X, Σ s : Cocone F, ↥s.pt
noncomputable abbrev RingDiagramByFunction {X : Type} [SmallCategory X] (x : RingDiagramSection X) : RingDiagramPoint X := ⟨x.1,RingCat.Colimits.coconeFun x.1 x.2.1 x.2.2⟩
noncomputable abbrev RingDiagramByHom {X : Type} [SmallCategory X] (x : RingDiagramSection X) : RingDiagramPoint X := ⟨x.1,(RingCat.Colimits.coconeMorphism x.1 x.2.1) x.2.2⟩
noncomputable abbrev RingDiagramByLeg {X : Type} [SmallCategory X] (x : RingDiagramSection X) : RingDiagramPoint X := ⟨x.1,((RingCat.Colimits.colimitCocone x.1).ι.app x.2.1) x.2.2⟩
noncomputable abbrev RingDiagramLift {X : Type} [SmallCategory X] (x : RingDiagramCoconeTerm X) : RingDiagramVertexElement X := ⟨x.1,x.2.1,RingCat.Colimits.descFunLift x.1 x.2.1 x.2.2⟩
noncomputable abbrev RingDiagramFactor {X : Type} [SmallCategory X] (x : RingDiagramCoconeTerm X) : RingDiagramVertexElement X := ⟨x.1,x.2.1,RingCat.Colimits.descFun x.1 x.2.1 (show ↥(RingCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
noncomputable abbrev RingDiagramDesc {X : Type} [SmallCategory X] (x : RingDiagramCoconeTerm X) : RingDiagramVertexElement X := ⟨x.1,x.2.1,(RingCat.Colimits.descMorphism x.1 x.2.1) (show ↥(RingCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
noncomputable abbrev RingDiagramUniversal {X : Type} [SmallCategory X] (x : RingDiagramCoconeTerm X) : RingDiagramVertexElement X := ⟨x.1,x.2.1,((RingCat.Colimits.colimitIsColimit x.1).desc x.2.1) (show ↥(RingCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked diagram of commutative rings. -/
noncomputable abbrev CommRingDiagramSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : CommRingDiagramData X, Σ j : X, ↥(F.obj j)
/-- Formal expression over a cocone of commutative rings. -/
noncomputable abbrev CommRingDiagramCoconeTerm (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : CommRingDiagramData X, Cocone F × CommRingCat.Colimits.Prequotient F
/-- Element at a cocone vertex of commutative rings. -/
noncomputable abbrev CommRingDiagramVertexElement (X : Type) [SmallCategory X] : Type 1 :=
  Σ F : CommRingDiagramData X, Σ s : Cocone F, ↥s.pt
noncomputable abbrev CommRingDiagramByFunction {X : Type} [SmallCategory X] (x : CommRingDiagramSection X) : CommRingDiagramPoint X := ⟨x.1,CommRingCat.Colimits.coconeFun x.1 x.2.1 x.2.2⟩
noncomputable abbrev CommRingDiagramByHom {X : Type} [SmallCategory X] (x : CommRingDiagramSection X) : CommRingDiagramPoint X := ⟨x.1,(CommRingCat.Colimits.coconeMorphism x.1 x.2.1) x.2.2⟩
noncomputable abbrev CommRingDiagramByLeg {X : Type} [SmallCategory X] (x : CommRingDiagramSection X) : CommRingDiagramPoint X := ⟨x.1,((CommRingCat.Colimits.colimitCocone x.1).ι.app x.2.1) x.2.2⟩
noncomputable abbrev CommRingDiagramLift {X : Type} [SmallCategory X] (x : CommRingDiagramCoconeTerm X) : CommRingDiagramVertexElement X := ⟨x.1,x.2.1,CommRingCat.Colimits.descFunLift x.1 x.2.1 x.2.2⟩
noncomputable abbrev CommRingDiagramFactor {X : Type} [SmallCategory X] (x : CommRingDiagramCoconeTerm X) : CommRingDiagramVertexElement X := ⟨x.1,x.2.1,CommRingCat.Colimits.descFun x.1 x.2.1 (show ↥(CommRingCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
noncomputable abbrev CommRingDiagramDesc {X : Type} [SmallCategory X] (x : CommRingDiagramCoconeTerm X) : CommRingDiagramVertexElement X := ⟨x.1,x.2.1,(CommRingCat.Colimits.descMorphism x.1 x.2.1) (show ↥(CommRingCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
noncomputable abbrev CommRingDiagramUniversal {X : Type} [SmallCategory X] (x : CommRingDiagramCoconeTerm X) : CommRingDiagramVertexElement X := ⟨x.1,x.2.1,((CommRingCat.Colimits.colimitIsColimit x.1).desc x.2.1) (show ↥(CommRingCat.Colimits.colimit x.1) from Quot.mk Setoid.r x.2.2)⟩
end
/-- Parallel pair of group homomorphisms. -/
noncomputable abbrev GrpCatParallelConversions : Type 1 :=
  Σ A B : GrpCat.{0}, Quiver.Hom A B × Quiver.Hom A B
/-- Parallel pair of additive group homomorphisms. -/
noncomputable abbrev AddGrpCatParallelConversions : Type 1 :=
  Σ A B : AddGrpCat.{0}, Quiver.Hom A B × Quiver.Hom A B
noncomputable abbrev GrpCatParallelConversionsToAdditive (x : GrpCatParallelConversions) : AddGrpCatParallelConversions := let F := GrpCat.toAddGrp.{0}; ⟨F.obj x.1,F.obj x.2.1,F.map x.2.2.1,F.map x.2.2.2⟩
noncomputable abbrev AddGrpCatParallelConversionsToMultiplicative (x : AddGrpCatParallelConversions) : GrpCatParallelConversions := let F := AddGrpCat.toGrp.{0}; ⟨F.obj x.1,F.obj x.2.1,F.map x.2.2.1,F.map x.2.2.2⟩
/-- Parallel pair of commutative group homomorphisms. -/
noncomputable abbrev CommGrpCatParallelConversions : Type 1 :=
  Σ A B : CommGrpCat.{0}, Quiver.Hom A B × Quiver.Hom A B
/-- Parallel pair of additive commutative group homomorphisms. -/
noncomputable abbrev AddCommGrpCatParallelConversions : Type 1 :=
  Σ A B : AddCommGrpCat.{0}, Quiver.Hom A B × Quiver.Hom A B
noncomputable abbrev CommGrpCatParallelConversionsToAdditive (x : CommGrpCatParallelConversions) : AddCommGrpCatParallelConversions := let F := CommGrpCat.toAddCommGrp.{0}; ⟨F.obj x.1,F.obj x.2.1,F.map x.2.2.1,F.map x.2.2.2⟩
noncomputable abbrev AddCommGrpCatParallelConversionsToMultiplicative (x : AddCommGrpCatParallelConversions) : CommGrpCatParallelConversions := let F := AddCommGrpCat.toCommGrp.{0}; ⟨F.obj x.1,F.obj x.2.1,F.map x.2.2.1,F.map x.2.2.2⟩
section
open CategoryTheory CategoryTheory.Limits
/-- Ordered pair of abelian groups. -/
noncomputable abbrev BinaryAbelianDatum : Type 1 :=
  AddCommGrpCat.{0} × AddCommGrpCat.{0}
/-- Isomorphism of abelian group objects. -/
noncomputable abbrev BinaryAbelianIso : Type 1 :=
  Σ G H : AddCommGrpCat.{0}, G ≅ H
noncomputable abbrev BinaryAbelianCompare (x : BinaryAbelianDatum) : BinaryAbelianIso := ⟨_,_,AddCommGrpCat.biprodIsoProd x.1 x.2⟩
noncomputable abbrev BinaryAbelianSource (x : BinaryAbelianIso) : LZAddCommGrpCatOf := x.1
noncomputable abbrev BinaryAbelianTarget (x : BinaryAbelianIso) : LZAddCommGrpCatOf := x.2.1
noncomputable abbrev BinaryAbelianBiproduct (x : BinaryAbelianDatum) : LZAddCommGrpCatOf := x.1 ⊞ x.2
noncomputable abbrev BinaryAbelianProduct (x : BinaryAbelianDatum) : LZAddCommGrpCatOf := (AddCommGrpCat.binaryProductLimitCone x.1 x.2).cone.pt
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked system of abelian groups indexed. -/
noncomputable abbrev AbelianProductAtIndex (I : Type) [Finite I] : Type 1 :=
  (I → AddCommGrpCat.{0}) × I
/-- Map from an abelian product to a factor indexed. -/
noncomputable abbrev AbelianProductMap (I : Type) [Finite I] : Type 1 :=
  Σ f : I → AddCommGrpCat.{0}, Σ j : I, Quiver.Hom (AddCommGrpCat.of (∀ i, ↥(f i))) (f j)
noncomputable abbrev AbelianProductByBiproduct {I : Type} [Finite I] (x : AbelianProductAtIndex I) : AbelianProductMap I := ⟨x.1,x.2,(AddCommGrpCat.biproductIsoPi x.1).inv ≫ biproduct.π x.1 x.2⟩
noncomputable abbrev AbelianProductByCoordinate {I : Type} [Finite I] (x : AbelianProductAtIndex I) : AbelianProductMap I := ⟨x.1,x.2,AddCommGrpCat.ofHom (Pi.evalAddMonoidHom (fun i => ↥(x.1 i)) x.2)⟩
noncomputable abbrev AbelianProductByCone {I : Type} [Finite I] (x : AbelianProductAtIndex I) : AbelianProductMap I := ⟨x.1,x.2,(AddCommGrpCat.HasLimit.productLimitCone x.1).cone.π.app ⟨x.2⟩⟩
end
section JBLocalConstantFibersModels
open CategoryTheory CategoryTheory.Limits
/-- a locally constant natural valued function on a compact Hausdorff space -/
abbrev JBLocalFiberDecomposition : Type _ := Σ S : CompHaus.{0}, LocallyConstant S ℕ
noncomputable abbrev JBLocalFiberDecompositionProperty (x : JBLocalFiberDecomposition) : Prop := by
  rcases x with ⟨S,f⟩
  exact let e := CompHausLike.LocallyConstant.sigmaIso (Q := S) f; e.inv ≫ e.hom = 𝟙 S
/-- a condensed set, a locally constant assignment of points and a chosen fiber -/
abbrev JBLocalFiberRestriction : Type _ := Σ Y : CondensedSet.{0}, Σ S : CompHaus.{0}, Σ f : LocallyConstant S (Y.obj.obj ⟨CompHaus.of PUnit⟩), Function.Fiber f
noncomputable abbrev JBLocalFiberRestrictionProperty (x : JBLocalFiberRestriction) : Prop := by
  rcases x with ⟨Y,S,f,a⟩
  exact Y.obj.map (CompHausLike.LocallyConstant.sigmaIncl (Q := S) f a).op (CompHausLike.LocallyConstant.counitAppApp S Y.obj f) = CompHausLike.LocallyConstant.counitAppAppImage (S := S) (Y := Y.obj) f a
/-- a selected fiber in a clopen decomposition of a compact Hausdorff space -/
abbrev JBLocalFiberInclusion : Type _ := Σ S : CompHaus.{0}, Σ f : LocallyConstant S ℕ, Function.Fiber f
noncomputable abbrev JBLocalFiberInclusionProperty (x : JBLocalFiberInclusion) : Prop := by
  rcases x with ⟨S,f,a⟩
  exact Function.Injective (CompHausLike.LocallyConstant.sigmaIncl (Q := S) f a : CompHausLike.LocallyConstant.fiber (Q := S) f a ⟶ S)
end JBLocalConstantFibersModels
section JBLocalConstantPullbacksModels
open CategoryTheory CategoryTheory.Limits
/-- a locally constant assignment of points, a continuous map and a selected fiber of the pullback -/
abbrev JBFiberComap : Type _ := Σ Y : CondensedSet.{0}, Σ S T : CompHaus.{0}, Σ f : LocallyConstant S (Y.obj.obj ⟨CompHaus.of PUnit⟩), Σ g : T ⟶ S, Function.Fiber (f.comap g.hom.hom)
noncomputable abbrev JBFiberComapProperty (x : JBFiberComap) : Prop := by
  rcases x with ⟨Y,S,T,f,g,a⟩
  exact g.op ≫ (CompHausLike.LocallyConstant.sigmaIncl (Q := T) (f.comap g.hom.hom) a).op = (CompHausLike.LocallyConstant.sigmaIncl (Q := S) f (Function.Fiber.mk f (g a.preimage))).op ≫ (CompHausLike.LocallyConstant.componentHom (S := S) (Y := Y.obj) f g a).op
/-- a condensed set and a map of compact Hausdorff spaces -/
abbrev JBFiberCounit : Type _ := Σ _Y : CondensedSet.{0}, Σ S T : CompHaus.{0}, T ⟶ S
noncomputable abbrev JBFiberCounitProperty (x : JBFiberCounit) : Prop := by
  rcases x with ⟨Y,S,T,g⟩
  exact let c := CompHausLike.LocallyConstant.counitApp Y.obj; (CompHausLike.LocallyConstant.functorToPresheaves.{0,1} (P := fun _ => True) |>.obj (Y.obj.obj ⟨CompHaus.of PUnit⟩)).map g.op ≫ c.app ⟨T⟩ = c.app ⟨S⟩ ≫ Y.obj.map g.op
end JBLocalConstantPullbacksModels
section JBCondensedKanRestrictionsModels
open CategoryTheory CategoryTheory.Limits
/-- a set whose locally constant presheaf is extended from finite sets -/
abbrev JBKanRestriction : Type _ := Type 1
noncomputable abbrev JBKanRestrictionProperty (x : JBKanRestriction) : Prop := by
  let S := x
  exact Nonempty (Condensed.lanSheafProfinite S ≅ (Condensed.ProfiniteCompHaus.equivalence (Type 1)).inverse.obj (Condensed.lanCondensedSet S))
/-- a set defining the extension to light profinite spaces -/
abbrev JBKanEqualizer : Type _ := Type
noncomputable abbrev JBKanEqualizerProperty (x : JBKanEqualizer) : Prop := by
  let S := x
  exact CategoryTheory.regularTopology.EqualizerCondition (LightCondensed.lanLightCondSet S).obj
end JBCondensedKanRestrictionsModels
section JBLocalModuleSectionsModels
open CategoryTheory CategoryTheory.Limits
/-- a linear map and a continuous map of compact Hausdorff spaces -/
abbrev JBLocalModuleMap : Type _ := Σ X Y : ModuleCat.{1} (ULift.{1} ℤ), Σ S T : CompHaus.{0}, (X ⟶ Y) × (S ⟶ T)
noncomputable abbrev JBLocalModuleMapProperty (x : JBLocalModuleMap) : Prop := by
  rcases x with ⟨X,Y,S,T,f,g⟩
  exact let F := CompHausLike.LocallyConstantModule.functorToPresheaves.{1,0} (ULift.{1} ℤ) (P := fun _ => True); (F.obj X).map g.op ≫ (F.map f).app ⟨S⟩ = (F.map f).app ⟨T⟩ ≫ (F.obj Y).map g.op
/-- a composable pair of linear maps viewed on locally constant sheaves -/
abbrev JBLocalModuleSheaf : Type _ := Σ X Y Z : ModuleCat.{1} (ULift.{1} ℤ), (X ⟶ Y) × (Y ⟶ Z)
noncomputable abbrev JBLocalModuleSheafProperty (x : JBLocalModuleSheaf) : Prop := by
  rcases x with ⟨X,Y,Z,f,g⟩
  exact let F := CompHausLike.LocallyConstantModule.functor.{1,0} (ULift.{1} ℤ) (P := fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp); F.map (f ≫ g) = F.map f ≫ F.map g
end JBLocalModuleSectionsModels
section JBSolidModuleTestsModels
open CategoryTheory CategoryTheory.Limits
/-- a condensed abelian group and a profinite test space -/
abbrev JBSolidModuleTest : Type _ := CondensedMod.{0} (ULift.{1} ℤ) × Profinite.{0}
noncomputable abbrev JBSolidModuleTestProperty (x : JBSolidModuleTest) : Prop := by
  rcases x with ⟨A,S⟩
  exact CondensedMod.IsSolid (ULift.{1} ℤ) A → Function.Bijective ((yoneda.obj A).map ((Condensed.profiniteSolidification (ULift.{1} ℤ)).app S).op)
/-- a profinite test space for the right Kan extension of free condensed modules on finite sets -/
abbrev JBSolidPointwise : Type _ := Profinite.{0}
noncomputable abbrev JBSolidPointwiseProperty (x : JBSolidPointwise) : Prop := by
  let S := x
  exact let e := Functor.RightExtension.mk _ (Condensed.profiniteSolidCounit (ULift.{1} ℤ)); let c := e.coneAt S; (Condensed.profiniteSolidIsPointwiseRightKanExtension (ULift.{1} ℤ) S).lift c = 𝟙 c.pt
end JBSolidModuleTestsModels
section JBUnderlyingSheafConditionsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of sets on Stonean spaces -/
abbrev JBForgetStonean : Type _ := Sheaf (coherentTopology Stonean.{0}) (Type 1)
noncomputable abbrev JBForgetStoneanProperty (x : JBForgetStonean) : Prop := by
  let S := x
  exact Condensed.ofSheafForgetStonean S.obj = Condensed.ofSheafStonean S.obj
/-- a sheaf of sets on profinite spaces -/
abbrev JBForgetProfinite : Type _ := Sheaf (coherentTopology Profinite.{0}) (Type 1)
noncomputable abbrev JBForgetProfiniteProperty (x : JBForgetProfinite) : Prop := by
  let S := x
  exact Condensed.ofSheafForgetProfinite S.obj (Condensed.equalizerCondition_profinite ((sheafCompose _ (forget (Type 1))).obj S)) = Condensed.ofSheafProfinite S.obj (Condensed.equalizerCondition_profinite S)
/-- a sheaf of sets on compact Hausdorff spaces -/
abbrev JBForgetCompact : Type _ := CondensedSet.{0}
noncomputable abbrev JBForgetCompactProperty (x : JBForgetCompact) : Prop := by
  let S := x
  exact Condensed.ofSheafForgetCompHaus S.obj (Condensed.equalizerCondition ((sheafCompose _ (forget (Type 1))).obj S)) = S
/-- a sheaf of sets on light profinite spaces -/
abbrev JBForgetLight : Type _ := LightCondSet.{0}
noncomputable abbrev JBForgetLightProperty (x : JBForgetLight) : Prop := by
  let S := x
  exact LightCondensed.ofSheafForgetLightProfinite S.obj (LightCondensed.equalizerCondition ((sheafCompose (coherentTopology LightProfinite.{0}) (forget (Type 0))).obj S)) = S
end JBUnderlyingSheafConditionsModels
section JBLightSiteFreeModulesModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a light condensed set represented on the small site -/
abbrev JBSmallFreeComparison : Type _ := LightCondSet.{0}
noncomputable abbrev JBSmallFreeComparisonProperty (x : JBSmallFreeComparison) : Prop := by
  let S := x
  exact let e := (LightCondensed.equivSmallFreeIso ℤ).app ((LightCondensed.equivSmall (Type 0)).functor.obj S); e.hom ≫ e.inv = 𝟙 _
/-- a light condensed set regarded on the small site before sheafification -/
abbrev JBSmallSheafComparison : Type _ := LightCondSet.{0}
noncomputable abbrev JBSmallSheafComparisonProperty (x : JBSmallSheafComparison) : Prop := by
  let S := x
  exact let e := (LightCondensed.equivSmallSheafificationIso (C := Type 0)).app ((LightCondensed.equivSmall (Type 0)).functor.obj S).obj; e.inv ≫ e.hom = 𝟙 _
end JBLightSiteFreeModulesModels
section JBPartialSchemeCompositionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a partial isomorphism of schemes and two structure maps to a base -/
abbrev JBSchemePartialInverse : Type _ := Σ X Y S : Scheme.{0}, X.PartialIso Y × (X ⟶ S) × (Y ⟶ S)
noncomputable abbrev JBSchemePartialInverseProperty (x : JBSchemePartialInverse) : Prop := by
  rcases x with ⟨X,Y,S,f,a,b⟩
  exact f.IsOver a b → f.symm.IsOver b a
/-- two partial isomorphisms of schemes with three maps to a common base -/
abbrev JBSchemePartialTrans : Type _ := Σ X Y Z S : Scheme.{0}, X.PartialIso Y × Y.PartialIso Z × (X ⟶ S) × (Y ⟶ S) × (Z ⟶ S)
noncomputable abbrev JBSchemePartialTransProperty (x : JBSchemePartialTrans) : Prop := by
  rcases x with ⟨X,Y,Z,S,f,g,a,b,c⟩
  exact f.IsOver a b → g.IsOver b c → (f.trans g).IsOver a c
/-- two partial isomorphisms with matching intermediate opens and maps to the base -/
abbrev JBSchemePartialAligned : Type _ := Σ X Y Z S : Scheme.{0}, Σ f : X.PartialIso Y, Σ g : Y.PartialIso Z, PLift (f.target = g.source) × (X ⟶ S) × (Y ⟶ S) × (Z ⟶ S)
noncomputable abbrev JBSchemePartialAlignedProperty (x : JBSchemePartialAligned) : Prop := by
  rcases x with ⟨X,Y,Z,S,f,g,e,a,b,c⟩
  exact f.IsOver a b → g.IsOver b c → (f.trans' g e.down).IsOver a c
end JBPartialSchemeCompositionsModels
section JBPartialSchemeIdentitiesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an isomorphism of schemes and a structure map on its target -/
abbrev JBSchemeIsoOver : Type _ := Σ X Y S : Scheme.{0}, (X ≅ Y) × (Y ⟶ S)
noncomputable abbrev JBSchemeIsoOverProperty (x : JBSchemeIsoOver) : Prop := by
  rcases x with ⟨X,Y,S,e,b⟩
  exact (Scheme.PartialIso.ofIso e).IsOver (e.hom ≫ b) b
/-- a scheme over a base and its identity partial isomorphism -/
abbrev JBSchemeIdentityOver : Type _ := Σ X S : Scheme.{0}, X ⟶ S
noncomputable abbrev JBSchemeIdentityOverProperty (x : JBSchemeIdentityOver) : Prop := by
  rcases x with ⟨X,S,a⟩
  exact (Scheme.PartialIso.refl X).IsOver a a
/-- birational schemes with their chosen partial isomorphism -/
abbrev JBSchemeInverseTwice : Type _ := Σ X Y : Scheme.{0}, PLift (Scheme.Birational X Y)
noncomputable abbrev JBSchemeInverseTwiceProperty (x : JBSchemeInverseTwice) : Prop := by
  rcases x with ⟨X,Y,h⟩
  exact h.down.partialIso.symm.symm.toRationalMap = h.down.partialIso.toRationalMap
end JBPartialSchemeIdentitiesModels
section JBDenseSchemeRestrictionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a partial isomorphism with two maps to a base and a dense open in its source -/
abbrev JBSchemeDenseSource : Type _ := Σ X Y S : Scheme.{0}, Σ f : X.PartialIso Y, (X ⟶ S) × (Y ⟶ S) × {U : X.Opens // Dense (U : Set X) ∧ U ≤ f.source}
noncomputable abbrev JBSchemeDenseSourceProperty (x : JBSchemeDenseSource) : Prop := by
  rcases x with ⟨X,Y,S,f,a,b,U,h,k⟩
  exact f.IsOver a b → (f.restrictSource U h k).IsOver a b
/-- a partial isomorphism with two maps to a base and a dense open in its target -/
abbrev JBSchemeDenseTarget : Type _ := Σ X Y S : Scheme.{0}, Σ f : X.PartialIso Y, (X ⟶ S) × (Y ⟶ S) × {U : Y.Opens // Dense (U : Set Y) ∧ U ≤ f.target}
noncomputable abbrev JBSchemeDenseTargetProperty (x : JBSchemeDenseTarget) : Prop := by
  rcases x with ⟨X,Y,S,f,a,b,U,h,k⟩
  exact f.IsOver a b → (f.restrictTarget U h k).IsOver a b
end JBDenseSchemeRestrictionsModels
section JBSchemeCoverTestsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism property, a morphism and an open cover of its source -/
abbrev JBZariskiSource : Type _ := Σ X Y : Scheme.{0}, MorphismProperty Scheme.{0} × (X ⟶ Y) × Scheme.OpenCover.{0} X
noncomputable abbrev JBZariskiSourceProperty (x : JBZariskiSource) : Prop := by
  rcases x with ⟨X,Y,P,f,U⟩
  exact IsZariskiLocalAtSource P → (P f ↔ ∀ i, P (U.f i ≫ f))
/-- a scheme morphism property, a morphism and an open cover of its target -/
abbrev JBZariskiTarget : Type _ := Σ X Y : Scheme.{0}, MorphismProperty Scheme.{0} × (X ⟶ Y) × Scheme.OpenCover.{0} Y
noncomputable abbrev JBZariskiTargetProperty (x : JBZariskiTarget) : Prop := by
  rcases x with ⟨X,Y,P,f,U⟩
  exact IsZariskiLocalAtTarget P → (P f ↔ ∀ i, P (U.pullbackHom f i))
end JBSchemeCoverTestsModels
section JBSchemePointTestsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open cover of a scheme -/
abbrev JBGermCover : Type _ := Σ X : Scheme.{0}, Scheme.OpenCover.{0} X
noncomputable abbrev JBGermCoverProperty (x : JBGermCover) : Prop := by
  rcases x with ⟨X,U⟩
  exact (∀ i, (U.X i).IsGermInjective) → X.IsGermInjective
/-- two scheme morphisms to a base, a morphism property and one point on each source -/
abbrev JBJointSurjective : Type _ := Σ X Y S : Scheme.{0}, MorphismProperty Scheme.{0} × (X ⟶ S) × (Y ⟶ S) × X × Y
noncomputable abbrev JBJointSurjectiveProperty (x : JBJointSurjective) : Prop := by
  rcases x with ⟨X,Y,S,P,f,g,x,y⟩
  exact Scheme.IsJointlySurjectivePreserving P → P f → f x = g y → ∃ z : ↑(pullback f g), pullback.snd f g z = y
end JBSchemePointTestsModels
section JBLocalizingModuleSheavesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- isomorphic sheaves of modules on an affine scheme -/
abbrev JBLocalizingIso : Type _ := Σ R : CommRingCat.{0}, Σ M N : TopCat.Sheaf (ModuleCat.{0} R) (Spec R), M ≅ N
noncomputable abbrev JBLocalizingIsoProperty (x : JBLocalizingIso) : Prop := by
  rcases x with ⟨R,M,N,e⟩
  exact IsLocalizing M ↔ IsLocalizing N
/-- a module over a commutative ring and its associated sheaf -/
abbrev JBLocalizingTilde : Type _ := Σ R : CommRingCat.{0}, ModuleCat.{0} R
noncomputable abbrev JBLocalizingTildeProperty (x : JBLocalizingTilde) : Prop := by
  rcases x with ⟨R,M⟩
  exact IsLocalizing (modulesSpecToSheaf.obj (tilde M))
end JBLocalizingModuleSheavesModels
section JBGluedPointComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two points in possibly different charts of a scheme gluing -/
abbrev JBGluePoints : Type _ := Σ D : Scheme.GlueData.{0}, Σ i j : D.J, (D.U i).carrier × (D.U j).carrier
noncomputable abbrev JBGluePointsProperty (x : JBGluePoints) : Prop := by
  rcases x with ⟨D,i,j,x,y⟩
  exact D.ι i x = D.ι j y ↔ D.Rel ⟨i,x⟩ ⟨j,y⟩
/-- two chart points in a scheme gluing -/
abbrev JBGlueSymmetry : Type _ := Σ D : Scheme.GlueData.{0}, (Σ i : D.J, (D.U i).carrier) × (Σ j : D.J, (D.U j).carrier)
noncomputable abbrev JBGlueSymmetryProperty (x : JBGlueSymmetry) : Prop := by
  rcases x with ⟨D,⟨i,x⟩,j,y⟩
  exact D.Rel ⟨i,x⟩ ⟨j,y⟩ → D.Rel ⟨j,y⟩ ⟨i,x⟩
end JBGluedPointComparisonsModels
/-- Marked group homomorphism. -/
noncomputable abbrev GrpCatLiftedEvaluation : Type 1 :=
  Σ A B : GrpCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of a group. -/
noncomputable abbrev GrpCatLiftedValue : Type 1 :=
  Σ A : GrpCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev GrpCatLiftedEvaluationLiftedMap (x : GrpCatLiftedEvaluation) : GrpCatLiftedValue := ⟨x.2.1,GrpCat.Hom.hom (GrpCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev GrpCatLiftedEvaluationLiftedValue (x : GrpCatLiftedEvaluation) : GrpCatLiftedValue := ⟨x.2.1,ULift.up (GrpCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Marked commutative group homomorphism. -/
noncomputable abbrev CommGrpCatLiftedEvaluation : Type 1 :=
  Σ A B : CommGrpCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of a commutative group. -/
noncomputable abbrev CommGrpCatLiftedValue : Type 1 :=
  Σ A : CommGrpCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev CommGrpCatLiftedEvaluationLiftedMap (x : CommGrpCatLiftedEvaluation) : CommGrpCatLiftedValue := ⟨x.2.1,CommGrpCat.Hom.hom (CommGrpCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev CommGrpCatLiftedEvaluationLiftedValue (x : CommGrpCatLiftedEvaluation) : CommGrpCatLiftedValue := ⟨x.2.1,ULift.up (CommGrpCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Marked additive group homomorphism. -/
noncomputable abbrev AddGrpCatLiftedEvaluation : Type 1 :=
  Σ A B : AddGrpCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of an additive group. -/
noncomputable abbrev AddGrpCatLiftedValue : Type 1 :=
  Σ A : AddGrpCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev AddGrpCatLiftedEvaluationLiftedMap (x : AddGrpCatLiftedEvaluation) : AddGrpCatLiftedValue := ⟨x.2.1,AddGrpCat.Hom.hom (AddGrpCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev AddGrpCatLiftedEvaluationLiftedValue (x : AddGrpCatLiftedEvaluation) : AddGrpCatLiftedValue := ⟨x.2.1,ULift.up (AddGrpCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Marked additive commutative group homomorphism. -/
noncomputable abbrev AddCommGrpCatLiftedEvaluation : Type 1 :=
  Σ A B : AddCommGrpCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of an additive commutative group. -/
noncomputable abbrev AddCommGrpCatLiftedValue : Type 1 :=
  Σ A : AddCommGrpCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev AddCommGrpCatLiftedEvaluationLiftedMap (x : AddCommGrpCatLiftedEvaluation) : AddCommGrpCatLiftedValue := ⟨x.2.1,AddCommGrpCat.Hom.hom (AddCommGrpCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev AddCommGrpCatLiftedEvaluationLiftedValue (x : AddCommGrpCatLiftedEvaluation) : AddCommGrpCatLiftedValue := ⟨x.2.1,ULift.up (AddCommGrpCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Marked monoid homomorphism. -/
noncomputable abbrev MonCatLiftedEvaluation : Type 1 :=
  Σ A B : MonCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of a monoid. -/
noncomputable abbrev MonCatLiftedValue : Type 1 :=
  Σ A : MonCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev MonCatLiftedEvaluationLiftedMap (x : MonCatLiftedEvaluation) : MonCatLiftedValue := ⟨x.2.1,MonCat.Hom.hom (MonCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev MonCatLiftedEvaluationLiftedValue (x : MonCatLiftedEvaluation) : MonCatLiftedValue := ⟨x.2.1,ULift.up (MonCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Marked commutative monoid homomorphism. -/
noncomputable abbrev CommMonCatLiftedEvaluation : Type 1 :=
  Σ A B : CommMonCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of a commutative monoid. -/
noncomputable abbrev CommMonCatLiftedValue : Type 1 :=
  Σ A : CommMonCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev CommMonCatLiftedEvaluationLiftedMap (x : CommMonCatLiftedEvaluation) : CommMonCatLiftedValue := ⟨x.2.1,CommMonCat.Hom.hom (CommMonCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev CommMonCatLiftedEvaluationLiftedValue (x : CommMonCatLiftedEvaluation) : CommMonCatLiftedValue := ⟨x.2.1,ULift.up (CommMonCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Marked additive monoid homomorphism. -/
noncomputable abbrev AddMonCatLiftedEvaluation : Type 1 :=
  Σ A B : AddMonCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of an additive monoid. -/
noncomputable abbrev AddMonCatLiftedValue : Type 1 :=
  Σ A : AddMonCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev AddMonCatLiftedEvaluationLiftedMap (x : AddMonCatLiftedEvaluation) : AddMonCatLiftedValue := ⟨x.2.1,AddMonCat.Hom.hom (AddMonCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev AddMonCatLiftedEvaluationLiftedValue (x : AddMonCatLiftedEvaluation) : AddMonCatLiftedValue := ⟨x.2.1,ULift.up (AddMonCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Marked additive commutative monoid homomorphism. -/
noncomputable abbrev AddCommMonCatLiftedEvaluation : Type 1 :=
  Σ A B : AddCommMonCat.{0}, Quiver.Hom A B × ↥A
/-- Element of a universe lift of an additive commutative monoid. -/
noncomputable abbrev AddCommMonCatLiftedValue : Type 1 :=
  Σ A : AddCommMonCat.{0}, ULift.{1,0} ↥A
noncomputable abbrev AddCommMonCatLiftedEvaluationLiftedMap (x : AddCommMonCatLiftedEvaluation) : AddCommMonCatLiftedValue := ⟨x.2.1,AddCommMonCat.Hom.hom (AddCommMonCat.uliftFunctor.map x.2.2.1) (ULift.up x.2.2.2)⟩
noncomputable abbrev AddCommMonCatLiftedEvaluationLiftedValue (x : AddCommMonCatLiftedEvaluation) : AddCommMonCatLiftedValue := ⟨x.2.1,ULift.up (AddCommMonCat.Hom.hom x.2.2.1 x.2.2.2)⟩
/-- Monoid congruence descent datum. -/
noncomputable abbrev ConDescentDatum : Type 1 :=
  Σ M N : MonCat.{0}, Σ c : Con ↥M, {f : ↥M →* ↥N // c ≤ Con.ker f}
/-- Monoid map from a congruence quotient. -/
noncomputable abbrev ConDescentMap : Type 1 :=
  Σ M N : MonCat.{0}, Σ c : Con ↥M, c.Quotient →* ↥N
/-- Monoid map before passage to a quotient. -/
noncomputable abbrev ConDescentOriginal : Type 1 :=
  Σ M N : MonCat.{0}, Con ↥M × (↥M →* ↥N)
noncomputable abbrev ConDescentDown (x : ConDescentDatum) : ConDescentMap := ⟨x.1,x.2.1,x.2.2.1,Con.lift x.2.2.1 x.2.2.2.val x.2.2.2.property⟩
noncomputable abbrev ConDescentUp (x : ConDescentMap) : ConDescentOriginal := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.comp (Con.mk' x.2.2.1)⟩
noncomputable abbrev ConDescentOriginalMap (x : ConDescentDatum) : ConDescentOriginal := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.val⟩
/-- Additive monoid congruence descent datum. -/
noncomputable abbrev AddConDescentDatum : Type 1 :=
  Σ M N : AddMonCat.{0}, Σ c : AddCon ↥M, {f : ↥M →+ ↥N // c ≤ AddCon.ker f}
/-- Additive monoid map from a congruence quotient. -/
noncomputable abbrev AddConDescentMap : Type 1 :=
  Σ M N : AddMonCat.{0}, Σ c : AddCon ↥M, c.Quotient →+ ↥N
/-- Additive monoid map before passage to a quotient. -/
noncomputable abbrev AddConDescentOriginal : Type 1 :=
  Σ M N : AddMonCat.{0}, AddCon ↥M × (↥M →+ ↥N)
noncomputable abbrev AddConDescentDown (x : AddConDescentDatum) : AddConDescentMap := ⟨x.1,x.2.1,x.2.2.1,AddCon.lift x.2.2.1 x.2.2.2.val x.2.2.2.property⟩
noncomputable abbrev AddConDescentUp (x : AddConDescentMap) : AddConDescentOriginal := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.comp (AddCon.mk' x.2.2.1)⟩
noncomputable abbrev AddConDescentOriginalMap (x : AddConDescentDatum) : AddConDescentOriginal := ⟨x.1,x.2.1,x.2.2.1,x.2.2.2.val⟩
/-- Right inverse datum for a monoid map. -/
noncomputable abbrev ConSplitDatum : Type 1 :=
  Σ M N : MonCat.{0}, Σ f : ↥M →* ↥N, {g : ↥N → ↥M // Function.RightInverse g f}
/-- Monoid map out of a kernel quotient. -/
noncomputable abbrev ConSplitValue : Type 1 :=
  Σ M N : MonCat.{0}, Σ f : ↥M →* ↥N, (Con.ker f).Quotient →* ↥N
noncomputable abbrev ConSplitCanonical (x : ConSplitDatum) : ConSplitValue := ⟨x.1,x.2.1,x.2.2.1,Con.kerLift x.2.2.1⟩
noncomputable abbrev ConSplitChosen (x : ConSplitDatum) : ConSplitValue := ⟨x.1,x.2.1,x.2.2.1,(Con.quotientKerEquivOfRightInverse x.2.2.1 x.2.2.2.val x.2.2.2.property).toMonoidHom⟩
noncomputable abbrev ConSplitSurj (x : ConSplitDatum) : ConSplitValue := ⟨x.1,x.2.1,x.2.2.1,(Con.quotientKerEquivOfSurjective x.2.2.1 x.2.2.2.property.surjective).toMonoidHom⟩
/-- Right inverse datum for an additive monoid map. -/
noncomputable abbrev AddConSplitDatum : Type 1 :=
  Σ M N : AddMonCat.{0}, Σ f : ↥M →+ ↥N, {g : ↥N → ↥M // Function.RightInverse g f}
/-- Additive monoid map out of a kernel quotient. -/
noncomputable abbrev AddConSplitValue : Type 1 :=
  Σ M N : AddMonCat.{0}, Σ f : ↥M →+ ↥N, (AddCon.ker f).Quotient →+ ↥N
noncomputable abbrev AddConSplitCanonical (x : AddConSplitDatum) : AddConSplitValue := ⟨x.1,x.2.1,x.2.2.1,AddCon.kerLift x.2.2.1⟩
noncomputable abbrev AddConSplitChosen (x : AddConSplitDatum) : AddConSplitValue := ⟨x.1,x.2.1,x.2.2.1,(AddCon.quotientKerEquivOfRightInverse x.2.2.1 x.2.2.2.val x.2.2.2.property).toAddMonoidHom⟩
noncomputable abbrev AddConSplitSurj (x : AddConSplitDatum) : AddConSplitValue := ⟨x.1,x.2.1,x.2.2.1,(AddCon.quotientKerEquivOfSurjective x.2.2.1 x.2.2.2.property.surjective).toAddMonoidHom⟩
/-- Marked pair of nested monoid congruences. -/
noncomputable abbrev ConNestedPair (M : Type) [Monoid M] : Type :=
  Σ c : Con M, {d : Con M // c ≤ d} × M
noncomputable abbrev ConNestedPairDirect {M : Type} [Monoid M] (x : ConNestedPair M) : ConClassData M := ⟨x.2.1.val,Con.mk' x.2.1.val x.2.2⟩
noncomputable abbrev ConNestedPairSuccessive {M : Type} [Monoid M] (x : ConNestedPair M) : ConClassData M := ⟨x.2.1.val,Con.map x.1 x.2.1.val x.2.1.property (Con.mk' x.1 x.2.2)⟩
noncomputable abbrev ConNestedPairDouble {M : Type} [Monoid M] (x : ConNestedPair M) : ConClassData M := ⟨x.2.1.val,Con.quotientQuotientEquivQuotient x.1 x.2.1.val x.2.1.property (Con.mk' (Con.ker (Con.map x.1 x.2.1.val x.2.1.property)) (Con.mk' x.1 x.2.2))⟩
/-- Marked pair of nested additive monoid congruences. -/
noncomputable abbrev AddConNestedPair (M : Type) [AddMonoid M] : Type :=
  Σ c : AddCon M, {d : AddCon M // c ≤ d} × M
noncomputable abbrev AddConNestedPairDirect {M : Type} [AddMonoid M] (x : AddConNestedPair M) : AddConClassData M := ⟨x.2.1.val,AddCon.mk' x.2.1.val x.2.2⟩
noncomputable abbrev AddConNestedPairSuccessive {M : Type} [AddMonoid M] (x : AddConNestedPair M) : AddConClassData M := ⟨x.2.1.val,AddCon.map x.1 x.2.1.val x.2.1.property (AddCon.mk' x.1 x.2.2)⟩
noncomputable abbrev AddConNestedPairDouble {M : Type} [AddMonoid M] (x : AddConNestedPair M) : AddConClassData M := ⟨x.2.1.val,AddCon.quotientQuotientEquivQuotient x.1 x.2.1.val x.2.1.property (AddCon.mk' (AddCon.ker (AddCon.map x.1 x.2.1.val x.2.1.property)) (AddCon.mk' x.1 x.2.2))⟩
/-- Choice of normal subgroup. -/
noncomputable abbrev ConNormalChoice (G : Type) [Group G] : Type :=
  {N : Subgroup G // N.Normal}
noncomputable abbrev ConNormalChoiceOf {G : Type} [Group G] (x : ChosenMultiplicativeCongruence G) : ConNormalChoice G := ⟨Con.subgroup x, inferInstance⟩
noncomputable abbrev ConNormalChoiceBack {G : Type} [Group G] (x : ConNormalChoice G) : ChosenMultiplicativeCongruence G := letI := x.property; QuotientGroup.con x.val
/-- Choice of normal additive subgroup. -/
noncomputable abbrev AddConNormalChoice (G : Type) [AddGroup G] : Type :=
  {N : AddSubgroup G // N.Normal}
noncomputable abbrev AddConNormalChoiceOf {G : Type} [AddGroup G] (x : ChosenAdditiveCongruence G) : AddConNormalChoice G := ⟨AddCon.addSubgroup x, inferInstance⟩
noncomputable abbrev AddConNormalChoiceBack {G : Type} [AddGroup G] (x : AddConNormalChoice G) : ChosenAdditiveCongruence G := letI := x.property; QuotientAddGroup.con x.val
/-- Submonoid equivalence relation. -/
noncomputable abbrev ConGraphChoice (M : Type) [Monoid M] : Type :=
  {N : Submonoid (M × M) // Equivalence fun x y => (x,y) ∈ N}
noncomputable abbrev ConGraphChoiceOf {M : Type} [Monoid M] (x : ChosenMultiplicativeCongruence M) : ConGraphChoice M := ⟨Con.submonoid x, x.iseqv⟩
noncomputable abbrev ConGraphChoiceBack {M : Type} [Monoid M] (x : ConGraphChoice M) : ChosenMultiplicativeCongruence M := Con.ofSubmonoid x.val x.property
/-- Additive submonoid equivalence relation. -/
noncomputable abbrev AddConGraphChoice (M : Type) [AddMonoid M] : Type :=
  {N : AddSubmonoid (M × M) // Equivalence fun x y => (x,y) ∈ N}
noncomputable abbrev AddConGraphChoiceOf {M : Type} [AddMonoid M] (x : ChosenAdditiveCongruence M) : AddConGraphChoice M := ⟨AddCon.addSubmonoid x, x.iseqv⟩
noncomputable abbrev AddConGraphChoiceBack {M : Type} [AddMonoid M] (x : AddConGraphChoice M) : ChosenAdditiveCongruence M := AddCon.ofAddSubmonoid x.val x.property
/-- Stream of continuant pairs. -/
noncomputable abbrev ContinuantPairStream (K : Type) : Type :=
  Stream' (GenContFract.Pair K)
noncomputable abbrev ContinuantStartingPair {K : Type} [Field K] (x : GenContFract K) : ContinuantPairStream K := GenContFract.contsAux x
noncomputable abbrev ContinuantOrdinaryPairs {K : Type} [Field K] (x : GenContFract K) : ContinuantPairStream K := GenContFract.conts x
noncomputable abbrev ContinuantShiftedPairs {K : Type} [Field K] (x : ContinuantPairStream K) : ContinuantPairStream K := Stream'.tail x
noncomputable abbrev ContinuantNumeratorStream {K : Type} [Field K] (x : GenContFract K) : InfiniteStreamOf K := GenContFract.nums x
noncomputable abbrev ContinuantNumeratorProjection {K : Type} [Field K] (x : ContinuantPairStream K) : InfiniteStreamOf K := Stream'.map GenContFract.Pair.a x
noncomputable abbrev PartialNumeratorList {K : Type} [Field K] (x : GenContFract K) : LazySequenceOf K := GenContFract.partNums x
noncomputable abbrev PartialNumeratorProjection {K : Type} [Field K] (x : PartialFractionPairs K) : LazySequenceOf K := Stream'.Seq.map GenContFract.Pair.a x
noncomputable abbrev ContinuantDenominatorStream {K : Type} [Field K] (x : GenContFract K) : InfiniteStreamOf K := GenContFract.dens x
noncomputable abbrev ContinuantDenominatorProjection {K : Type} [Field K] (x : ContinuantPairStream K) : InfiniteStreamOf K := Stream'.map GenContFract.Pair.b x
noncomputable abbrev PartialDenominatorList {K : Type} [Field K] (x : GenContFract K) : LazySequenceOf K := GenContFract.partDens x
noncomputable abbrev PartialDenominatorProjection {K : Type} [Field K] (x : PartialFractionPairs K) : LazySequenceOf K := Stream'.Seq.map GenContFract.Pair.b x
/-- Every requested pair exists and every divisor from the bottom up is nonzero. -/
def NestedFractionValid {K : Type} [Field K] : Stream'.Seq (GenContFract.Pair K) → ℕ → Prop
  | _, 0 => True
  | s, n+1 => ∃ p, s.head = some p ∧ NestedFractionValid s.tail n ∧
      p.b + GenContFract.convs'Aux s.tail n ≠ 0
/-- Admissible nested truncation. -/
noncomputable abbrev NestedFractionData (K : Type) [Field K] : Type :=
  Σ g : GenContFract K, {n : ℕ // NestedFractionValid g.s n}
noncomputable abbrev NestedFractionValue {K : Type} [Field K] (x : NestedFractionData K) : K := GenContFract.convs' x.1 x.2.val
noncomputable abbrev NestedFractionTail {K : Type} [Field K] (x : NestedFractionData K) : K := GenContFract.convs'Aux x.1.s x.2.val
noncomputable abbrev NestedFractionHead {K : Type} [Field K] (x : NestedFractionData K) : K := x.1.h
/-- Continuant recurrence step. -/
noncomputable abbrev ContinuantStepData (K : Type) [Field K] : Type :=
  GenContFract.Pair K × GenContFract.Pair K × GenContFract.Pair K
/-- Continuant pair. -/
noncomputable abbrev ContinuantResultPair (K : Type) [Field K] : Type :=
  GenContFract.Pair K
noncomputable abbrev ContinuantStepNext {K : Type} [Field K] (x : ContinuantStepData K) : ContinuantResultPair K := GenContFract.nextConts x.1.a x.1.b x.2.1 x.2.2
noncomputable abbrev ContinuantStepNum {K : Type} [Field K] (x : ContinuantStepData K) : K := GenContFract.nextNum x.1.a x.1.b x.2.1.a x.2.2.a
noncomputable abbrev ContinuantStepNumCoord {K : Type} [Field K] (x : ContinuantResultPair K) : K := x.a
noncomputable abbrev ContinuantStepDen {K : Type} [Field K] (x : ContinuantStepData K) : K := GenContFract.nextDen x.1.a x.1.b x.2.1.b x.2.2.b
noncomputable abbrev ContinuantStepDenCoord {K : Type} [Field K] (x : ContinuantResultPair K) : K := x.b
/-- Generalized continued fraction marked at adjacent pairs. -/
noncomputable abbrev AdjacentFractionPairs (K : Type) [Field K] : Type :=
  Σ g : GenContFract K, {n : ℕ // ∃ p q, g.s.get? n = some p ∧ g.s.get? (n+1) = some q ∧ q.b ≠ 0}
noncomputable abbrev AdjacentFractionAdjusted {K : Type} [Field K] (x : AdjacentFractionPairs K) : GenContFract K := GenContFract.squashGCF x.1 (x.2.val + 1)
noncomputable abbrev AdjacentFractionUpdatedPairs {K : Type} [Field K] (x : AdjacentFractionPairs K) : PartialFractionPairs K := GenContFract.squashSeq x.1.s x.2.val
noncomputable abbrev AdjacentFractionOriginal {K : Type} [Field K] (x : AdjacentFractionPairs K) : GenContFract K := x.1
/-- Nonempty sequence of integer and fractional parts. -/
noncomputable abbrev FloorPairSequence (K : Type) : Type :=
  Stream'.Seq1 (GenContFract.IntFractPair K)
noncomputable abbrev FloorSequenceSteps {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] (x : K) : FloorPairSequence K := letI := Archimedean.floorRing K; GenContFract.IntFractPair.seq1 x
noncomputable abbrev FloorSequenceRegular {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [Archimedean K] (x : K) : RegularExpansionOf K := letI := Archimedean.floorRing K; ContFract.of x
noncomputable abbrev FloorSequenceSingle {K : Type} [Field K] (x : K) : GenContFract K := GenContFract.ofInteger x
noncomputable abbrev FloorSequenceHead {K : Type} [Field K] (x : FloorPairSequence K) : K := x.1.b
/-- one of equality, weak inequality and strict inequality -/
abbrev JBIneqStrength : Type _ := Mathlib.Ineq
noncomputable abbrev JBIneqStrengthProperty (x : JBIneqStrength) : Prop := by
  let s := x
  exact Mathlib.Ineq.max s (Mathlib.Ineq.ofNat 0) = s ∧ Mathlib.Ineq.max Mathlib.instInhabitedIneq.default s = s
/-- a rounding mode of the binary floating point model -/
abbrev JBRoundingAgreement : Type _ := FP.RMode
noncomputable abbrev JBRoundingAgreementProperty (x : JBRoundingAgreement) : Prop := by
  let s := x
  exact s = FP.instInhabitedRMode.default ∧ s = FP.RMode.NE
/-- a fractional operation and two integer cost templates on natural labels -/
abbrev JBCostRestriction : Type _ := Σ m : ℕ, FractionalOperation ℕ m × ValuedCSP ℕ ℤ × ValuedCSP ℕ ℤ
noncomputable abbrev JBCostRestrictionProperty (x : JBCostRestriction) : Prop := by
  rcases x with ⟨m,w,G,H⟩
  exact G ⊆ H → w.IsSymmetricFractionalPolymorphismFor H → w.IsSymmetricFractionalPolymorphismFor G
/-- a fractional operation and a single integer cost function -/
abbrev JBCostSingleton : Type _ := Σ m n : ℕ, FractionalOperation ℕ m × ((Fin n → ℕ) → ℤ)
noncomputable abbrev JBCostSingletonProperty (x : JBCostSingleton) : Prop := by
  rcases x with ⟨m,n,w,f⟩
  exact w.IsFractionalPolymorphismFor ({⟨n,f⟩} : ValuedCSP ℕ ℤ) ↔ f.AdmitsFractional w
/-- a fractional operation on natural labels -/
abbrev JBCostSymmetry : Type _ := Σ m : ℕ, FractionalOperation ℕ m
noncomputable abbrev JBCostSymmetryProperty (x : JBCostSymmetry) : Prop := by
  rcases x with ⟨m,w⟩
  exact w.IsSymmetricFractionalPolymorphismFor (∅ : ValuedCSP ℕ ℤ) ↔ w.IsSymmetric
/-- an integer cost instance and two candidate assignments to its variables -/
abbrev JBCostMinima : Type _ := Σ G : ValuedCSP ℕ ℤ, Σ n : ℕ, G.Instance (Fin n) × (Fin n → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBCostMinimaProperty (x : JBCostMinima) : Prop := by
  rcases x with ⟨G,n,I,x,y⟩
  exact I.IsOptimumSolution x → I.IsOptimumSolution y → I.evalSolution x = I.evalSolution y
/-- a finite multiset of operations on natural labels -/
abbrev JBValidFraction : Type _ := Σ m : ℕ, FractionalOperation ℕ m
noncomputable abbrev JBValidFractionProperty (x : JBValidFraction) : Prop := by
  rcases x with ⟨m,w⟩
  exact w.IsValid ↔ ∃ g, g ∈ w
/-- a filter of integer ideals and two ideals -/
abbrev JBIdealTorsionQuot : Type _ := IdealFilter ℤ × Ideal ℤ × Ideal ℤ
noncomputable abbrev JBIdealTorsionQuotProperty (x : JBIdealTorsionQuot) : Prop := by
  rcases x with ⟨F,L,K⟩
  exact F.IsTorsionQuot (L ⊓ K) K ↔ F.IsTorsionQuot L K
/-- a filter of ideals acting on the integer module -/
abbrev JBIdealTorsionUnit : Type _ := IdealFilter ℤ
noncomputable abbrev JBIdealTorsionUnitProperty (x : JBIdealTorsionUnit) : Prop := by
  let F := x
  exact F.IsTorsion ℤ ↔ F.IsTorsionElem (1 : ℤ)
/-- a standard étale pair over the integers and a rational value -/
abbrev JBEtaleRoot : Type _ := StandardEtalePair ℤ × ℚ
noncomputable abbrev JBEtaleRootProperty (x : JBEtaleRoot) : Prop := by
  rcases x with ⟨P,x⟩
  exact P.HasMap x → IsUnit (P.f.derivative.aeval x)
/-- an admissible rational value for an integer standard étale presentation -/
abbrev JBEtaleLift : Type _ := Σ P : StandardEtalePair ℤ, {x : ℚ // P.HasMap x}
noncomputable abbrev JBEtaleLiftProperty (x : JBEtaleLift) : Prop := by
  rcases x with ⟨P,x,h⟩
  exact P.lift x h P.X = x
/-- an integer valued Dirichlet character of arbitrary modulus -/
abbrev JBDirichletParity : Type _ := Σ m : ℕ, DirichletCharacter ℤ m
noncomputable abbrev JBDirichletParityProperty (x : JBDirichletParity) : Prop := by
  rcases x with ⟨m,c⟩
  exact c.Odd ↔ ¬c.Even
/-- a character and residue class at the same modulus -/
abbrev JBDirichletReflection : Type _ := Σ m : ℕ, DirichletCharacter ℤ m × ZMod m
noncomputable abbrev JBDirichletReflectionProperty (x : JBDirichletReflection) : Prop := by
  rcases x with ⟨m,c,x⟩
  exact c.Odd → c (-x) = -c x
/-- a numbering and two subsets of a finite chain -/
abbrev JBPrefixSize : Type _ := Σ n : ℕ, Numbering (Fin n) × Finset (Fin n) × Finset (Fin n)
noncomputable abbrev JBPrefixSizeProperty (x : JBPrefixSize) : Prop := by
  rcases x with ⟨n,f,s,t⟩
  exact f.IsPrefix s → f.IsPrefix t → (s ⊆ t ↔ s.card ≤ t.card)
/-- a numbering and a subset of a finite chain -/
abbrev JBPrefixFamily : Type _ := Σ n : ℕ, Numbering (Fin n) × Finset (Fin n)
noncomputable abbrev JBPrefixFamilyProperty (x : JBPrefixFamily) : Prop := by
  rcases x with ⟨n,f,s⟩
  exact f ∈ Numbering.prefixed s ↔ f.IsPrefix s
/-- a factor set of natural numbers and an irreducible associate -/
abbrev JBFactorInclusion : Type _ := Associates.FactorSet ℕ × {p : Associates ℕ // Irreducible p}
noncomputable abbrev JBFactorInclusionProperty (x : JBFactorInclusion) : Prop := by
  rcases x with ⟨s,p,h⟩
  exact Associates.FactorSetMem s p ↔ Associates.BfactorSetMem ⟨p,h⟩ s
/-- an associate tested against the largest factor set of the natural numbers -/
abbrev JBFactorTop : Type _ := Associates ℕ
noncomputable abbrev JBFactorTopProperty (x : JBFactorTop) : Prop := by
  let p := x
  exact Associates.FactorSetMem (⊤ : Associates.FactorSet ℕ) p ↔ Irreducible p
/-- a combinatorial subspace over a binary alphabet, a coloring and a transformation of colors -/
abbrev JBMonoRecolor : Type _ := Σ m n : ℕ, Combinatorics.Subspace (Fin m) Bool (Fin n) × ((Fin n → Bool) → ℕ) × (ℕ → ℕ)
noncomputable abbrev JBMonoRecolorProperty (x : JBMonoRecolor) : Prop := by
  rcases x with ⟨m,n,L,C,f⟩
  exact L.IsMono C → L.IsMono (f ∘ C)
/-- a binary combinatorial subspace, a coloring and a permutation of the free coordinates -/
abbrev JBMonoReindex : Type _ := Σ m n : ℕ, Combinatorics.Subspace (Fin m) Bool (Fin n) × ((Fin n → Bool) → ℕ) × Equiv.Perm (Fin m)
noncomputable abbrev JBMonoReindexProperty (x : JBMonoReindex) : Prop := by
  rcases x with ⟨m,n,L,C,e⟩
  exact L.IsMono C → (L.reindex e (Equiv.refl _) (Equiv.refl _)).IsMono C
/-- a fractional operation and a rectangular table of natural labels -/
abbrev JBFractionTable : Type _ := Σ n m : ℕ, FractionalOperation ℕ m × (Fin m → Fin n → ℕ)
noncomputable abbrev JBFractionTableProperty (x : JBFractionTable) : Prop := by
  rcases x with ⟨n,m,w,x⟩
  exact (w.tt x).card = w.size
/-- an integer cost term and an assignment to finitely many variables -/
abbrev JBSingleTerm : Type _ := Σ G : ValuedCSP ℕ ℤ, Σ n : ℕ, G.Term (Fin n) × (Fin n → ℕ)
noncomputable abbrev JBSingleTermProperty (x : JBSingleTerm) : Prop := by
  rcases x with ⟨G,n,t,x⟩
  exact ValuedCSP.Instance.evalSolution ({t} : G.Instance (Fin n)) x = t.evalSolution x
/-- a filter of ideals of the integers -/
abbrev JBIdealComposition : Type _ := IdealFilter ℤ
noncomputable abbrev JBIdealCompositionProperty (x : JBIdealComposition) : Prop := by
  let F := x
  exact F.IsGabriel ↔ F.IsUniform ∧ F.gabrielComposition F = F
/-- an ideal filter of the integers and an ideal -/
abbrev JBIdealNeighborhood : Type _ := IdealFilter ℤ × Ideal ℤ
noncomputable abbrev JBIdealNeighborhoodProperty (x : JBIdealNeighborhood) : Prop := by
  rcases x with ⟨F,I⟩
  exact I ∈ F → (WithIdealFilter.idealSet I : Set (WithIdealFilter F)) ∈ nhds 0
/-- a rational point of the standard étale algebra over the integers -/
abbrev JBEtaleHomRecover : Type _ := Σ P : StandardEtalePair ℤ, P.Ring →ₐ[ℤ] ℚ
noncomputable abbrev JBEtaleHomRecoverProperty (x : JBEtaleHomRecover) : Prop := by
  rcases x with ⟨P,f⟩
  exact P.homEquiv.symm (P.homEquiv f) = f
/-- a standard étale pair over the integers -/
abbrev JBEtaleMulti : Type _ := StandardEtalePair ℤ
noncomputable abbrev JBEtaleMultiProperty (x : JBEtaleMulti) : Prop := by
  let P := x
  exact P.equivMvPolynomialQuotient.symm (Ideal.Quotient.mk _ (.X 0)) = P.X
/-- an element of a standard étale ring over the integers -/
abbrev JBEtaleQuotients : Type _ := Σ P : StandardEtalePair ℤ, P.Ring
noncomputable abbrev JBEtaleQuotientsProperty (x : JBEtaleQuotients) : Prop := by
  rcases x with ⟨P,x⟩
  exact P.equivAwayAdjoinRoot.symm (P.equivAwayAdjoinRoot x) = P.equivAwayQuotient.symm (P.equivAwayQuotient x) ∧ P.equivPolynomialQuotient.symm (P.equivPolynomialQuotient x) = x
/-- a standard étale presentation of the integers over themselves -/
abbrev JBEtaleRingCoordinate : Type _ := StandardEtalePresentation ℤ ℤ
noncomputable abbrev JBEtaleRingCoordinateProperty (x : JBEtaleRingCoordinate) : Prop := by
  let P := x
  exact P.equivRing P.x = P.X
/-- a standard étale presentation of the integers with a polynomial -/
abbrev JBEtalePresentationEval : Type _ := StandardEtalePresentation ℤ ℤ × Polynomial ℤ
noncomputable abbrev JBEtalePresentationEvalProperty (x : JBEtalePresentationEval) : Prop := by
  rcases x with ⟨P,p⟩
  exact MvPolynomial.aeval P.toPresentation.val (Polynomial.Bivariate.equivMvPolynomial ℤ (.C p)) = p.aeval P.x
/-- a standard étale presentation extended to the rationals -/
abbrev JBEtaleRationalChange : Type _ := StandardEtalePresentation ℤ ℤ
noncomputable abbrev JBEtaleRationalChangeProperty (x : JBEtaleRationalChange) : Prop := by
  let P := x
  exact let Q := P.baseChange (T := ℚ); Q.equivRing Q.x = (P.P.map (algebraMap ℤ ℚ)).X
/-- a presentation of the integers and an algebra automorphism -/
abbrev JBEtaleMapIso : Type _ := StandardEtalePresentation ℤ ℤ × (ℤ ≃ₐ[ℤ] ℤ)
noncomputable abbrev JBEtaleMapIsoProperty (x : JBEtaleMapIso) : Prop := by
  rcases x with ⟨P,e⟩
  exact (P.mapEquiv e).equivRing (e P.x) = P.X
/-- an integer valued character with a level through which it factors -/
abbrev JBConductorRecovery : Type _ := Σ n d : ℕ, {c : DirichletCharacter ℤ n // c.FactorsThrough d}
noncomputable abbrev JBConductorRecoveryProperty (x : JBConductorRecovery) : Prop := by
  rcases x with ⟨n,d,c,h⟩
  exact c = DirichletCharacter.changeLevel h.dvd h.χ₀
/-- an integer valued character and its conductor -/
abbrev JBConductorLevel : Type _ := Σ n : ℕ, DirichletCharacter ℤ n
noncomputable abbrev JBConductorLevelProperty (x : JBConductorLevel) : Prop := by
  rcases x with ⟨n,c⟩
  exact c.conductor ∈ c.conductorSet
/-- two integer valued characters of potentially different levels -/
abbrev JBConductorProduct : Type _ := Σ n m : ℕ, DirichletCharacter ℤ n × DirichletCharacter ℤ m
noncomputable abbrev JBConductorProductProperty (x : JBConductorProduct) : Prop := by
  rcases x with ⟨n,m,c,d⟩
  exact (c.primitive_mul d).IsPrimitive ∧ (DirichletCharacter.mul c d).conductor ∣ Nat.lcm n m
/-- an integer valued character and a set of units -/
abbrev JBCharAnnihilation : Type _ := Σ n : ℕ, DirichletCharacter ℤ n × Set (ZMod n)ˣ
noncomputable abbrev JBCharAnnihilationProperty (x : JBCharAnnihilation) : Prop := by
  rcases x with ⟨n,c,H⟩
  exact c ∈ DirichletCharacter.annihilator ℤ H ↔ ∀ x ∈ H, c x = 1
/-- a character of positive level and a natural number -/
abbrev JBCharCoprime : Type _ := Σ n : ℕ, DirichletCharacter ℤ (n+1) × ℕ
noncomputable abbrev JBCharCoprimeProperty (x : JBCharCoprime) : Prop := by
  rcases x with ⟨n,c,d⟩
  exact c ∈ DirichletCharacter.subgroupOfCoprimeConductor d → c⁻¹ ∈ DirichletCharacter.subgroupOfCoprimeConductor d
/-- a character of positive level and its primitive representative -/
abbrev JBCharAtTwo : Type _ := Σ n : ℕ, DirichletCharacter ℤ (n+1)
noncomputable abbrev JBCharAtTwoProperty (x : JBCharAtTwo) : Prop := by
  rcases x with ⟨n,c⟩
  exact c ∈ DirichletCharacter.subgroupOfPrimitiveMapToOne ℤ (n+1) 2 ↔ c.primitiveCharacter 2 = 1
section JBLocalConstantAdjunctionsModels
open CategoryTheory CategoryTheory.Limits
/-- a set viewed as the target of locally constant maps -/
abbrev JBLocalConstantTriangle : Type _ := Type 1
noncomputable abbrev JBLocalConstantTriangleProperty (x : JBLocalConstantTriangle) : Prop := by
  let S := x
  exact (CompHausLike.LocallyConstant.functorToPresheaves.{0,1} (P := fun _ => True)).map ((CompHausLike.LocallyConstant.unit.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)).app S) ≫ ((CompHausLike.LocallyConstant.counit.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)).app ((CompHausLike.LocallyConstant.functor.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)).obj S)).hom = 𝟙 _
/-- a set and one of its elements -/
abbrev JBLocalConstantPoint : Type _ := Σ S : Type 1, S
noncomputable abbrev JBLocalConstantPointProperty (x : JBLocalConstantPoint) : Prop := by
  rcases x with ⟨S,x⟩
  exact let e := (CompHausLike.LocallyConstant.unitIso.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)).app S; e.inv (e.hom x) = x
/-- a morphism from the locally constant sheaf on compact Hausdorff spaces -/
abbrev JBLocalConstantSheaf : Type _ := Σ S : Type 1, Σ Y : CondensedSet.{0}, CondensedSet.LocallyConstant.functor.obj S ⟶ Y
noncomputable abbrev JBLocalConstantSheafProperty (x : JBLocalConstantSheaf) : Prop := by
  rcases x with ⟨S,Y,f⟩
  exact let e := (CompHausLike.LocallyConstant.adjunction.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)).homEquiv S Y; e.symm (e f) = f
end JBLocalConstantAdjunctionsModels
section JBLocalConstantContinuityModels
open CategoryTheory CategoryTheory.Limits
/-- a locally constant natural valued function on a compact Hausdorff space -/
abbrev JBLocalConstantTop : Type _ := Σ S : CompHaus.{0}, LocallyConstant S ℕ
noncomputable abbrev JBLocalConstantTopProperty (x : JBLocalConstantTop) : Prop := by
  rcases x with ⟨S,f⟩
  exact let e := CompHausLike.LocallyConstant.locallyConstantIsoContinuousMap S ℕ; e.inv (e.hom f) = f
/-- the comparison between locally constant and discrete continuous presheaves on compact Hausdorff spaces -/
abbrev JBLocalConstantPresheaf : Type _ := Type 1
noncomputable abbrev JBLocalConstantPresheafProperty (x : JBLocalConstantPresheaf) : Prop := by
  let S := x
  exact let e := CompHausLike.LocallyConstant.functorToPresheavesIso.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp) S; e.hom ≫ e.inv = 𝟙 _
/-- the comparison between locally constant and represented sheaves on compact Hausdorff spaces -/
abbrev JBLocalConstantDiscrete : Type _ := Type 1
noncomputable abbrev JBLocalConstantDiscreteProperty (x : JBLocalConstantDiscrete) : Prop := by
  let S := x
  exact let e := (CompHausLike.LocallyConstant.functorIso.{0,1} (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)).app S; e.inv ≫ e.hom = 𝟙 ((topCatToSheafCompHausLike (fun _ => True) (fun _ _ _ => ((CompHaus.effectiveEpi_tfae _).out 1 3).mp)).obj (TopCat.discrete.obj S))
end JBLocalConstantContinuityModels
section
open CategoryTheory CategoryTheory.Limits
/-- A filtered system of modules with colimits of the scalars and additive groups, and a scalar and section at a common object. -/
structure ColimitScalarContext (X : Type) [SmallCategory X] where
  [cof : IsCofiltered X]
  [small : InitiallySmall.{0} X]
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  cR : Cocone R
  cM : Cocone M.presheaf
  hR : IsColimit cR
  hM : IsColimit cM
  U : Xᵒᵖ
  r : R.obj U
  m : M.obj U
/-- Marked local scalar multiple. -/
noncomputable abbrev ColimitScalarPair (X : Type) [SmallCategory X] : Type 1 :=
  ColimitScalarContext X
/-- Value in the module colimit. -/
noncomputable abbrev ColimitScalarResult (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ColimitScalarContext X, PresheafOfModules.ModuleColimit (M := d.M) d.hR d.hM
noncomputable abbrev ColimitScalarAfter {X : Type} [SmallCategory X] (x : ColimitScalarPair X) : ColimitScalarResult X := letI := x.cof; letI := x.small; ⟨x,PresheafOfModules.ModuleColimit.ιR x.cR (U := x.U) x.r • PresheafOfModules.ModuleColimit.ιM (M := x.M) (hcR := x.hR) (hcM := x.hM) (U := x.U) x.m⟩
noncomputable abbrev ColimitScalarBefore {X : Type} [SmallCategory X] (x : ColimitScalarPair X) : ColimitScalarResult X := letI := x.cof; letI := x.small; ⟨x,PresheafOfModules.ModuleColimit.ιM (M := x.M) (hcR := x.hR) (hcM := x.hM) (U := x.U) (x.r • x.m)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A map of filtered systems of modules with a marked local section. -/
structure ColimitMorphismContext (X : Type) [SmallCategory X] where
  [cof : IsCofiltered X]
  [small : InitiallySmall.{0} X]
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  cR : Cocone R
  cM : Cocone M.presheaf
  hR : IsColimit cR
  hM : IsColimit cM
  N : PresheafOfModules.{0} R
  cN : Cocone N.presheaf
  hN : IsColimit cN
  f : M ⟶ N
  U : Xᵒᵖ
  m : M.obj U
/-- Marked map of filtered systems of modules. -/
noncomputable abbrev ColimitMorphInput (X : Type) [SmallCategory X] : Type 1 :=
  ColimitMorphismContext X
/-- Element of the target module colimit. -/
noncomputable abbrev ColimitMorphResult (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ColimitMorphismContext X, PresheafOfModules.ModuleColimit (M := d.N) d.hR d.hN
noncomputable abbrev ColimitMorphismAfter {X : Type} [SmallCategory X] (x : ColimitMorphInput X) : ColimitMorphResult X := letI := x.cof; letI := x.small; ⟨x,PresheafOfModules.ModuleColimit.map (M := x.M) (M' := x.N) x.hR x.hM x.hN x.f (PresheafOfModules.ModuleColimit.ιM (M := x.M) (hcR := x.hR) (hcM := x.hM) (U := x.U) x.m)⟩
noncomputable abbrev ColimitMorphismBefore {X : Type} [SmallCategory X] (x : ColimitMorphInput X) : ColimitMorphResult X := letI := x.cof; letI := x.small; ⟨x,PresheafOfModules.ModuleColimit.ιM (M := x.N) (hcR := x.hR) (hcM := x.hN) (U := x.U) (x.f.app _ x.m)⟩
end
section
open CategoryTheory
/-- A module sheaf and an arrow between the bases of two slice sites. -/
structure SliceModuleComparisonData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  M : SheafOfModules.{0} R
  U : X
  V : X
  f : U ⟶ V
/-- Module sheaf marked by an arrow. -/
noncomputable abbrev SliceModuleInput (X : Type) [SmallCategory X] : Type 1 :=
  SliceModuleComparisonData X
/-- Module sheaf over the source slice. -/
noncomputable abbrev SliceModuleValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SliceModuleComparisonData X, SheafOfModules.{0} (d.R.over d.U)
/-- Isomorphism of module sheaves over the source slice. -/
noncomputable abbrev SliceModuleIso (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SliceModuleComparisonData X, Σ M N : SheafOfModules.{0} (d.R.over d.U), M ≅ N
noncomputable abbrev SliceModuleDirect {X : Type} [SmallCategory X] (x : SliceModuleInput X) : SliceModuleValue X := ⟨x,SheafOfModules.over x.M x.U⟩
noncomputable abbrev SliceModuleIndirect {X : Type} [SmallCategory X] (x : SliceModuleInput X) : SliceModuleValue X := ⟨x,(SheafOfModules.overMap x.R x.f).obj ((SheafOfModules.overFunctor x.R x.V).obj x.M)⟩
noncomputable abbrev SliceModuleCompare {X : Type} [SmallCategory X] (x : SliceModuleInput X) : SliceModuleIso X := ⟨x,_,_,(SheafOfModules.overFunctorMap x.R x.f).app x.M⟩
noncomputable abbrev SliceModuleUnitCompare {X : Type} [SmallCategory X] (x : SliceModuleInput X) : SliceModuleIso X := ⟨x,_,_,SheafOfModules.overMapUnitIso (R := x.R) x.f⟩
noncomputable abbrev SliceModuleUnit {X : Type} [SmallCategory X] (x : SliceModuleInput X) : SliceModuleValue X := ⟨x,SheafOfModules.unit (x.R.over x.U)⟩
noncomputable abbrev SliceModuleSource {X : Type} [SmallCategory X] (x : SliceModuleIso X) : SliceModuleValue X := ⟨x.1,x.2.1⟩
noncomputable abbrev SliceModuleTarget {X : Type} [SmallCategory X] (x : SliceModuleIso X) : SliceModuleValue X := ⟨x.1,x.2.2.1⟩
end
section JBSequentialRepresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a point of a sequential space -/
abbrev JBSequentialCounitPoint : Type _ := Σ X : Sequential.{0}, X.toTop
noncomputable abbrev JBSequentialCounitPointProperty (x : JBSequentialCounitPoint) : Prop := by
  rcases x with ⟨X,x⟩
  letI : TopologicalSpace (X.toTop.toLightCondSet.toTopCat : Type _) := X.toTop.toLightCondSet.toTopCat.str
  exact let e := (LightCondSet.sequentialAdjunctionHomeo X.toTop).toEquiv; e (e.symm x) = x
/-- a continuous map between sequential spaces -/
abbrev JBSequentialCondMap : Type _ := Σ X Y : Sequential.{0}, X ⟶ Y
noncomputable abbrev JBSequentialCondMapProperty (x : JBSequentialCondMap) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact LightCondSet.fullyFaithfulSequentialToLightCondSet.preimage (LightCondSet.sequentialToLightCondSet.map g) = g
/-- a sequential space compared with its realization -/
abbrev JBSequentialCounit : Type _ := Sequential.{0}
noncomputable abbrev JBSequentialCounitProperty (x : JBSequentialCounit) : Prop := by
  let S := x
  exact (LightCondSet.sequentialAdjunctionCounitIso S).inv ≫ (LightCondSet.sequentialAdjunctionCounitIso S).hom = 𝟙 S
end JBSequentialRepresentationsModels
section JBCompactlyGeneratedRepresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a point of a compactly generated space -/
abbrev JBCompactlyGeneratedCounitPoint : Type _ := Σ X : CompactlyGenerated.{0,1}, X.toTop
noncomputable abbrev JBCompactlyGeneratedCounitPointProperty (x : JBCompactlyGeneratedCounitPoint) : Prop := by
  rcases x with ⟨X,x⟩
  letI : TopologicalSpace (X.toTop.toCondensedSet.toTopCat : Type _) := X.toTop.toCondensedSet.toTopCat.str
  exact let e := (CondensedSet.compactlyGeneratedAdjunctionCounitHomeo X.toTop).toEquiv; e (e.symm x) = x
/-- a continuous map between compactly generated spaces -/
abbrev JBCompactlyGeneratedCondMap : Type _ := Σ X Y : CompactlyGenerated.{0,1}, X ⟶ Y
noncomputable abbrev JBCompactlyGeneratedCondMapProperty (x : JBCompactlyGeneratedCondMap) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact CondensedSet.fullyFaithfulCompactlyGeneratedToCondensedSet.preimage (CondensedSet.compactlyGeneratedToCondensedSet.map g) = g
/-- a compactly generated space compared with its realization -/
abbrev JBCompactlyGeneratedCounit : Type _ := CompactlyGenerated.{0,1}
noncomputable abbrev JBCompactlyGeneratedCounitProperty (x : JBCompactlyGeneratedCounit) : Prop := by
  let S := x
  exact (CondensedSet.compactlyGeneratedAdjunctionCounitIso S).inv ≫ (CondensedSet.compactlyGeneratedAdjunctionCounitIso S).hom = 𝟙 S
end JBCompactlyGeneratedRepresentationsModels
section JBDiscreteLightAdjunctionsModels
open CategoryTheory CategoryTheory.Limits
/-- a function into the underlying set of a light condensed set -/
abbrev JBDiscreteLightMap : Type _ := Σ X : Type, Σ Y : LightCondSet.{0}, X ⟶ LightCondSet.underlying.obj Y
noncomputable abbrev JBDiscreteLightMapProperty (x : JBDiscreteLightMap) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact let e := LightCondSet.discreteUnderlyingAdj.homEquiv X Y; e (e.symm f) = f
/-- a morphism from a discrete light condensed set -/
abbrev JBDiscreteLightRestriction : Type _ := Σ X : Type, Σ Y : LightCondSet.{0}, LightCondSet.discrete.obj X ⟶ Y
noncomputable abbrev JBDiscreteLightRestrictionProperty (x : JBDiscreteLightRestriction) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact let e := LightCondSet.discreteUnderlyingAdj.homEquiv X Y; e.symm (e f) = f
end JBDiscreteLightAdjunctionsModels
section JBCondensedSetLocalConstantsModels
open CategoryTheory CategoryTheory.Limits
/-- a function inducing a map between condensed sets of locally constant functions -/
abbrev JBCondensedSetConstantMap : Type _ := Σ X Y : Type 1, X ⟶ Y
noncomputable abbrev JBCondensedSetConstantMapProperty (x : JBCondensedSetConstantMap) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact CondensedSet.LocallyConstant.functorFullyFaithful.preimage (CondensedSet.LocallyConstant.functor.map g) = g
/-- a function with its induced condensed discrete comparison square -/
abbrev JBCondensedSetConstantSquare : Type _ := Σ X Y : Type 1, X ⟶ Y
noncomputable abbrev JBCondensedSetConstantSquareProperty (x : JBCondensedSetConstantSquare) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact let e := CondensedSet.LocallyConstant.iso; CondensedSet.LocallyConstant.functor.map g ≫ e.hom.app Y = e.hom.app X ≫ (Condensed.discrete (Type 1)).map g
/-- a linear map inducing a map between condensed modules of locally constant functions -/
abbrev JBCondensedSetConstantLinearMap : Type _ := Σ X Y : ModuleCat.{1} (ULift.{1} ℤ), X ⟶ Y
noncomputable abbrev JBCondensedSetConstantLinearMapProperty (x : JBCondensedSetConstantLinearMap) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact (CondensedMod.LocallyConstant.fullyFaithfulFunctor (ULift.{1} ℤ)).preimage ((CondensedMod.LocallyConstant.functor (ULift.{1} ℤ)).map g) = g
/-- an abelian group with its condensed discrete comparison -/
abbrev JBCondensedSetConstantModule : Type _ := ModuleCat.{1} (ULift.{1} ℤ)
noncomputable abbrev JBCondensedSetConstantModuleProperty (x : JBCondensedSetConstantModule) : Prop := by
  let S := x
  exact let e := (CondensedMod.LocallyConstant.functorIsoDiscrete (ULift.{1} ℤ)).app S ≪≫ CondensedMod.LocallyConstant.functorIsoDiscreteAux₂ (ULift.{1} ℤ) S; e.hom ≫ e.inv = 𝟙 _
end JBCondensedSetLocalConstantsModels
section JBLightCondSetLocalConstantsModels
open CategoryTheory CategoryTheory.Limits
/-- a function inducing a map between light condensed sets of locally constant functions -/
abbrev JBLightCondSetConstantMap : Type _ := Σ X Y : Type 0, X ⟶ Y
noncomputable abbrev JBLightCondSetConstantMapProperty (x : JBLightCondSetConstantMap) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact LightCondSet.LocallyConstant.functorFullyFaithful.preimage (LightCondSet.LocallyConstant.functor.map g) = g
/-- a function with its induced light condensed discrete comparison square -/
abbrev JBLightCondSetConstantSquare : Type _ := Σ X Y : Type 0, X ⟶ Y
noncomputable abbrev JBLightCondSetConstantSquareProperty (x : JBLightCondSetConstantSquare) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact let e := LightCondSet.LocallyConstant.iso; LightCondSet.LocallyConstant.functor.map g ≫ e.hom.app Y = e.hom.app X ≫ (LightCondensed.discrete (Type 0)).map g
/-- a linear map inducing a map between light condensed modules of locally constant functions -/
abbrev JBLightCondSetConstantLinearMap : Type _ := Σ X Y : ModuleCat.{0} ℤ, X ⟶ Y
noncomputable abbrev JBLightCondSetConstantLinearMapProperty (x : JBLightCondSetConstantLinearMap) : Prop := by
  rcases x with ⟨X,Y,g⟩
  exact (LightCondMod.LocallyConstant.fullyFaithfulFunctor ℤ).preimage ((LightCondMod.LocallyConstant.functor ℤ).map g) = g
/-- an abelian group with its light condensed discrete comparison -/
abbrev JBLightCondSetConstantModule : Type _ := ModuleCat.{0} ℤ
noncomputable abbrev JBLightCondSetConstantModuleProperty (x : JBLightCondSetConstantModule) : Prop := by
  let S := x
  exact let e := (LightCondMod.LocallyConstant.functorIsoDiscrete ℤ).app S ≪≫ LightCondMod.LocallyConstant.functorIsoDiscreteAux₂ ℤ S; e.hom ≫ e.inv = 𝟙 _
end JBLightCondSetLocalConstantsModels
section JBCondensedSetSheafExtensionModels
open CategoryTheory CategoryTheory.Limits
/-- a coherent sheaf of sets on Stonean spaces -/
abbrev JBCondensedSetStoneanExtension : Type _ := Sheaf (coherentTopology Stonean.{0}) (Type 1)
noncomputable abbrev JBCondensedSetStoneanExtensionProperty (x : JBCondensedSetStoneanExtension) : Prop := by
  let S := x
  exact Nonempty (S ≅ (Condensed.StoneanCompHaus.equivalence (Type 1)).inverse.obj (CondensedSet.ofSheafStonean S.obj))
/-- a coherent sheaf of sets on profinite spaces -/
abbrev JBCondensedSetProfiniteExtension : Type _ := Sheaf (coherentTopology Profinite.{0}) (Type 1)
noncomputable abbrev JBCondensedSetProfiniteExtensionProperty (x : JBCondensedSetProfiniteExtension) : Prop := by
  let S := x
  exact Nonempty (S ≅ (Condensed.ProfiniteCompHaus.equivalence (Type 1)).inverse.obj (CondensedSet.ofSheafProfinite S.obj (Condensed.equalizerCondition_profinite S)))
end JBCondensedSetSheafExtensionModels
section JBCondensedModSheafExtensionModels
open CategoryTheory CategoryTheory.Limits
/-- a coherent sheaf of abelian groups on Stonean spaces -/
abbrev JBCondensedModStoneanExtension : Type _ := Sheaf (coherentTopology Stonean.{0}) (ModuleCat.{1} (ULift.{1} ℤ))
noncomputable abbrev JBCondensedModStoneanExtensionProperty (x : JBCondensedModStoneanExtension) : Prop := by
  let S := x
  exact Nonempty (S ≅ (Condensed.StoneanCompHaus.equivalence (ModuleCat.{1} (ULift.{1} ℤ))).inverse.obj (CondensedMod.ofSheafStonean (ULift.{1} ℤ) S.obj))
/-- a coherent sheaf of abelian groups on profinite spaces -/
abbrev JBCondensedModProfiniteExtension : Type _ := Sheaf (coherentTopology Profinite.{0}) (ModuleCat.{1} (ULift.{1} ℤ))
noncomputable abbrev JBCondensedModProfiniteExtensionProperty (x : JBCondensedModProfiniteExtension) : Prop := by
  let S := x
  exact Nonempty (S ≅ (Condensed.ProfiniteCompHaus.equivalence (ModuleCat.{1} (ULift.{1} ℤ))).inverse.obj (CondensedMod.ofSheafProfinite (ULift.{1} ℤ) S.obj (Condensed.equalizerCondition_profinite S)))
end JBCondensedModSheafExtensionModels
section JBCondensedEqualizerConstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a condensed set represented by its underlying presheaf -/
abbrev JBCondensedSetRebuild : Type _ := CondensedSet.{0}
noncomputable abbrev JBCondensedSetRebuildProperty (x : JBCondensedSetRebuild) : Prop := by
  let S := x
  exact CondensedSet.ofSheafCompHaus S.obj (Condensed.equalizerCondition S) = S
/-- a condensed module represented by its underlying presheaf -/
abbrev JBCondensedModRebuild : Type _ := CondensedMod.{0} (ULift.{1} ℤ)
noncomputable abbrev JBCondensedModRebuildProperty (x : JBCondensedModRebuild) : Prop := by
  let S := x
  exact CondensedMod.ofSheafCompHaus (ULift.{1} ℤ) S.obj (Condensed.equalizerCondition S) = S
/-- a light condensed set represented by its underlying presheaf -/
abbrev JBLightCondSetRebuild : Type _ := LightCondSet.{0}
noncomputable abbrev JBLightCondSetRebuildProperty (x : JBLightCondSetRebuild) : Prop := by
  let S := x
  exact LightCondSet.ofSheafLightProfinite S.obj (LightCondensed.equalizerCondition S) = S
/-- a light condensed module represented by its underlying presheaf -/
abbrev JBLightCondModRebuild : Type _ := LightCondMod.{0} ℤ
noncomputable abbrev JBLightCondModRebuildProperty (x : JBLightCondModRebuild) : Prop := by
  let S := x
  exact LightCondMod.ofSheafLightProfinite ℤ S.obj (LightCondensed.equalizerCondition S) = S
/-- a light condensed abelian group represented by its underlying presheaf -/
abbrev JBLightCondAbRebuild : Type _ := LightCondAb
noncomputable abbrev JBLightCondAbRebuildProperty (x : JBLightCondAbRebuild) : Prop := by
  let S := x
  exact LightCondAb.ofSheafLightProfinite S.obj (LightCondensed.equalizerCondition S) = S
end JBCondensedEqualizerConstructionsModels
/-- a natural number to decompose into a double and a remainder -/
abbrev JBParityWitness : Type _ := ℕ
noncomputable abbrev JBParityWitnessProperty (x : JBParityWitness) : Prop := by
  let n := x
  exact let q := Nat.evenOddStrongRec (P := fun k => {a : ℕ // k = 2*a ∨ k = 2*a+1}) (fun a _ => ⟨a, Or.inl rfl⟩) (fun a _ => ⟨a, Or.inr rfl⟩) n; q.val = n / 2
/-- a point and a subset of the chain with five elements -/
abbrev JBFinDistrib : Type _ := Fin 5 × Set (Fin 5)
noncomputable abbrev JBFinDistribProperty (x : JBFinDistrib) : Prop := by
  rcases x with ⟨a,s⟩
  exact letI : CompleteDistribLattice (Fin 5) := .ofMinimalAxioms (Fintype.toCompleteDistribLatticeMinimalAxioms _); a ⊓ sSup s = ⨆ b ∈ s, a ⊓ b
/-- a binary operation and two equal pairs of natural numbers -/
abbrev JBProdTransport : Type _ := Σ _f : ℕ → ℕ → ℕ, Σ a b c d : ℕ, PLift (Prod.mk a b = Prod.mk c d)
noncomputable abbrev JBProdTransportProperty (x : JBProdTransport) : Prop := by
  rcases x with ⟨f,a,b,c,d,h⟩
  exact Prod.mk.injArrow h.down (P := ℕ) (fun _ _ => f a b) = f c d
/-- a binary operation and two equal pairs of natural numbers -/
abbrev JBPProdTransport : Type _ := Σ _f : ℕ → ℕ → ℕ, Σ a b c d : ℕ, PLift (PProd.mk a b = PProd.mk c d)
noncomputable abbrev JBPProdTransportProperty (x : JBPProdTransport) : Prop := by
  rcases x with ⟨f,a,b,c,d,h⟩
  exact PProd.mk.injArrow (congrArg (fun p : PProd ℕ ℕ => (p.1,p.2)) h.down) (P := ℕ) (fun _ _ => f a b) = f c d
/-- a natural state transition and an evaluation from its initial to its terminal state -/
abbrev JBTerminatingRun : Type _ := Σ f : ℕ → Option ℕ, Σ a b : ℕ, PLift (b ∈ StateTransition.eval f a)
noncomputable abbrev JBTerminatingRunProperty (x : JBTerminatingRun) : Prop := by
  rcases x with ⟨f,a,b,h⟩
  let g := fun x => (f x).getD x
  let count := StateTransition.evalInduction (C := fun x => {n : ℕ // g^[n] x = b}) h.down (fun x hx ih => by
    cases e : f x with
    | none =>
      exact ⟨0, Part.mem_unique (StateTransition.mem_eval.mpr ⟨Relation.ReflTransGen.refl,e⟩) hx⟩
    | some y =>
      obtain ⟨n,hn⟩ := ih y e
      exact ⟨n+1, by rw [Function.iterate_succ_apply]; simpa [g,e] using hn⟩)
  exact g^[count.val + 1] a = b
section
open CategoryTheory
/-- Assignment of presheaf generators. -/
noncomputable abbrev FreePresheafAssignment (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ F : Xᵒᵖ ⥤ Type, Σ G : PresheafOfModules.{0} R, Quiver.Hom F (G.presheaf ⋙ forget Ab)
/-- Linear map from a free module presheaf. -/
noncomputable abbrev FreePresheafLinear (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ F : Xᵒᵖ ⥤ Type, Σ G : PresheafOfModules.{0} R, Quiver.Hom ((PresheafOfModules.free R).obj F) G
noncomputable abbrev FreePresheafExtend {X : Type} [SmallCategory X] (x : FreePresheafAssignment X) : FreePresheafLinear X := ⟨x.1,x.2.1,x.2.2.1,PresheafOfModules.freeObjDesc (R := x.1) (G := x.2.2.1) x.2.2.2⟩
noncomputable abbrev FreePresheafRestrict {X : Type} [SmallCategory X] (x : FreePresheafLinear X) : FreePresheafAssignment X := ⟨x.1,x.2.1,x.2.2.1,PresheafOfModules.freeHomEquiv (R := x.1) (F := x.2.1) (G := x.2.2.1) x.2.2.2⟩
noncomputable abbrev FreePresheafAdjunct {X : Type} [SmallCategory X] (x : FreePresheafLinear X) : FreePresheafAssignment X := ⟨x.1,x.2.1,x.2.2.1,((PresheafOfModules.freeAdjunction x.1).homEquiv x.2.1 x.2.2.1) x.2.2.2⟩
end
section
open CategoryTheory
/-- Local element of a module presheaf. -/
noncomputable abbrev PresheafSectionElement (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, PresheafOfModules.Elements M
/-- Local element of a free Yoneda cover. -/
noncomputable abbrev YonedaCoverElement (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ U : Xᵒᵖ, ↥((PresheafOfModules.freeYonedaCoproduct M).obj U)
/-- Map from a free Yoneda summand. -/
noncomputable abbrev YonedaSummandMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ m : M.Elements, Quiver.Hom (PresheafOfModules.Elements.freeYoneda m) M
noncomputable abbrev YonedaLiftSection {X : Type} [SmallCategory X] (x : PresheafSectionElement X) : YonedaCoverElement X := ⟨x.1,x.2.1,x.2.2.1,PresheafOfModules.freeYonedaCoproductMk x.2.1 x.2.2⟩
noncomputable abbrev YonedaProjectSection {X : Type} [SmallCategory X] (x : YonedaCoverElement X) : PresheafSectionElement X := ⟨x.1,x.2.1,PresheafOfModules.elementsMk x.2.1 x.2.2.1 ((PresheafOfModules.fromFreeYonedaCoproduct x.2.1).app _ x.2.2.2)⟩
noncomputable abbrev YonedaCompositeMap {X : Type} [SmallCategory X] (x : PresheafSectionElement X) : YonedaSummandMap X := ⟨x.1,x.2.1,x.2.2,PresheafOfModules.ιFreeYonedaCoproduct x.2.1 x.2.2 ≫ PresheafOfModules.fromFreeYonedaCoproduct x.2.1⟩
noncomputable abbrev YonedaUniversalMap {X : Type} [SmallCategory X] (x : PresheafSectionElement X) : YonedaSummandMap X := ⟨x.1,x.2.1,x.2.2,PresheafOfModules.Elements.fromFreeYoneda x.2.2⟩
end
section
open CategoryTheory
/-- Flag of two module subpresheaves. -/
noncomputable abbrev ModulePresheafFlag (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ N : M.Submodule, {P : M.Submodule // N ≤ P}
/-- Map from a module subpresheaf to its ambient presheaf. -/
noncomputable abbrev ModulePresheafEmbedding (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ N : M.Submodule, Quiver.Hom N.toPresheafOfModules M
noncomputable abbrev ModulePresheafSmallerInclusion {X : Type} [SmallCategory X] (x : ModulePresheafFlag X) : ModulePresheafEmbedding X := ⟨x.1,x.2.1,x.2.2.1,PresheafOfModules.Submodule.ι x.2.2.1⟩
noncomputable abbrev ModulePresheafCompositeInclusion {X : Type} [SmallCategory X] (x : ModulePresheafFlag X) : ModulePresheafEmbedding X := ⟨x.1,x.2.1,x.2.2.1,PresheafOfModules.Submodule.homOfLE x.2.2.2.property ≫ PresheafOfModules.Submodule.ι x.2.2.2.val⟩
/-- Module subpresheaf at a chosen object. -/
noncomputable abbrev ModulePresheafAtObject (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, M.Submodule × Xᵒᵖ
/-- Subset of sections at a chosen object. -/
noncomputable abbrev ModulePresheafSectionSubset (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ U : Xᵒᵖ, Set ↥(M.obj U)
noncomputable abbrev ModulePresheafSubfunctorValue {X : Type} [SmallCategory X] (x : ModulePresheafAtObject X) : ModulePresheafSectionSubset X := ⟨x.1,x.2.1,x.2.2.2,(PresheafOfModules.Submodule.toSubfunctor x.2.2.1).obj x.2.2.2⟩
noncomputable abbrev ModulePresheafSubset {X : Type} [SmallCategory X] (x : ModulePresheafAtObject X) : ModulePresheafSectionSubset X := ⟨x.1,x.2.1,x.2.2.2,↑(x.2.2.1.obj x.2.2.2)⟩
end
section
open CategoryTheory
/-- Module sheaf map after a map from the unit. -/
noncomputable abbrev SheafSectionComposite (X : Type) [SmallCategory X] : Type 1 :=
  Σ J : GrothendieckTopology X, Σ R : Sheaf J RingCat.{0}, Σ M N : SheafOfModules.{0} R, Quiver.Hom (SheafOfModules.unit R) M × Quiver.Hom M N
/-- Global section over a ringed site. -/
noncomputable abbrev RingedGlobalSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ J : GrothendieckTopology X, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, SheafOfModules.sections M
noncomputable abbrev SectionFromComposite {X : Type} [SmallCategory X] (x : SheafSectionComposite X) : RingedGlobalSection X := ⟨x.1,x.2.1,x.2.2.2.1,SheafOfModules.unitHomEquiv x.2.2.2.1 (x.2.2.2.2.1 ≫ x.2.2.2.2.2)⟩
noncomputable abbrev SectionViaMap {X : Type} [SmallCategory X] (x : SheafSectionComposite X) : RingedGlobalSection X := ⟨x.1,x.2.1,x.2.2.2.1,SheafOfModules.sectionsMap x.2.2.2.2.2 (SheafOfModules.unitHomEquiv x.2.2.1 x.2.2.2.2.1)⟩
noncomputable abbrev SectionViaFunctor {X : Type} [SmallCategory X] (x : SheafSectionComposite X) : RingedGlobalSection X := ⟨x.1,x.2.1,x.2.2.2.1,(SheafOfModules.sectionsFunctor (R := x.2.1)).map x.2.2.2.2.2 (SheafOfModules.unitHomEquiv x.2.2.1 x.2.2.2.2.1)⟩
end
section
open CategoryTheory
/-- Compatible ring and additive sheafification maps and a target sheaf of modules. -/
structure ModuleSheafificationContext (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R₀ : Xᵒᵖ ⥤ RingCat.{0}
  R : Sheaf J RingCat.{0}
  M : PresheafOfModules.{0} R₀
  A : Sheaf J AddCommGrpCat.{0}
  α : R₀ ⟶ R.obj
  φ : M.presheaf ⟶ A.obj
  [ai : Presheaf.IsLocallyInjective J α]
  [asu : Presheaf.IsLocallySurjective J α]
  [pi : Presheaf.IsLocallyInjective J φ]
  [ps : Presheaf.IsLocallySurjective J φ]
  [w : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  N : SheafOfModules.{0} R
/-- Module map before sheafification. -/
noncomputable abbrev ModuleExtensionBefore (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ModuleSheafificationContext X, Quiver.Hom d.M ((PresheafOfModules.restrictScalars d.α).obj d.N.val)
/-- Module map out of a sheafification. -/
noncomputable abbrev ModuleExtensionAfter (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ModuleSheafificationContext X, letI := d.ai; letI := d.asu; letI := d.pi; letI := d.ps; Quiver.Hom (PresheafOfModules.sheafify (R := d.R) (M₀ := d.M) (A := d.A) d.α d.φ) d.N
noncomputable abbrev ModuleUniversalExtension {X : Type} [SmallCategory X] (x : ModuleExtensionBefore X) : ModuleExtensionAfter X := let d := x.1; letI := d.ai; letI := d.asu; letI := d.pi; letI := d.ps; letI := d.w; ⟨d,(PresheafOfModules.sheafifyHomEquiv (F := d.N) (R := d.R) (M₀ := d.M) (A := d.A) d.α d.φ).symm x.2⟩
noncomputable abbrev ModuleUniversalRestriction {X : Type} [SmallCategory X] (x : ModuleExtensionAfter X) : ModuleExtensionBefore X := let d := x.1; letI := d.ai; letI := d.asu; letI := d.pi; letI := d.ps; letI := d.w; ⟨d,(PresheafOfModules.sheafifyHomEquiv (F := d.N) (R := d.R) (M₀ := d.M) (A := d.A) d.α d.φ) x.2⟩
noncomputable abbrev ModulePresheafRestriction {X : Type} [SmallCategory X] (x : ModuleExtensionAfter X) : ModuleExtensionBefore X := let d := x.1; letI := d.ai; letI := d.asu; letI := d.pi; letI := d.ps; letI := d.w; ⟨d,(PresheafOfModules.sheafifyHomEquiv' (F := d.N.val) (R := d.R) (M₀ := d.M) (A := d.A) d.α d.φ d.N.isSheaf) x.2.val⟩
end
section
open CategoryTheory
/-- A naturality square together with an element at its source. -/
structure ModuleRestrictionContext (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  M : PresheafOfModulesOfCommRing.{0} R
  N : PresheafOfModulesOfCommRing.{0} R
  f : M ⟶ N
  U : Xᵒᵖ
  V : Xᵒᵖ
  g : U ⟶ V
  m : M.obj U
/-- Marked naturality square of module presheaves. -/
noncomputable abbrev ModuleRestrictionInput (X : Type) [SmallCategory X] : Type 1 :=
  ModuleRestrictionContext X
/-- Target section of a marked naturality square. -/
noncomputable abbrev ModuleRestrictionOutput (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ModuleRestrictionContext X, ↥(d.N.obj d.V)
noncomputable abbrev ModuleRestrictFirst {X : Type} [SmallCategory X] (x : ModuleRestrictionInput X) : ModuleRestrictionOutput X := ⟨x,PresheafOfModules.Hom.app' (R := x.R) (M₁ := x.M) (M₂ := x.N) x.f x.V (PresheafOfModules.restrictₛₗ x.M x.g x.m)⟩
noncomputable abbrev ModuleApplyFirst {X : Type} [SmallCategory X] (x : ModuleRestrictionInput X) : ModuleRestrictionOutput X := ⟨x,PresheafOfModules.restrictₛₗ x.N x.g (PresheafOfModules.Hom.app' (R := x.R) (M₁ := x.M) (M₂ := x.N) x.f x.U x.m)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A filtered system of modules with colimits of the scalars and additive groups. -/
structure ModuleColimitMapping (X : Type) [SmallCategory X] where
  [cof : IsCofiltered X]
  [small : InitiallySmall.{0} X]
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  cR : Cocone R
  cM : Cocone M.presheaf
  hR : IsColimit cR
  hM : IsColimit cM
  N : ModuleCat.{0} cR.pt
/-- Map from a filtered module colimit. -/
noncomputable abbrev ModuleColimitLinearMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ModuleColimitMapping X, letI := d.cof; letI := d.small; Quiver.Hom (ModuleCat.of d.cR.pt (PresheafOfModules.ModuleColimit (M := d.M) d.hR d.hM)) d.N
/-- Compatible system of maps to a fixed module. -/
noncomputable abbrev ModuleColimitConeMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ModuleColimitMapping X, letI := d.cof; letI := d.small; Quiver.Hom d.M ((PresheafOfModules.constFunctor d.cR).obj d.N)
noncomputable abbrev ModuleColimitRestriction {X : Type} [SmallCategory X] (x : ModuleColimitLinearMap X) : ModuleColimitConeMap X := let d := x.1; letI := d.cof; letI := d.small; ⟨d,(PresheafOfModules.ModuleColimit.homEquiv (M := d.M) (N := d.N) d.hR d.hM) x.2⟩
noncomputable abbrev ModuleColimitExtension {X : Type} [SmallCategory X] (x : ModuleColimitConeMap X) : ModuleColimitLinearMap X := let d := x.1; letI := d.cof; letI := d.small; ⟨d,(PresheafOfModules.ModuleColimit.homEquiv (M := d.M) (N := d.N) d.hR d.hM).symm x.2⟩
end
/-- a branching family and a well founded tree -/
abbrev JBWTreeFold : Type _ := Σ B : ℕ → Type, WType B
noncomputable abbrev JBWTreeFoldProperty (x : JBWTreeFold) : Prop := by
  rcases x with ⟨B,t⟩
  exact WType.elim (WType B) WType.ofSigma t = t
/-- a floating point configuration and a sign -/
abbrev JBFloatSignTest : Type _ := FP.FloatCfg × Bool
noncomputable abbrev JBFloatSignTestProperty (x : JBFloatSignTest) : Prop := by
  rcases x with ⟨c,b⟩
  exact letI := c; (FP.Float.zero b).sign = b
/-- a computation step and current state -/
abbrev JBComputationTransition : Type _ := (ℕ → ℕ ⊕ ℕ) × ℕ
noncomputable abbrev JBComputationTransitionProperty (x : JBComputationTransition) : Prop := by
  rcases x with ⟨f,x⟩
  exact (Computation.Corec.f f (.inr x)).1 = none ↔ ∃ y, f x = .inr y
/-- a sequence generator and current state -/
abbrev JBSequenceTransition : Type _ := (ℕ → Option (ℕ × ℕ)) × ℕ
noncomputable abbrev JBSequenceTransitionProperty (x : JBSequenceTransition) : Prop := by
  rcases x with ⟨f,x⟩
  exact (Stream'.Seq.Corec.f f (some x)).1 = none ↔ f x = none
/-- a base integer and a nonnegative offset -/
abbrev JBIntegerRecursionCount : Type _ := ℤ × ℕ
noncomputable abbrev JBIntegerRecursionCountProperty (x : JBIntegerRecursionCount) : Prop := by
  rcases x with ⟨b,n⟩
  exact Int.inductionOn'.pos (motive := fun _ => ℕ) b 0 (fun _ _ k => k+1) n = n ∧ Int.inductionOn'.neg (motive := fun _ => ℕ) b 0 (fun _ _ k => k+1) n = n+1
/-- a coordinate with two families of maps and an input -/
abbrev JBProjectionComposition : Type _ := Σ n : ℕ, Fin2 n × (Fin2 n → ℕ → ℕ) × (Fin2 n → ℕ → ℕ) × ℕ
noncomputable abbrev JBProjectionCompositionProperty (x : JBProjectionComposition) : Prop := by
  rcases x with ⟨n,i,f,g,x⟩
  exact let v : TypeVec n := fun _ => ℕ; MvQPF.Prj.map i (α := v) (β := v) g (MvQPF.Prj.map i (α := v) (β := v) f x) = g i (f i x)
section JBLightProfiniteRepresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous map between light profinite spaces -/
abbrev JBLightProfiniteMap : Type _ := Σ X Y : LightProfinite.{0}, X ⟶ Y
noncomputable abbrev JBLightProfiniteMapProperty (x : JBLightProfiniteMap) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact lightProfiniteToLightCondSetFullyFaithful.preimage (lightProfiniteToLightCondSet.map f : X.toCondensed ⟶ Y.toCondensed) = f
/-- a light profinite space compared with its underlying topological space -/
abbrev JBLightProfiniteComparison : Type _ := LightProfinite.{0}
noncomputable abbrev JBLightProfiniteComparisonProperty (x : JBLightProfiniteComparison) : Prop := by
  let S := x
  exact (lightProfiniteToLightCondSetIsoTopCatToLightCondSet.app S).hom ≫ (lightProfiniteToLightCondSetIsoTopCatToLightCondSet.app S).inv = 𝟙 S.toCondensed
end JBLightProfiniteRepresentationsModels
section JBCondensedSetTrianglesModels
open CategoryTheory CategoryTheory.Limits
/-- a condensed set with its topological realization -/
abbrev JBCondensedSetTriangle : Type _ := CondensedSet.{0}
noncomputable abbrev JBCondensedSetTriangleProperty (x : JBCondensedSetTriangle) : Prop := by
  let S := x
  exact CondensedSet.toTopCatMap (CondensedSet.topCatAdjunctionUnit S) ≫ CondensedSet.topCatAdjunctionCounit S.toTopCat = 𝟙 S.toTopCat
/-- a space compared with the realization of its condensed set -/
abbrev JBCondensedSetPoints : Type _ := TopCat.{1}
noncomputable abbrev JBCondensedSetPointsProperty (x : JBCondensedSetPoints) : Prop := by
  let S := x
  exact Function.Bijective (CondensedSet.topCatAdjunctionCounit S)
end JBCondensedSetTrianglesModels
section JBLightCondSetTrianglesModels
open CategoryTheory CategoryTheory.Limits
/-- a light condensed set with its topological realization -/
abbrev JBLightCondSetTriangle : Type _ := LightCondSet.{0}
noncomputable abbrev JBLightCondSetTriangleProperty (x : JBLightCondSetTriangle) : Prop := by
  let S := x
  exact LightCondSet.toTopCatMap (LightCondSet.topCatAdjunctionUnit S) ≫ LightCondSet.topCatAdjunctionCounit S.toTopCat = 𝟙 S.toTopCat
/-- a space compared with the realization of its light condensed set -/
abbrev JBLightCondSetPoints : Type _ := TopCat.{0}
noncomputable abbrev JBLightCondSetPointsProperty (x : JBLightCondSetPoints) : Prop := by
  let S := x
  exact Function.Bijective (LightCondSet.topCatAdjunctionCounit S)
end JBLightCondSetTrianglesModels
section JBSolidificationNaturalityModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous map between profinite spaces with the solidification maps on free condensed abelian groups -/
abbrev JBSolidificationSquare : Type _ := Σ X Y : Profinite.{0}, X ⟶ Y
noncomputable abbrev JBSolidificationSquareProperty (x : JBSolidificationSquare) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact (Condensed.profiniteFree (ULift.{1} ℤ)).map f ≫ (Condensed.profiniteSolidification (ULift.{1} ℤ)).app Y = (Condensed.profiniteSolidification (ULift.{1} ℤ)).app X ≫ (Condensed.profiniteSolid (ULift.{1} ℤ)).map f
/-- a finite set map and the right Kan extension counit for free condensed abelian groups -/
abbrev JBSolidCounitSquare : Type _ := Σ X Y : FintypeCat.{0}, X ⟶ Y
noncomputable abbrev JBSolidCounitSquareProperty (x : JBSolidCounitSquare) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact (Condensed.profiniteSolid (ULift.{1} ℤ)).map (FintypeCat.toProfinite.map f) ≫ (Condensed.profiniteSolidCounit (ULift.{1} ℤ)).app Y = (Condensed.profiniteSolidCounit (ULift.{1} ℤ)).app X ≫ (Condensed.finFree (ULift.{1} ℤ)).map f
end JBSolidificationNaturalityModels
section JBCondensedRepresentableMapsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of condensed sets represented by compact Hausdorff spaces -/
abbrev JBCompHausCondMap : Type _ := Σ X Y : CompHaus.{0}, X.toCondensed ⟶ Y.toCondensed
noncomputable abbrev JBCompHausCondMapProperty (x : JBCompHausCondMap) : Prop := by
  rcases x with ⟨X,Y,h⟩
  exact ∃ f : X ⟶ Y, compHausToCondensed.map f = h
/-- a morphism of condensed sets represented by profinite spaces -/
abbrev JBProfiniteCondMap : Type _ := Σ X Y : Profinite.{0}, X.toCondensed ⟶ Y.toCondensed
noncomputable abbrev JBProfiniteCondMapProperty (x : JBProfiniteCondMap) : Prop := by
  rcases x with ⟨X,Y,h⟩
  exact ∃ f : X ⟶ Y, profiniteToCondensed.map f = h
/-- a morphism of condensed sets represented by Stonean spaces -/
abbrev JBStoneanCondMap : Type _ := Σ X Y : Stonean.{0}, X.toCondensed ⟶ Y.toCondensed
noncomputable abbrev JBStoneanCondMapProperty (x : JBStoneanCondMap) : Prop := by
  rcases x with ⟨X,Y,h⟩
  exact ∃ f : X ⟶ Y, stoneanToCondensed.map f = h
end JBCondensedRepresentableMapsModels
section JBCondensedSiteComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of sets on the target of the profinite comparison -/
abbrev JBSiteProfiniteCompHaus : Type _ := CondensedSet.{0}
noncomputable abbrev JBSiteProfiniteCompHausProperty (x : JBSiteProfiniteCompHaus) : Prop := by
  let S := x
  exact let e := (Condensed.ProfiniteCompHaus.equivalence (Type 1)).counitIso.app S; e.hom ≫ e.inv = 𝟙 _
/-- a sheaf of sets on the target of the Stonean comparison -/
abbrev JBSiteStoneanCompHaus : Type _ := CondensedSet.{0}
noncomputable abbrev JBSiteStoneanCompHausProperty (x : JBSiteStoneanCompHaus) : Prop := by
  let S := x
  exact let e := (Condensed.StoneanCompHaus.equivalence (Type 1)).counitIso.app S; e.hom ≫ e.inv = 𝟙 _
/-- a sheaf of sets on the target of the Stonean to profinite comparison -/
abbrev JBSiteStoneanProfinite : Type _ := Sheaf (coherentTopology Profinite.{0}) (Type 1)
noncomputable abbrev JBSiteStoneanProfiniteProperty (x : JBSiteStoneanProfinite) : Prop := by
  let S := x
  exact let e := (Condensed.StoneanProfinite.equivalence (Type 1)).counitIso.app S; e.hom ≫ e.inv = 𝟙 _
end JBCondensedSiteComparisonsModels
section JBLightModulePointsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a morphism from the tensor product of a light condensed abelian group with a free group on a light profinite space -/
abbrev JBLightTensorMap : Type _ := Σ A B : LightCondMod.{0} ℤ, Σ S : LightProfinite.{0}, (A ⊗ ((LightCondensed.free ℤ).obj S.toCondensed)) ⟶ B
noncomputable abbrev JBLightTensorMapProperty (x : JBLightTensorMap) : Prop := by
  rcases x with ⟨A,B,S,f⟩
  exact (LightCondensed.ihomPoints ℤ A B S) ((LightCondensed.ihomPoints ℤ A B S).symm f) = f
/-- a morphism of light condensed abelian groups -/
abbrev JBLightSmallMap : Type _ := Σ A B : LightCondMod.{0} ℤ, A ⟶ B
noncomputable abbrev JBLightSmallMapProperty (x : JBLightSmallMap) : Prop := by
  rcases x with ⟨A,B,f⟩
  exact let e := (LightCondensed.equivSmall (ModuleCat ℤ)).fullyFaithfulFunctor.homEquiv (X := A) (Y := B); e.symm (e f) = f
end JBLightModulePointsModels
/-- Bilinear map of semimodules. -/
noncomputable abbrev BilinearSemimoduleDatum (R : Type) [CommSemiring R] : Type 1 :=
  Σ M N P : SemimoduleCat.{0} R, ↥M →ₗ[R] ↥N →ₗ[R] ↥P
/-- Morphism into a semimodule of homomorphisms. -/
noncomputable abbrev CurriedSemimoduleDatum (R : Type) [CommSemiring R] : Type 1 :=
  Σ M N P : SemimoduleCat.{0} R, Quiver.Hom M (SemimoduleCat.of R (Quiver.Hom N P))
noncomputable abbrev SemimoduleBilinearCurry {R : Type} [CommSemiring R] (x : BilinearSemimoduleDatum R) : CurriedSemimoduleDatum R := ⟨x.1,x.2.1,x.2.2.1,SemimoduleCat.ofHom₂ x.2.2.2⟩
noncomputable abbrev SemimoduleBilinearUncurry {R : Type} [CommSemiring R] (x : CurriedSemimoduleDatum R) : BilinearSemimoduleDatum R := ⟨x.1,x.2.1,x.2.2.1,SemimoduleCat.Hom.hom₂ x.2.2.2⟩
noncomputable abbrev MonDiagramTimesOne {X : Type} [SmallCategory X] (x : MonDiagramTerm X) : MonDiagramTerm X := ⟨x.1, .mul x.2 .one⟩
noncomputable abbrev MonDiagramCongruent {X : Type} [SmallCategory X] (y x : MonDiagramTerm X) : Prop := ∃ h : x.1 = y.1, MonCat.Colimits.Relation y.1 (h ▸ x.2) y.2
noncomputable abbrev RingDiagramTimesOne {X : Type} [SmallCategory X] (x : RingDiagramTerm X) : RingDiagramTerm X := ⟨x.1, .mul x.2 .one⟩
noncomputable abbrev RingDiagramCongruent {X : Type} [SmallCategory X] (y x : RingDiagramTerm X) : Prop := ∃ h : x.1 = y.1, RingCat.Colimits.Relation y.1 (h ▸ x.2) y.2
noncomputable abbrev CommRingDiagramTimesOne {X : Type} [SmallCategory X] (x : CommRingDiagramTerm X) : CommRingDiagramTerm X := ⟨x.1, .mul x.2 .one⟩
noncomputable abbrev CommRingDiagramCongruent {X : Type} [SmallCategory X] (y x : CommRingDiagramTerm X) : Prop := ∃ h : x.1 = y.1, CommRingCat.Colimits.Relation y.1 (h ▸ x.2) y.2
section
open CategoryTheory
/-- Marked sheaf of modules. -/
noncomputable abbrev MarkedModuleSheaf (X : Type) [SmallCategory X] : Type 1 :=
  Σ J : GrothendieckTopology X, Σ R : Sheaf J RingCat.{0}, SheafOfModules.{0} R × Xᵒᵖ
/-- Marked presheaf of modules. -/
noncomputable abbrev MarkedModulePresheaf (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, PresheafOfModules.{0} R × Xᵒᵖ
/-- Module of sections at a marked object. -/
noncomputable abbrev MarkedPresheafSectionValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, Σ U : Xᵒᵖ, ModuleCat.{0} (R.obj U)
/-- Additive group at a marked object. -/
noncomputable abbrev AdditiveSectionValue (X : Type) [SmallCategory X] : Type 1 :=
  Xᵒᵖ × AddCommGrpCat.{0}
noncomputable abbrev MarkedSheafUnderlying {X : Type} [SmallCategory X] (x : MarkedModuleSheaf X) : MarkedModulePresheaf X := ⟨x.2.1.obj,(SheafOfModules.forget x.2.1).obj x.2.2.1,x.2.2.2⟩
noncomputable abbrev MarkedSheafEvaluate {X : Type} [SmallCategory X] (x : MarkedModuleSheaf X) : MarkedPresheafSectionValue X := ⟨x.2.1.obj,x.2.2.2,(SheafOfModules.evaluation x.2.1 x.2.2.2).obj x.2.2.1⟩
noncomputable abbrev MarkedPresheafEvaluate {X : Type} [SmallCategory X] (x : MarkedModulePresheaf X) : MarkedPresheafSectionValue X := ⟨x.1,x.2.2,(PresheafOfModules.evaluation x.1 x.2.2).obj x.2.1⟩
noncomputable abbrev MarkedPresheafAdditive {X : Type} [SmallCategory X] (x : MarkedModulePresheaf X) : AdditiveSectionValue X := ⟨x.2.2,((PresheafOfModules.toPresheaf x.1).obj x.2.1).obj x.2.2⟩
noncomputable abbrev MarkedValueAdditive {X : Type} [SmallCategory X] (x : MarkedPresheafSectionValue X) : AdditiveSectionValue X := ⟨x.2.1,AddCommGrpCat.of ↥x.2.2⟩
end
section
open CategoryTheory
/-- A module sheaf and the continuous functor and map of rings for its direct image. -/
structure SheafTransportData (X : Type) [SmallCategory X] where
  Y : Type
  [cat : SmallCategory Y]
  J : GrothendieckTopology X
  K : GrothendieckTopology Y
  S : Sheaf J RingCat.{0}
  R : Sheaf K RingCat.{0}
  F : X ⥤ Y
  [c : Functor.IsContinuous F J K]
  φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R
  M : SheafOfModules.{0} R
/-- Direct image datum for modules. -/
noncomputable abbrev SheafTransport (X : Type) [SmallCategory X] : Type 1 :=
  SheafTransportData X
/-- Module sheaf over varying rings. -/
noncomputable abbrev RingedSiteModule (X : Type) [SmallCategory X] : Type 1 :=
  Σ J : GrothendieckTopology X, Σ R : Sheaf J RingCat.{0}, SheafOfModules.{0} R
/-- Module presheaf over a presheaf of rings. -/
noncomputable abbrev PresheafModuleOverRings (X : Type) [SmallCategory X] : Type 1 :=
  Σ R : Xᵒᵖ ⥤ RingCat.{0}, PresheafOfModules.{0} R
noncomputable abbrev TransportModuleDirect {X : Type} [SmallCategory X] (x : SheafTransport X) : RingedSiteModule X := letI := x.cat; letI := x.c; ⟨x.J,x.S,(SheafOfModules.pushforward (F := x.F) (R := x.R) x.φ).obj x.M⟩
noncomputable abbrev TransportModuleUnderlying {X : Type} [SmallCategory X] (x : RingedSiteModule X) : PresheafModuleOverRings X := ⟨x.2.1.obj,(SheafOfModules.forget x.2.1).obj x.2.2⟩
noncomputable abbrev TransportModulePreDirect {X : Type} [SmallCategory X] (x : SheafTransport X) : PresheafModuleOverRings X := letI := x.cat; letI := x.c; ⟨x.S.obj,(PresheafOfModules.pushforward (F := x.F) (R := x.R.obj) x.φ.hom).obj x.M.val⟩
end
section
open CategoryTheory
/-- A module sheaf and the continuous functor and map of rings for its inverse image. -/
structure SheafModuleInverseData (X : Type) [SmallCategory X] where
  Y : Type
  [cat : SmallCategory Y]
  J : GrothendieckTopology X
  K : GrothendieckTopology Y
  S : Sheaf J RingCat.{0}
  R : Sheaf K RingCat.{0}
  F : X ⥤ Y
  [c : Functor.IsContinuous F J K]
  φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R
  [adj : (SheafOfModules.pushforward.{0} (F := F) (R := R) φ).IsRightAdjoint]
  M : SheafOfModules.{0} S
/-- Pullback datum for module sheaves. -/
noncomputable abbrev SheafModuleInverse (X : Type) [SmallCategory X] : Type 1 :=
  SheafModuleInverseData X
/-- Module sheaf on the pullback side. -/
noncomputable abbrev SheafModuleInverseTarget (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SheafModuleInverseData X, letI := d.cat; SheafOfModules.{0} d.R
/-- Module sheaf on the original side. -/
noncomputable abbrev SheafModuleInverseSource (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SheafModuleInverseData X, SheafOfModules.{0} d.S
noncomputable abbrev SheafModuleInversePull {X : Type} [SmallCategory X] (x : SheafModuleInverse X) : SheafModuleInverseTarget X := letI := x.cat; letI := x.c; letI := x.adj; ⟨x,(SheafOfModules.pullback (F := x.F) (R := x.R) x.φ).obj x.M⟩
noncomputable abbrev SheafModuleInversePush {X : Type} [SmallCategory X] (x : SheafModuleInverseTarget X) : SheafModuleInverseSource X := let z := x; let x := z.1; letI := x.cat; letI := x.c; ⟨x,(SheafOfModules.pushforward (F := x.F) (R := x.R) x.φ).obj z.2⟩
noncomputable abbrev SheafModuleInverseUnitTarget {X : Type} [SmallCategory X] (x : SheafModuleInverse X) : SheafModuleInverseSource X := letI := x.cat; letI := x.c; letI := x.adj; ⟨x,(CategoryTheory.Arrow.mk ((SheafOfModules.pullbackPushforwardAdjunction.{0} (F := x.F) (R := x.R) x.φ).unit.app x.M)).right⟩
end
section
open CategoryTheory
/-- A module presheaf and the functor and map of rings for its inverse image. -/
structure PresheafModuleInverseData (X : Type) [SmallCategory X] where
  Y : Type
  [cat : SmallCategory Y]
  S : Xᵒᵖ ⥤ RingCat.{0}
  R : Yᵒᵖ ⥤ RingCat.{0}
  F : X ⥤ Y
  φ : S ⟶ F.op ⋙ R
  [adj : (PresheafOfModules.pushforward.{0} (F := F) (R := R) φ).IsRightAdjoint]
  M : PresheafOfModules.{0} S
/-- Pullback datum for module presheaves. -/
noncomputable abbrev PresheafModuleInverse (X : Type) [SmallCategory X] : Type 1 :=
  PresheafModuleInverseData X
/-- Module presheaf on the pullback side. -/
noncomputable abbrev PresheafModuleInverseTarget (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafModuleInverseData X, letI := d.cat; PresheafOfModules.{0} d.R
/-- Module presheaf on the original side. -/
noncomputable abbrev PresheafModuleInverseSource (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafModuleInverseData X, PresheafOfModules.{0} d.S
noncomputable abbrev PresheafModuleInversePull {X : Type} [SmallCategory X] (x : PresheafModuleInverse X) : PresheafModuleInverseTarget X := letI := x.cat; letI := x.adj; ⟨x,(PresheafOfModules.pullback (F := x.F) (R := x.R) x.φ).obj x.M⟩
noncomputable abbrev PresheafModuleInversePush {X : Type} [SmallCategory X] (x : PresheafModuleInverseTarget X) : PresheafModuleInverseSource X := let z := x; let x := z.1; letI := x.cat; ⟨x,(PresheafOfModules.pushforward (F := x.F) (R := x.R) x.φ).obj z.2⟩
noncomputable abbrev PresheafModuleInverseUnitTarget {X : Type} [SmallCategory X] (x : PresheafModuleInverse X) : PresheafModuleInverseSource X := letI := x.cat; letI := x.adj; ⟨x,(CategoryTheory.Arrow.mk ((PresheafOfModules.pullbackPushforwardAdjunction.{0} (F := x.F) (R := x.R) x.φ).unit.app x.M)).right⟩
end
/-- Polynomial over the generated field. -/
noncomputable abbrev GeneratedFieldPolynomial (K : Type) [Field K] : Type :=
  Σ f : RatFunc K, Polynomial (IntermediateField.adjoin K ({f} : Set (RatFunc K)))
noncomputable abbrev GeneratedFieldPolynomialOf {K : Type} [Field K] (d : RatFunc K) (x : GeneratedFieldPolynomial K) : Prop := x.1 = d
open IntermediateField.algebraAdjoinAdjoin in
noncomputable abbrev RationalIndeterminateRelation {K : Type} [Field K] (x : RatFunc K) : GeneratedFieldPolynomial K := ⟨x,RatFunc.minpolyX x (IntermediateField.adjoin K ({x} : Set (RatFunc K)))⟩
noncomputable abbrev ZeroOnIndeterminate {K : Type} [Field K] (x : GeneratedFieldPolynomial K) : Prop := Polynomial.aeval (RatFunc.X : RatFunc K) x.2 = 0
/-- Fraction marked by an intermediate field. -/
noncomputable abbrev RationalIntermediatePoint (K : Type) [Field K] : Type :=
  IntermediateField K (RatFunc K) × RatFunc K
/-- Element after adjoining the indeterminate. -/
noncomputable abbrev ReadjoinedRationalPoint (K : Type) [Field K] : Type :=
  Σ F : IntermediateField K (RatFunc K), ↥(IntermediateField.adjoin F ({RatFunc.X} : Set (RatFunc K)))
noncomputable abbrev ReadjoinFraction {K : Type} [Field K] (x : RationalIntermediatePoint K) : ReadjoinedRationalPoint K := ⟨x.1,(RatFunc.IntermediateField.adjoinXEquiv x.1).symm x.2⟩
noncomputable abbrev ForgetReadjunction {K : Type} [Field K] (x : ReadjoinedRationalPoint K) : RationalIntermediatePoint K := ⟨x.1,RatFunc.IntermediateField.adjoinXEquiv x.1 x.2⟩
/-- Transcendental evaluation datum. -/
noncomputable abbrev TranscendentalEvaluation (K L : Type) [Field K] [Field L] [Algebra K L] : Type :=
  {y : L // Transcendental K y} × RatFunc K
noncomputable abbrev TranscendentalEvaluationOf {L K : Type} [Field K] [Field L] [Algebra K L] (x : TranscendentalEvaluation K L) : L := (RatFunc.algEquivOfTranscendental x.1.val x.1.property x.2).val
noncomputable abbrev EvaluatedRationalQuotient {L K : Type} [Field K] [Field L] [Algebra K L] (x : TranscendentalEvaluation K L) : L := let d : {t : L // t ≠ 0} := ⟨Polynomial.aeval x.1.val x.2.denom, fun h => x.1.property ⟨_,x.2.denom_ne_zero,h⟩⟩; Polynomial.aeval x.1.val x.2.num / d.val
/-- Marked composite of commutative group homomorphisms. -/
noncomputable abbrev CommGrpCatMarkedComposite : Type 1 :=
  Σ A B C : CommGrpCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a commutative group object. -/
noncomputable abbrev CommGrpCatMarkedTarget : Type 1 :=
  Σ A : CommGrpCat.{0}, ↥A
noncomputable abbrev CommGrpCatMarkedCompositeDirect (x : CommGrpCatMarkedComposite) : CommGrpCatMarkedTarget := ⟨x.2.2.1,CommGrpCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev CommGrpCatMarkedCompositeSequential (x : CommGrpCatMarkedComposite) : CommGrpCatMarkedTarget := ⟨x.2.2.1,CommGrpCat.Hom.hom x.2.2.2.2.1 (CommGrpCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of commutative monoid homomorphisms. -/
noncomputable abbrev CommMonCatMarkedComposite : Type 1 :=
  Σ A B C : CommMonCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a commutative monoid object. -/
noncomputable abbrev CommMonCatMarkedTarget : Type 1 :=
  Σ A : CommMonCat.{0}, ↥A
noncomputable abbrev CommMonCatMarkedCompositeDirect (x : CommMonCatMarkedComposite) : CommMonCatMarkedTarget := ⟨x.2.2.1,CommMonCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev CommMonCatMarkedCompositeSequential (x : CommMonCatMarkedComposite) : CommMonCatMarkedTarget := ⟨x.2.2.1,CommMonCat.Hom.hom x.2.2.2.2.1 (CommMonCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of additive monoid homomorphisms. -/
noncomputable abbrev AddMonCatMarkedComposite : Type 1 :=
  Σ A B C : AddMonCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of an additive monoid object. -/
noncomputable abbrev AddMonCatMarkedTarget : Type 1 :=
  Σ A : AddMonCat.{0}, ↥A
noncomputable abbrev AddMonCatMarkedCompositeDirect (x : AddMonCatMarkedComposite) : AddMonCatMarkedTarget := ⟨x.2.2.1,AddMonCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev AddMonCatMarkedCompositeSequential (x : AddMonCatMarkedComposite) : AddMonCatMarkedTarget := ⟨x.2.2.1,AddMonCat.Hom.hom x.2.2.2.2.1 (AddMonCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of additive commutative monoid homomorphisms. -/
noncomputable abbrev AddCommMonCatMarkedComposite : Type 1 :=
  Σ A B C : AddCommMonCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of an additive commutative monoid object. -/
noncomputable abbrev AddCommMonCatMarkedTarget : Type 1 :=
  Σ A : AddCommMonCat.{0}, ↥A
noncomputable abbrev AddCommMonCatMarkedCompositeDirect (x : AddCommMonCatMarkedComposite) : AddCommMonCatMarkedTarget := ⟨x.2.2.1,AddCommMonCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev AddCommMonCatMarkedCompositeSequential (x : AddCommMonCatMarkedComposite) : AddCommMonCatMarkedTarget := ⟨x.2.2.1,AddCommMonCat.Hom.hom x.2.2.2.2.1 (AddCommMonCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of semigroup homomorphisms. -/
noncomputable abbrev SemigrpMarkedComposite : Type 1 :=
  Σ A B C : Semigrp.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a semigroup object. -/
noncomputable abbrev SemigrpMarkedTarget : Type 1 :=
  Σ A : Semigrp.{0}, ↥A
noncomputable abbrev SemigrpMarkedCompositeDirect (x : SemigrpMarkedComposite) : SemigrpMarkedTarget := ⟨x.2.2.1,Semigrp.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev SemigrpMarkedCompositeSequential (x : SemigrpMarkedComposite) : SemigrpMarkedTarget := ⟨x.2.2.1,Semigrp.Hom.hom x.2.2.2.2.1 (Semigrp.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of additive semigroup homomorphisms. -/
noncomputable abbrev AddSemigrpMarkedComposite : Type 1 :=
  Σ A B C : AddSemigrp.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of an additive semigroup object. -/
noncomputable abbrev AddSemigrpMarkedTarget : Type 1 :=
  Σ A : AddSemigrp.{0}, ↥A
noncomputable abbrev AddSemigrpMarkedCompositeDirect (x : AddSemigrpMarkedComposite) : AddSemigrpMarkedTarget := ⟨x.2.2.1,AddSemigrp.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev AddSemigrpMarkedCompositeSequential (x : AddSemigrpMarkedComposite) : AddSemigrpMarkedTarget := ⟨x.2.2.1,AddSemigrp.Hom.hom x.2.2.2.2.1 (AddSemigrp.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of magma homomorphisms. -/
noncomputable abbrev MagmaCatMarkedComposite : Type 1 :=
  Σ A B C : MagmaCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a magma object. -/
noncomputable abbrev MagmaCatMarkedTarget : Type 1 :=
  Σ A : MagmaCat.{0}, ↥A
noncomputable abbrev MagmaCatMarkedCompositeDirect (x : MagmaCatMarkedComposite) : MagmaCatMarkedTarget := ⟨x.2.2.1,MagmaCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev MagmaCatMarkedCompositeSequential (x : MagmaCatMarkedComposite) : MagmaCatMarkedTarget := ⟨x.2.2.1,MagmaCat.Hom.hom x.2.2.2.2.1 (MagmaCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of additive magma homomorphisms. -/
noncomputable abbrev AddMagmaCatMarkedComposite : Type 1 :=
  Σ A B C : AddMagmaCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of an additive magma object. -/
noncomputable abbrev AddMagmaCatMarkedTarget : Type 1 :=
  Σ A : AddMagmaCat.{0}, ↥A
noncomputable abbrev AddMagmaCatMarkedCompositeDirect (x : AddMagmaCatMarkedComposite) : AddMagmaCatMarkedTarget := ⟨x.2.2.1,AddMagmaCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev AddMagmaCatMarkedCompositeSequential (x : AddMagmaCatMarkedComposite) : AddMagmaCatMarkedTarget := ⟨x.2.2.1,AddMagmaCat.Hom.hom x.2.2.2.2.1 (AddMagmaCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of semiring homomorphisms. -/
noncomputable abbrev SemiRingCatMarkedComposite : Type 1 :=
  Σ A B C : SemiRingCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a semiring object. -/
noncomputable abbrev SemiRingCatMarkedTarget : Type 1 :=
  Σ A : SemiRingCat.{0}, ↥A
noncomputable abbrev SemiRingCatMarkedCompositeDirect (x : SemiRingCatMarkedComposite) : SemiRingCatMarkedTarget := ⟨x.2.2.1,SemiRingCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev SemiRingCatMarkedCompositeSequential (x : SemiRingCatMarkedComposite) : SemiRingCatMarkedTarget := ⟨x.2.2.1,SemiRingCat.Hom.hom x.2.2.2.2.1 (SemiRingCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of commutative semiring homomorphisms. -/
noncomputable abbrev CommSemiRingCatMarkedComposite : Type 1 :=
  Σ A B C : CommSemiRingCat.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a commutative semiring object. -/
noncomputable abbrev CommSemiRingCatMarkedTarget : Type 1 :=
  Σ A : CommSemiRingCat.{0}, ↥A
noncomputable abbrev CommSemiRingCatMarkedCompositeDirect (x : CommSemiRingCatMarkedComposite) : CommSemiRingCatMarkedTarget := ⟨x.2.2.1,CommSemiRingCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev CommSemiRingCatMarkedCompositeSequential (x : CommSemiRingCatMarkedComposite) : CommSemiRingCatMarkedTarget := ⟨x.2.2.1,CommSemiRingCat.Hom.hom x.2.2.2.2.1 (CommSemiRingCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of Boolean ring homomorphisms. -/
noncomputable abbrev BoolRingMarkedComposite : Type 1 :=
  Σ A B C : BoolRing.{0}, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a Boolean ring object. -/
noncomputable abbrev BoolRingMarkedTarget : Type 1 :=
  Σ A : BoolRing.{0}, ↥A
noncomputable abbrev BoolRingMarkedCompositeDirect (x : BoolRingMarkedComposite) : BoolRingMarkedTarget := ⟨x.2.2.1,BoolRing.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev BoolRingMarkedCompositeSequential (x : BoolRingMarkedComposite) : BoolRingMarkedTarget := ⟨x.2.2.1,BoolRing.Hom.hom x.2.2.2.2.1 (BoolRing.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of algebra homomorphisms. -/
noncomputable abbrev AlgCatMarkedComposite (R : Type) [CommRing R] : Type 1 :=
  Σ A B C : AlgCat.{0} R, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of an algebra object. -/
noncomputable abbrev AlgCatMarkedTarget (R : Type) [CommRing R] : Type 1 :=
  Σ A : AlgCat.{0} R, ↥A
noncomputable abbrev AlgCatMarkedCompositeDirect {R : Type} [CommRing R] (x : AlgCatMarkedComposite R) : AlgCatMarkedTarget R := ⟨x.2.2.1,AlgCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev AlgCatMarkedCompositeSequential {R : Type} [CommRing R] (x : AlgCatMarkedComposite R) : AlgCatMarkedTarget R := ⟨x.2.2.1,AlgCat.Hom.hom x.2.2.2.2.1 (AlgCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of commutative algebra homomorphisms. -/
noncomputable abbrev CommAlgCatMarkedComposite (R : Type) [CommRing R] : Type 1 :=
  Σ A B C : CommAlgCat.{0} R, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a commutative algebra object. -/
noncomputable abbrev CommAlgCatMarkedTarget (R : Type) [CommRing R] : Type 1 :=
  Σ A : CommAlgCat.{0} R, ↥A
noncomputable abbrev CommAlgCatMarkedCompositeDirect {R : Type} [CommRing R] (x : CommAlgCatMarkedComposite R) : CommAlgCatMarkedTarget R := ⟨x.2.2.1,CommAlgCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev CommAlgCatMarkedCompositeSequential {R : Type} [CommRing R] (x : CommAlgCatMarkedComposite R) : CommAlgCatMarkedTarget R := ⟨x.2.2.1,CommAlgCat.Hom.hom x.2.2.2.2.1 (CommAlgCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of commutative bialgebra homomorphisms. -/
noncomputable abbrev CommBialgCatMarkedComposite (R : Type) [CommRing R] : Type 1 :=
  Σ A B C : CommBialgCat.{0} R, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a commutative bialgebra object. -/
noncomputable abbrev CommBialgCatMarkedTarget (R : Type) [CommRing R] : Type 1 :=
  Σ A : CommBialgCat.{0} R, ↥A
noncomputable abbrev CommBialgCatMarkedCompositeDirect {R : Type} [CommRing R] (x : CommBialgCatMarkedComposite R) : CommBialgCatMarkedTarget R := ⟨x.2.2.1,CommBialgCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev CommBialgCatMarkedCompositeSequential {R : Type} [CommRing R] (x : CommBialgCatMarkedComposite R) : CommBialgCatMarkedTarget R := ⟨x.2.2.1,CommBialgCat.Hom.hom x.2.2.2.2.1 (CommBialgCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
/-- Marked composite of semimodule homomorphisms. -/
noncomputable abbrev SemimoduleCatMarkedComposite (R : Type) [CommRing R] : Type 1 :=
  Σ A B C : SemimoduleCat.{0} R, Quiver.Hom A B × Quiver.Hom B C × ↥A
/-- Element of a semimodule object. -/
noncomputable abbrev SemimoduleCatMarkedTarget (R : Type) [CommRing R] : Type 1 :=
  Σ A : SemimoduleCat.{0} R, ↥A
noncomputable abbrev SemimoduleCatMarkedCompositeDirect {R : Type} [CommRing R] (x : SemimoduleCatMarkedComposite R) : SemimoduleCatMarkedTarget R := ⟨x.2.2.1,SemimoduleCat.Hom.hom (CategoryTheory.CategoryStruct.comp x.2.2.2.1 x.2.2.2.2.1) x.2.2.2.2.2⟩
noncomputable abbrev SemimoduleCatMarkedCompositeSequential {R : Type} [CommRing R] (x : SemimoduleCatMarkedComposite R) : SemimoduleCatMarkedTarget R := ⟨x.2.2.1,SemimoduleCat.Hom.hom x.2.2.2.2.1 (SemimoduleCat.Hom.hom x.2.2.2.1 x.2.2.2.2.2)⟩
section JBElementaryWitnessConditionsModels
open FirstOrder FirstOrder.Language
/-- a subset meeting every nonempty set definable over it -/
abbrev JBDefinableTest : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; {A : Set ℕ // L.MeetsDefinable A}
noncomputable abbrev JBDefinableTestProperty (x : JBDefinableTest) : Prop := by
  rcases x with ⟨L,s,⟨A,h⟩⟩
  exact letI := s; (h.toElementarySubstructure : Set ℕ) = A
/-- a structure with its maximal substructure -/
abbrev JBFullElementary : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ
noncomputable abbrev JBFullElementaryProperty (x : JBFullElementary) : Prop := by
  rcases x with ⟨L,s⟩
  exact letI := s; let p := (⊤ : L.Substructure ℕ).toElementarySubstructure (by intro n φ x a h; exact ⟨⟨a,Substructure.mem_top a⟩,h⟩); ∀ x : ℕ, x ∈ p
/-- a substructure in the expansion by witness symbols -/
abbrev JBSkolemElementary : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; (L.sum L.skolem₁).Substructure ℕ
noncomputable abbrev JBSkolemElementaryProperty (x : JBSkolemElementary) : Prop := by
  rcases x with ⟨L,s,p⟩
  exact letI := s; (p.elementarySkolem₁Reduct : Set ℕ) = (p : Set ℕ)
end JBElementaryWitnessConditionsModels
section JBTermIndexChangesModels
open FirstOrder FirstOrder.Language
/-- a term, an insertion position and an assignment on the enlarged index set -/
abbrev JBTermShift : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n k : ℕ, L.Structure ℕ × L.Term (ℕ ⊕ Fin n) × ℕ × (ℕ ⊕ Fin (n+k) → ℕ)
noncomputable abbrev JBTermShiftProperty (x : JBTermShift) : Prop := by
  rcases x with ⟨L,n,k,s,t,m,v⟩
  exact letI := s; (t.liftAt k m).realize v = t.realize (v ∘ Sum.map id fun i : Fin n => if ↑i < m then Fin.castAdd k i else Fin.addNat i k)
/-- a term whose first group of variables may be named -/
abbrev JBTermConstantsComparison : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Term (ℕ ⊕ ℕ)
noncomputable abbrev JBTermConstantsComparisonProperty (x : JBTermConstantsComparison) : Prop := by
  rcases x with ⟨L,t⟩
  exact Term.constantsVarsEquiv (Term.constantsVarsEquiv.symm t) = t
end JBTermIndexChangesModels
section JBElementaryModelCarriersModels
open FirstOrder FirstOrder.Language
/-- a bundled model with an elementarily equivalent structure -/
abbrev JBElementaryModelCarrier : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Σ M : Theory.ModelType.{0,0,0} T, {s : L.Structure ℕ // letI := s; L.ElementarilyEquivalent M ℕ}
noncomputable abbrev JBElementaryModelCarrierProperty (x : JBElementaryModelCarrier) : Prop := by
  rcases x with ⟨L,T,M,⟨s,h⟩⟩
  exact letI := s; (h.toModel T).Carrier = ℕ
/-- an isomorphism of structures viewed through two conversion maps -/
abbrev JBStrongHomConversion : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Equiv ℕ ℕ
noncomputable abbrev JBStrongHomConversionProperty (x : JBStrongHomConversion) : Prop := by
  rcases x with ⟨L,s,e⟩
  exact letI := s; (StrongHomClass.toEquiv (L := L) e).toEmbedding = StrongHomClass.toEmbedding (L := L) e
end JBElementaryModelCarriersModels
section JBElementaryDiagramRealizationsModels
open FirstOrder FirstOrder.Language
/-- a structure with its canonical interpretation of parameters -/
abbrev JBDiagramEmbedding : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ
noncomputable abbrev JBDiagramEmbeddingProperty (x : JBDiagramEmbedding) : Prop := by
  rcases x with ⟨L,s⟩
  exact letI := s; ∀ x : ℕ, ElementaryEmbedding.ofModelsElementaryDiagram L ℕ ℕ x = x
end JBElementaryDiagramRealizationsModels
section JBFraisseAgeClassesModels
open FirstOrder FirstOrder.Language
/-- an ultrahomogeneous countable structure with countably many function symbols -/
abbrev JBFraisseLimitAge : Type _ := Σ L : FirstOrder.Language.{0,0}, {s : L.Structure ℕ // letI := s; Countable (Σ n, L.Functions n) ∧ L.IsUltrahomogeneous ℕ}
noncomputable abbrev JBFraisseLimitAgeProperty (x : JBFraisseLimitAge) : Prop := by
  rcases x with ⟨L,⟨s,h,j⟩⟩
  exact letI := s; letI := h; IsFraisseLimit (L.age ℕ) ℕ
end JBFraisseAgeClassesModels
section JBBundledStructureConversionsModels
open FirstOrder FirstOrder.Language
/-- a bundled model of a theory -/
abbrev JBBundledModelTest : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Theory.ModelType.{0,0,0} T
noncomputable abbrev JBBundledModelTestProperty (x : JBBundledModelTest) : Prop := by
  rcases x with ⟨L,T,M⟩
  exact Theory.ModelType.of T M = M
/-- an embedding with the homomorphism class structure -/
abbrev JBHomBundling : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Embedding ℕ ℕ
noncomputable abbrev JBHomBundlingProperty (x : JBHomBundling) : Prop := by
  rcases x with ⟨L,s,e⟩
  exact letI := s; HomClass.toHom (L := L) e = e.toHom
end JBBundledStructureConversionsModels
section JBPresburgerSumsModels
open FirstOrder FirstOrder.Language
/-- a finite family of Presburger terms and an assignment -/
abbrev JBPresburgerSum : Type _ := Finset ℕ × (ℕ → presburger.Term ℕ) × (ℕ → ℕ)
noncomputable abbrev JBPresburgerSumProperty (x : JBPresburgerSum) : Prop := by
  rcases x with ⟨s,f,v⟩
  exact (presburger.sum s f).realize v = ∑ i ∈ s, (f i).realize v
/-- a monotone chain of substructures -/
abbrev JBLanguageUnionRange : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; ℕ →o L.Substructure ℕ
noncomputable abbrev JBLanguageUnionRangeProperty (x : JBLanguageUnionRange) : Prop := by
  rcases x with ⟨L,s,S⟩
  exact letI := s; (FirstOrder.Language.DirectLimit.lift L ℕ (fun i => S i) (fun _ _ h => Substructure.inclusion (S.monotone h)) (fun _ => Substructure.subtype _) (fun _ _ _ _ => rfl)).toHom.range = ⨆ i, S i
end JBPresburgerSumsModels
/-- a countably indexed filter base with a permutation -/
abbrev JBFilterRenumbering : Type _ := CFilter (Set ℕ) ℕ × Equiv.Perm ℕ
noncomputable abbrev JBFilterRenumberingProperty (x : JBFilterRenumbering) : Prop := by
  rcases x with ⟨F,e⟩
  exact ∀ s : Set ℕ, s ∈ (F.ofEquiv e).toFilter ↔ ∃ n, F.toRealizer.F n ⊆ s
/-- a multiset with an occurrence and a map of values -/
abbrev JBMultisetOccurrenceImage : Type _ := Σ s : Multiset ℕ, (ℕ → ℕ) × s
noncomputable abbrev JBMultisetOccurrenceImageProperty (x : JBMultisetOccurrenceImage) : Prop := by
  rcases x with ⟨s,f,v⟩
  exact (↑(s.mapEquiv f v) : ℕ) = f v
/-- two equivalence relations on the naturals -/
abbrev JBSetoidRefinement : Type _ := Setoid ℕ × Setoid ℕ
noncomputable abbrev JBSetoidRefinementProperty (x : JBSetoidRefinement) : Prop := by
  rcases x with ⟨r,s⟩
  exact Setoid.Partition.orderIso ℕ r ≤ Setoid.Partition.orderIso ℕ s ↔ r ≤ s
/-- two sets exhausted by finite subsets -/
abbrev JBExhaustionProduct : Type _ := Σ s t : Set ℕ, Set.FiniteExhaustion s × Set.FiniteExhaustion t
noncomputable abbrev JBExhaustionProductProperty (x : JBExhaustionProduct) : Prop := by
  rcases x with ⟨s,t,F,G⟩
  exact ∀ n, (F.prod G) n = Set.prod (F n) (G n)
/-- a natural number outside the given set -/
abbrev JBAdjoinedSetPoint : Type _ := Σ s : Set ℕ, {x : ℕ // x ∉ s}
noncomputable abbrev JBAdjoinedSetPointProperty (x : JBAdjoinedSetPoint) : Prop := by
  rcases x with ⟨s,⟨x,h⟩⟩
  exact Set.subtypeInsertEquivOption h ⟨x,Set.mem_insert _ _⟩ = none
/-- a vector with its specified length -/
abbrev JBVectorRecursion : Type _ := Σ n : ℕ, List.Vector ℕ n
noncomputable abbrev JBVectorRecursionProperty (x : JBVectorRecursion) : Prop := by
  rcases x with ⟨n,v⟩
  exact v.length = v.toList.length ∧ (List.Vector.inductionOn (C := fun {_} _ => ℕ) v 0 (fun k => k+1)) = v.length
/-- an optional output and state with two transformations -/
abbrev JBSequenceContinuation : Type _ := Option (ℕ × ℕ) × (ℕ → ℕ) × (ℕ → ℕ)
noncomputable abbrev JBSequenceContinuationProperty (x : JBSequenceContinuation) : Prop := by
  rcases x with ⟨s,f,g⟩
  exact Stream'.Seq.omap g (Stream'.Seq.omap f s) = Stream'.Seq.omap (g ∘ f) s
/-- a root and two subtrees with an address -/
abbrev JBLeftTreeAddress : Type _ := BinaryTree ℕ × BinaryTree ℕ × ℕ × PosNum
noncomputable abbrev JBLeftTreeAddressProperty (x : JBLeftTreeAddress) : Prop := by
  rcases x with ⟨l,r,a,i⟩
  exact BinaryTree.get (PosNum.bit0 i) (.node a l r) = l.get i
/-- an index, scalar and value in the naturals -/
abbrev JBSingleActionPoint : Type _ := ℕ × ℕ × ℕ
noncomputable abbrev JBSingleActionPointProperty (x : JBSingleActionPoint) : Prop := by
  rcases x with ⟨i,r,x⟩
  exact Finsupp.DistribMulActionHom.single (R := ℕ) i (r • x) = r • Finsupp.DistribMulActionHom.single (R := ℕ) i x
/-- a search position before a witness and failing the predicate -/
abbrev JBSearchSuccessor : Type _ := Σ p : ℕ → Prop, {i : Nat.Upto p // ¬p i.val}
noncomputable abbrev JBSearchSuccessorProperty (x : JBSearchSuccessor) : Prop := by
  rcases x with ⟨p,⟨i,h⟩⟩
  exact Nat.Upto.GT p (i.succ h) i
/-- a representative with two nested relations -/
abbrev JBQuotFactor : Type _ := Σ r s : ℕ → ℕ → Prop, {_a : ℕ // ∀ x y, r x y → s x y}
noncomputable abbrev JBQuotFactorProperty (x : JBQuotFactor) : Prop := by
  rcases x with ⟨r,s,⟨a,h⟩⟩
  exact Quot.factor r s h (Quot.mk r a) = Quot.mk s a
/-- a symmetric relation, a map to a setoid and a related unordered pair -/
abbrev JBSymmetricPairClasses : Type _ := Σ r : ℕ → ℕ → Prop, Σ h : PLift (Std.Symm r), Σ s : Setoid ℕ, RelHom r s.r × Sym2.fromRel h.down
noncomputable abbrev JBSymmetricPairClassesProperty (x : JBSymmetricPairClasses) : Prop := by
  rcases x with ⟨r,⟨h⟩,s,f,p⟩
  exact (Equiv.sigmaQuotFromRel h f p).1 = (Equiv.sigmaQuotientFromRel (r' := s) h f p).1
/-- Flat homology tensor. -/
noncomputable abbrev FlatHomologyTensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ B : {S : CommAlgCat.{0} R // Module.Flat R S}, TensorProduct R B.val d.H1Cotangent
noncomputable def FlatHomologyTensorOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : FlatHomologyTensor R A) : Prop := x.1 = d
/-- Homology class after flat extension. -/
noncomputable abbrev FlatExtendedHomologyClass (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ B : {S : CommAlgCat.{0} R // Module.Flat R S}, (d.baseChange (T := B.val)).H1Cotangent
noncomputable def FlatExtendedHomologyClassOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : FlatExtendedHomologyClass R A) : Prop := x.1 = d
noncomputable def FlatTransferHomology {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FlatHomologyTensor R A) : FlatExtendedHomologyClass R A := ⟨x.1,x.2.1,Algebra.Extension.tensorToH1Cotangent x.1 x.2.1.val x.2.2⟩
noncomputable def FlatTransferInverse {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FlatExtendedHomologyClass R A) : FlatHomologyTensor R A := letI := x.2.1.property; ⟨x.1,x.2.1,(Algebra.Extension.tensorH1CotangentOfFlat x.1 x.2.1.val).symm x.2.2⟩
/-- Cotangent class of the kernel. -/
noncomputable abbrev CotangentOfExtensionKernel (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, d.ker.Cotangent
noncomputable def CotangentOfExtensionKernelOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : CotangentOfExtensionKernel R A) : Prop := x.1 = d
noncomputable def CotangentToExtensionKernel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionCotangentData R A) : CotangentOfExtensionKernel R A := ⟨x.1,Algebra.Extension.cotangentEquivCotangentKer (P := x.1) x.2⟩
noncomputable def CotangentFromExtensionKernel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : CotangentOfExtensionKernel R A) : ExtensionCotangentData R A := ⟨x.1,x.1.cotangentEquivCotangentKer.symm x.2⟩
/-- Zero algebra. -/
noncomputable abbrev ChosenZeroAlgebra (R : Type) [CommRing R] : Type 1 :=
  {S : CommAlgCat.{0} R // Subsingleton S}
/-- Element marked in a finitely presented algebra. -/
noncomputable abbrev FiniteAlgebraElement (R : Type) [CommRing R] : Type 1 :=
  Σ B : {S : CommAlgCat.{0} R // Algebra.FinitePresentation R S}, ↥B.val
noncomputable abbrev ChosenFiniteCoefficients {R : Type} [CommRing R] (x : FiniteAlgebraElement R) : Set R := letI := x.1.property; ((Algebra.Presentation.ofFinitePresentation R x.1.val).σ x.2).coeffs
noncomputable abbrev ZeroPresentationCoefficients {R : Type} [CommRing R] (x : ChosenZeroAlgebra R) : Set R := letI := x.property; (Algebra.SubmersivePresentation.ofSubsingleton.{0,0,0,0} R x.val).toPresentation.coeffs
/-- Element marked by the transversals. -/
noncomputable abbrev TransversalHnnElement (G : Type) [Group G] : Type :=
  Σ d : HnnTransversal G, HNNExtension G d.1.A d.1.B d.1.iso
noncomputable abbrev TransversalHnnElementOf {G : Type} [Group G] (d : HnnTransversal G) (x : TransversalHnnElement G) : Prop := x.1 = d
noncomputable abbrev HnnTransversalForm {G : Type} [Group G] (x : TransversalHnnElement G) : HnnNormal G := ⟨x.1,HNNExtension.NormalWord.equiv x.1.1.iso x.1.2 x.2⟩
noncomputable abbrev HnnTransversalProduct {G : Type} [Group G] (x : HnnNormal G) : TransversalHnnElement G := ⟨x.1,x.2.prod x.1.1.iso⟩
noncomputable abbrev HnnStableAction {G : Type} [Group G] (x : HnnNormal G) : HnnNormal G := ⟨x.1,HNNExtension.NormalWord.unitsSMul x.1.1.iso 1 x.2⟩
noncomputable abbrev HnnInverseStableAction {G : Type} [Group G] (x : HnnNormal G) : HnnNormal G := ⟨x.1,(HNNExtension.NormalWord.unitsSMulEquiv x.1.1.iso).symm x.2⟩
noncomputable abbrev HnnEmptyNormal {G : Type} [Group G] (x : HnnTransversal G) : HnnNormal G := ⟨x,HNNExtension.NormalWord.empty⟩
noncomputable abbrev HnnEmptyReduced {G : Type} [Group G] (x : HnnDatum G) : HnnReduced G := ⟨x,HNNExtension.NormalWord.ReducedWord.empty G x.A x.B⟩
noncomputable abbrev HnnConstantWord {G : Type} [Group G] (g : G) (x : HnnTransversal G) : HnnNormal G := ⟨x,HNNExtension.NormalWord.ofGroup g⟩
/-- Word decomposition in the free product of copies. -/
noncomputable abbrev IndexedCopySplit (I M : Type) [Monoid M] : Type :=
  Σ i : I, Monoid.CoprodI.Word.Pair (fun _ : I => M) i
noncomputable abbrev RebuiltCopyWord {M I : Type} [Monoid M] (x : IndexedCopySplit I M) : MonoidWordData I M := letI := Classical.typeDecidableEq M; Monoid.CoprodI.Word.rcons x.2
noncomputable abbrev SplitCopyWord {M I : Type} [Monoid M] (x : MonoidWordData I M) (i : I) : IndexedCopySplit I M := letI := Classical.typeDecidableEq I; letI := Classical.typeDecidableEq M; ⟨i,Monoid.CoprodI.Word.equivPair i x⟩
/-- Nontrivial decomposition in the free product of copies. -/
noncomputable abbrev StrictCopySplit (I M : Type) [Monoid M] : Type :=
  {x : IndexedCopySplit I M // x.2.head ≠ 1}
noncomputable abbrev RelaxCopySplit {M I : Type} [Monoid M] (x : StrictCopySplit I M) : IndexedCopySplit I M := x.val
noncomputable abbrev StrictlyRebuiltCopyWord {M I : Type} [Monoid M] (x : StrictCopySplit I M) : MonoidWordData I M := Monoid.CoprodI.Word.cons x.val.2.head x.val.2.tail x.val.2.fstIdx_ne x.property
noncomputable abbrev RecursiveCopyWordProduct {M I : Type} [Monoid M] (x : MonoidWordData I M) : MonoidCopiesData I M := Monoid.CoprodI.Word.consRecOn (motive := fun _ => MonoidCopiesData I M) x 1 (fun i m _ _ _ a => Monoid.CoprodI.of (i := i) m * a)
/-- Noncancelling multiplier in the free product of copies. -/
noncomputable abbrev NoncancellingMultiplier (I M : Type) [Monoid M] : Type :=
  Σ w : MonoidTreeData I M, {m : M // m * w.2.2.head ≠ 1}
noncomputable abbrev UpdatedBracketedWord {M I : Type} [Monoid M] (x : NoncancellingMultiplier I M) : MonoidTreeData I M := ⟨x.1.1,x.1.2.1,Monoid.CoprodI.NeWord.mulHead x.1.2.2 x.2.val x.2.property⟩
noncomputable abbrev ReplacedBracketedWord {M I : Type} [Monoid M] (x : NoncancellingMultiplier I M) : MonoidTreeData I M := ⟨x.1.1,x.1.2.1,Monoid.CoprodI.NeWord.replaceHead (x.2.val * x.1.2.2.head) x.2.property x.1.2.2⟩
noncomputable abbrev TreeWordLength {M I : Type} [Monoid M] (x : MonoidTreeData I M) : ℝ := ↑(Monoid.CoprodI.NeWord.toList x.2.2).length
noncomputable abbrev UnbracketedWordLength {M I : Type} [Monoid M] (x : MonoidWordData I M) : ℝ := ↑x.toList.length
noncomputable abbrev InvertedBracketedWord {M I : Type} [Group M] (x : MonoidTreeData I M) : MonoidTreeData I M := ⟨x.2.1,x.1,Monoid.CoprodI.NeWord.inv x.2.2⟩
noncomputable abbrev InverseOfBracketProduct {M I : Type} [Group M] (x : MonoidTreeData I M) : MonoidCopiesData I M := x.2.2.prod⁻¹
/-- Normal word marked at a factor. -/
noncomputable abbrev MarkedAmalgamWord (G : Type) [Group G] : Type 1 :=
  Σ d : AmalgamData G, letI := d.groups; d.I × Monoid.PushoutI.NormalWord d.transversals
noncomputable abbrev MarkedAmalgamWordOf {G : Type} [Group G] (d : AmalgamData G) (x : MarkedAmalgamWord G) : Prop := x.1 = d
/-- Admissible prefix. -/
noncomputable abbrev AmalgamPrepending (G : Type) [Group G] : Type 1 :=
  Σ d : AmalgamData G, letI := d.groups; Σ i : d.I, {p : d.F i × Monoid.PushoutI.NormalWord d.transversals // p.2.fstIdx ≠ some i ∧ p.1 ∉ (d.maps i).range}
noncomputable abbrev AmalgamPrependingOf {G : Type} [Group G] (d : AmalgamData G) (x : AmalgamPrepending G) : Prop := x.1 = d
noncomputable abbrev SplitAmalgamAtFactor {G : Type} [Group G] (x : MarkedAmalgamWord G) : AmalgamNormalPair G := letI := x.1.groups; letI := Classical.typeDecidableEq x.1.I; letI : ∀ i, DecidableEq (x.1.F i) := fun _ => Classical.typeDecidableEq _; ⟨x.1,x.2.1,Monoid.PushoutI.NormalWord.equivPair x.2.1 x.2.2⟩
noncomputable abbrev RebuildAmalgamAtFactor {G : Type} [Group G] (x : AmalgamNormalPair G) : MarkedAmalgamWord G := letI := x.1.groups; letI := Classical.typeDecidableEq x.1.I; letI : ∀ i, DecidableEq (x.1.F i) := fun _ => Classical.typeDecidableEq _; ⟨x.1,x.2.1,Monoid.PushoutI.NormalWord.rcons x.2.1 x.2.2⟩
noncomputable abbrev PrependAmalgamLetter {G : Type} [Group G] (x : AmalgamPrepending G) : AmalgamWord G := letI := x.1.groups; ⟨x.1,Monoid.PushoutI.NormalWord.cons x.2.2.val.1 x.2.2.val.2 x.2.2.property.1 x.2.2.property.2⟩
noncomputable abbrev AmalgamPrefixProduct {G : Type} [Group G] (x : AmalgamPrepending G) : AmalgamElement G := letI := x.1.groups; ⟨x.1,Monoid.PushoutI.of x.2.1 x.2.2.val.1 * x.2.2.val.2.prod⟩
noncomputable abbrev EmptyAmalgamLetters {G : Type} [Group G] (x : AmalgamData G) : AmalgamLetterWord G := letI := x.groups; ⟨x,Monoid.CoprodI.Word.empty⟩
noncomputable abbrev EmptyAmalgamNormalLetters {G : Type} [Group G] (x : AmalgamData G) : AmalgamLetterWord G := letI := x.groups; ⟨x,(Monoid.PushoutI.NormalWord.empty (d := x.transversals)).toWord⟩
noncomputable abbrev AmalgamReducedOverBase {G : Type} [Group G] (x : AmalgamLetterWord G) : Prop := letI := x.1.groups; Monoid.PushoutI.Reduced x.1.maps x.2
/-- Cancelling prefix. -/
noncomputable abbrev HnnCancellation (G : Type) [Group G] : Type :=
  Σ d : HnnTransversal G, Σ u : ℤˣ, {w : HNNExtension.NormalWord d.2 // HNNExtension.NormalWord.Cancels u w}
noncomputable abbrev HnnCancellationOf {G : Type} [Group G] (d : HnnTransversal G) (x : HnnCancellation G) : Prop := x.1 = d
/-- Admissible signed prefix. -/
noncomputable abbrev HnnAdmissibleLetter (G : Type) [Group G] : Type :=
  Σ d : HnnTransversal G, G × (Σ u : ℤˣ, {w : HNNExtension.NormalWord d.2 // w.head ∈ d.2.set u ∧ ∀ v ∈ Option.map Prod.fst w.toList.head?, w.head ∈ HNNExtension.toSubgroup d.1.A d.1.B u → u = v})
noncomputable abbrev HnnAdmissibleLetterOf {G : Type} [Group G] (d : HnnTransversal G) (x : HnnAdmissibleLetter G) : Prop := x.1 = d
noncomputable abbrev HnnCancelStep {G : Type} [Group G] (x : HnnCancellation G) : HnnNormal G := ⟨x.1,HNNExtension.NormalWord.unitsSMulWithCancel x.1.1.iso x.2.1 x.2.2.val x.2.2.property⟩
noncomputable abbrev HnnReduceStep {G : Type} [Group G] (x : HnnCancellation G) : HnnNormal G := ⟨x.1,HNNExtension.NormalWord.unitsSMul x.1.1.iso x.2.1 x.2.2.val⟩
noncomputable abbrev HnnPrependLetter {G : Type} [Group G] (x : HnnAdmissibleLetter G) : HnnNormal G := ⟨x.1,HNNExtension.NormalWord.cons x.2.1 x.2.2.1 x.2.2.2.val x.2.2.2.property.1 x.2.2.2.property.2⟩
noncomputable abbrev HnnPrependProduct {G : Type} [Group G] (x : HnnAdmissibleLetter G) : HnnElement G := ⟨x.1.1,HNNExtension.of x.2.1 * (HNNExtension.t ^ (x.2.2.1 : ℤ) * x.2.2.2.val.prod x.1.1.iso)⟩
noncomputable abbrev HnnPrefixRepresentative {G : Type} [Group G] (x : HnnAdmissibleLetter G) : G := (HNNExtension.NormalWord.unitsSMulGroup x.1.1.iso x.1.2 x.2.2.1 x.2.2.2.val.head).2.val
noncomputable abbrev HnnPrefixCoefficient {G : Type} [Group G] (x : HnnAdmissibleLetter G) : G := ((x.1.2.compl x.2.2.1).equiv x.2.2.2.val.head).2.val
/-- Complementary factor pair. -/
noncomputable abbrev ComplementaryGroupElement (G : Type) [Group G] : Type :=
  Σ H : {h : Subgroup G // h.Normal}, Σ K : {k : Subgroup G // H.val.IsComplement' k}, H.val × K.val
noncomputable abbrev ComplementaryNormalComponent {G : Type} [Group G] (x : ComplementaryGroupElement G) : G := x.2.2.1.val
noncomputable abbrev ComplementarySecondComponent {G : Type} [Group G] (x : ComplementaryGroupElement G) : G := x.2.2.2.val
noncomputable abbrev ComplementaryElementViaEquiv {G : Type} [Group G] (x : ComplementaryGroupElement G) : G := letI := x.1.property; SemidirectProduct.mulEquivSubgroup x.2.1.property ⟨x.2.2.1,x.2.2.2⟩
noncomputable abbrev ComplementaryElementViaHom {G : Type} [Group G] (x : ComplementaryGroupElement G) : G := letI := x.1.property; let h : x.2.1.val ≤ Subgroup.normalizer (x.1.val : Set G) := x.1.val.normalizer_eq_top ▸ le_top; SemidirectProduct.monoidHomSubgroup h ⟨x.2.2.1,x.2.2.2⟩
noncomputable abbrev ComplementaryElementViaLift {G : Type} [Group G] (x : ComplementaryGroupElement G) : G := letI := x.1.property; let h : x.2.1.val ≤ Subgroup.normalizer (x.1.val : Set G) := x.1.val.normalizer_eq_top ▸ le_top; SemidirectProduct.lift (φ := x.1.val.normalizerMonoidHom.comp (Subgroup.inclusion h)) x.1.val.subtype x.2.1.val.subtype (by simp [DFunLike.ext_iff]) ⟨x.2.2.1,x.2.2.2⟩
/-- Semidirect transport datum. -/
noncomputable abbrev SemidirectTransportData (G N : Type) [Group G] [Group N] : Type :=
  SemidirectElementData G N × (N ≃* N) × (G ≃* G)
noncomputable abbrev SemidirectTransportDataOf {N G : Type} [Group G] [Group N] (d : SemidirectElementData G N) (x : SemidirectTransportData G N) : Prop := x.1 = d
noncomputable abbrev TransportSemidirectEquiv {N G : Type} [Group G] [Group N] (x : SemidirectTransportData G N) : SemidirectElementData G N := let f := x.2.1; let g := x.2.2; let ψ := MonoidHom.comp (MulAut.congr f) (x.1.1.comp g.symm); ⟨ψ,SemidirectProduct.congr' f g x.1.2⟩
noncomputable abbrev TransportSemidirectExplicit {N G : Type} [Group G] [Group N] (x : SemidirectTransportData G N) : SemidirectElementData G N := let f := x.2.1; let g := x.2.2; let ψ := MonoidHom.comp (MulAut.congr f) (x.1.1.comp g.symm); ⟨ψ,SemidirectProduct.congr (φ₂ := ψ) f g (by intro a; ext; simp [ψ]) x.1.2⟩
noncomputable abbrev TransportSemidirectMap {N G : Type} [Group G] [Group N] (x : SemidirectTransportData G N) : SemidirectElementData G N := let f := x.2.1; let g := x.2.2; let ψ := MonoidHom.comp (MulAut.congr f) (x.1.1.comp g.symm); ⟨ψ,SemidirectProduct.map (φ₂ := ψ) f.toMonoidHom g.toMonoidHom (by intro a; ext; simp [ψ]) x.1.2⟩
/-- Real Cauchy class. -/
noncomputable abbrev RealSequenceCompletionClass : Type :=
  CauSeq.Completion.Cauchy (abs : ℝ → ℝ)
/-- Uniformly positive real Cauchy sequence. -/
noncomputable abbrev UniformPositiveCauchy : Type :=
  {s : JBRealCauSeq // CauSeq.Pos s ∧ ∀ n, 0 < s n}
noncomputable abbrev ConstantRealCauchy (x : ℝ) : JBRealCauSeq := CauSeq.const abs x
noncomputable abbrev RealCauchyLimit (x : JBRealCauSeq) : ℝ := CauSeq.lim x
noncomputable abbrev RealSequenceCompletionClassOf (x : JBRealCauSeq) : RealSequenceCompletionClass := CauSeq.Completion.mk x
noncomputable abbrev EmbeddedRealCauchy (x : ℝ) : RealSequenceCompletionClass := CauSeq.Completion.ofRatRingHom (abv := abs) x
noncomputable abbrev UnmarkedPositiveCauchy (x : UniformPositiveCauchy) : JBRealCauSeq := x.val
noncomputable abbrev InversePositiveCauchy (x : UniformPositiveCauchy) : JBRealCauSeq := CauSeq.inv x.val (CauSeq.not_limZero_of_pos x.property.1)
noncomputable abbrev TermwiseCauchyProduct (x y : JBRealCauSeq) : JBRealCauSeq := x * y
/-- Polynomial embedding for evaluation. -/
noncomputable abbrev RationalSubstitutionChoice (K : Type) [Field K] : Type :=
  RatFunc K × {e : Polynomial K →ₐ[K] RatFunc K // Function.Injective e}
noncomputable abbrev RationalSubstitutionChoiceOf {K : Type} [Field K] (d : RatFunc K) (x : RationalSubstitutionChoice K) : Prop := x.1 = d
noncomputable abbrev RationalSubstitutionRing {K : Type} [Field K] (x : RationalSubstitutionChoice K) : RatFunc K := RatFunc.liftRingHom x.2.val.toRingHom (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ x.2.property) x.1
noncomputable abbrev RationalSubstitutionAlgebra {K : Type} [Field K] (x : RationalSubstitutionChoice K) : RatFunc K := RatFunc.liftAlgHom x.2.val (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ x.2.property) x.1
/-- Polynomial quotient pair. -/
noncomputable abbrev PolynomialQuotientPair (K : Type) [Field K] : Type :=
  {p : Polynomial K × Polynomial K // p.2 ≠ 0}
noncomputable abbrev ReducedQuotientPair {K : Type} [Field K] (x : RatFunc K) : PolynomialQuotientPair K := ⟨RatFunc.numDenom x,RatFunc.denom_ne_zero x⟩
noncomputable abbrev QuotientPairValue {K : Type} [Field K] (x : PolynomialQuotientPair K) : RatFunc K := algebraMap (Polynomial K) (RatFunc K) x.val.1 / algebraMap (Polynomial K) (RatFunc K) x.val.2
/-- Fraction field automorphism datum. -/
noncomputable abbrev PolynomialFractionAction (K : Type) [Field K] : Type :=
  RatFunc K × (FractionRing (Polynomial K) ≃ₐ[K] FractionRing (Polynomial K))
noncomputable abbrev PolynomialFractionActionOf {K : Type} [Field K] (d : RatFunc K) (x : PolynomialFractionAction K) : Prop := x.1 = d
noncomputable abbrev ConjugateByRingEquiv {K : Type} [Field K] (x : PolynomialFractionAction K) : RatFunc K := let e := RatFunc.toFractionRingRingEquiv K; e.symm (x.2 (e x.1))
noncomputable abbrev ConjugateByAlgEquiv {K : Type} [Field K] (x : PolynomialFractionAction K) : RatFunc K := let e := RatFunc.toFractionRingAlgEquiv K K; e.symm (x.2 (e x.1))
/-- Injective polynomial substitution. -/
noncomputable abbrev PolynomialEndomorphismChoice (K : Type) [Field K] : Type :=
  RatFunc K × {e : Polynomial K →ₐ[K] Polynomial K // Function.Injective e}
noncomputable abbrev PolynomialEndomorphismChoiceOf {K : Type} [Field K] (d : RatFunc K) (x : PolynomialEndomorphismChoice K) : Prop := x.1 = d
noncomputable abbrev PolynomialEndomorphismByMap {K : Type} [Field K] (x : PolynomialEndomorphismChoice K) : RatFunc K := RatFunc.mapAlgHom x.2.val (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ x.2.property) x.1
noncomputable abbrev PolynomialEndomorphismByRing {K : Type} [Field K] (x : PolynomialEndomorphismChoice K) : RatFunc K := RatFunc.mapRingHom x.2.val.toRingHom (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ x.2.property) x.1
section JBMapsOfNamedLanguagesModels
open FirstOrder FirstOrder.Language
/-- a first order language and a relabeling of constants -/
abbrev JBLanguageLabels : Type _ := FirstOrder.Language.{0,0} × (ℕ → ℕ)
noncomputable abbrev JBLanguageLabelsProperty (x : JBLanguageLabels) : Prop := by
  rcases x with ⟨L,f⟩
  exact (L.lhomWithConstantsMap f).comp (L.lhomWithConstants ℕ) = L.lhomWithConstants ℕ ∧ ∀ n : ℕ, (L.lhomWithConstantsMap f).onFunction (L.con n) = L.con (f n)
/-- two successive changes of constant names -/
abbrev JBConstantsOnly : Type _ := (ℕ → ℕ) × (ℕ → ℕ)
noncomputable abbrev JBConstantsOnlyProperty (x : JBConstantsOnly) : Prop := by
  rcases x with ⟨f,g⟩
  exact (LHom.constantsOnMap g).comp (LHom.constantsOnMap f) = LHom.constantsOnMap (g ∘ f)
/-- a first order language -/
abbrev JBEmptyExpansion : Type _ := FirstOrder.Language.{0,0}
noncomputable abbrev JBEmptyExpansionProperty (x : JBEmptyExpansion) : Prop := by
  let L := x
  exact (LEquiv.addEmptyConstants L Empty).invLHom.comp (L.lhomWithConstants Empty) = LHom.id L
end JBMapsOfNamedLanguagesModels
section JBReductsAndExpansionsModels
open FirstOrder FirstOrder.Language
/-- a model before the addition of constants -/
abbrev JBLanguageExpansion : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Theory.ModelType.{0,0,0} T
noncomputable abbrev JBLanguageExpansionProperty (x : JBLanguageExpansion) : Prop := by
  rcases x with ⟨L,T,M⟩
  exact by
    classical
    letI := Classical.inhabited_of_nonempty M.nonempty'
    let e := Theory.ModelType.defaultExpansion (L.lhomWithConstants_injective ℕ) M
    exact (Theory.ModelType.reduct (T := T) (L.lhomWithConstants ℕ) e).Carrier = M.Carrier
/-- a map between languages -/
abbrev JBLanguageExpansionMap : Type _ := Σ L M : FirstOrder.Language.{0,0}, L.LHom M
noncomputable abbrev JBLanguageExpansionMapProperty (x : JBLanguageExpansionMap) : Prop := by
  rcases x with ⟨L,M,f⟩
  exact (f.addConstants ℕ).comp (L.lhomWithConstants ℕ) = (M.lhomWithConstants ℕ).comp f
/-- two languages and a map of symbols -/
abbrev JBEmptyLanguageInclusion : Type _ := Σ L M : FirstOrder.Language.{0,0}, L.LHom M
noncomputable abbrev JBEmptyLanguageInclusionProperty (x : JBEmptyLanguageInclusion) : Prop := by
  rcases x with ⟨L,M,f⟩
  exact f.comp (LHom.ofIsEmpty FirstOrder.Language.empty L) = LHom.ofIsEmpty FirstOrder.Language.empty M
end JBReductsAndExpansionsModels
section JBStructureClosuresModels
open FirstOrder FirstOrder.Language
/-- a symbol interpreted on a structure and a substructure -/
abbrev JBClosedLanguageSymbol : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; Σ n : ℕ, L.Functions n × L.Substructure ℕ
noncomputable abbrev JBClosedLanguageSymbolProperty (x : JBClosedLanguageSymbol) : Prop := by
  rcases x with ⟨L,s,n,f,p⟩
  exact letI := s; ClosedUnder f (p : Set ℕ)
/-- a first order structure on the natural numbers -/
abbrev JBStructureAge : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ
noncomputable abbrev JBStructureAgeProperty (x : JBStructureAge) : Prop := by
  rcases x with ⟨L,s⟩
  exact letI := s; (L.age ℕ).Nonempty ∧ Hereditary (L.age ℕ)
end JBStructureClosuresModels
section JBAlgebraicLanguageEmbeddingsModels
open FirstOrder FirstOrder.Language
/-- an injective homomorphism in a language without relations -/
abbrev JBAlgebraicLanguageEmbedding : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; {f : L.Hom ℕ ℕ // L.IsAlgebraic ∧ Function.Injective f}
noncomputable abbrev JBAlgebraicLanguageEmbeddingProperty (x : JBAlgebraicLanguageEmbedding) : Prop := by
  rcases x with ⟨L,s,⟨f,h,j⟩⟩
  exact letI := s; letI := h; (Embedding.ofInjective j).toHom = f
/-- two ordinary natural endomaps -/
abbrev JBEmptyLanguageHom : Type _ := (ℕ → ℕ) × (ℕ → ℕ)
noncomputable abbrev JBEmptyLanguageHomProperty (x : JBEmptyLanguageHom) : Prop := by
  rcases x with ⟨f,g⟩
  exact letI : FirstOrder.Language.empty.Structure ℕ := default; (Function.emptyHom f).comp (Function.emptyHom g) = Function.emptyHom (f ∘ g)
end JBAlgebraicLanguageEmbeddingsModels
section JBSubstructuresWithParametersModels
open FirstOrder FirstOrder.Language
/-- a substructure containing the chosen parameter set -/
abbrev JBSubstructureNames : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; Σ p : L.Substructure ℕ, {A : Set ℕ // A ⊆ p}
noncomputable abbrev JBSubstructureNamesProperty (x : JBSubstructureNames) : Prop := by
  rcases x with ⟨L,s,p,⟨A,h⟩⟩
  exact letI := s; (L.lhomWithConstants A).substructureReduct (p.withConstants h) = p
/-- a structure and a substructure viewed as a subset -/
abbrev JBSubstructureClosureChoice : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Substructure ℕ
noncomputable abbrev JBSubstructureClosureChoiceProperty (x : JBSubstructureClosureChoice) : Prop := by
  rcases x with ⟨L,s,p⟩
  exact letI := s; let a := Substructure.gi L ℕ; a.choice (p : Set ℕ) (by rw [a.l_u_eq]) = p
end JBSubstructuresWithParametersModels
section JBFieldLanguageAxiomsModels
open FirstOrder FirstOrder.Language FirstOrder.Ring
local instance : CompatibleRing ℚ := compatibleRingOfRing ℚ
/-- a field axiom in the ring language -/
abbrev JBFieldLanguageAxiom : Type _ := FirstOrder.Field.FieldAxiom
noncomputable abbrev JBFieldLanguageAxiomProperty (x : JBFieldLanguageAxiom) : Prop := by
  let a := x
  exact a.toSentence.Realize ℚ ↔ a.toProp ℚ
end JBFieldLanguageAxiomsModels
section JBCardinalitySentencesModels
open FirstOrder FirstOrder.Language
/-- a structure with a finite carrier and a proposed lower bound -/
abbrev JBCardinalitySentence : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ k : ℕ, L.Structure (Fin k) × ℕ
noncomputable abbrev JBCardinalitySentenceProperty (x : JBCardinalitySentence) : Prop := by
  rcases x with ⟨L,k,s,n⟩
  exact letI := s; (Sentence.cardGe L n).Realize (Fin k) ↔ n ≤ k
/-- an ordered interpretation and a pair of arguments -/
abbrev JBOrderSymbol : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ o : L.IsOrdered, {s : L.Structure ℕ // @OrderedStructure L ℕ o inferInstance s} × (Fin 2 → ℕ)
noncomputable abbrev JBOrderSymbolProperty (x : JBOrderSymbol) : Prop := by
  rcases x with ⟨L,o,⟨s,h⟩,x⟩
  exact letI := o; letI := s; Structure.RelMap (IsOrdered.leSymb : L.Relations 2) x ↔ x 0 ≤ x 1
end JBCardinalitySentencesModels
section JBGraphLanguageAdjacencyModels
open FirstOrder FirstOrder.Language
/-- a simple graph and two vertices -/
abbrev JBAdjacencyInterpretation : Type _ := SimpleGraph ℕ × ℕ × ℕ
noncomputable abbrev JBAdjacencyInterpretationProperty (x : JBAdjacencyInterpretation) : Prop := by
  rcases x with ⟨G,x,y⟩
  exact letI := G.structure; Structure.RelMap FirstOrder.Language.adj ![x,y] ↔ G.Adj x y
end JBGraphLanguageAdjacencyModels
section JBExtensionPairDomainsModels
open FirstOrder FirstOrder.Language
/-- a structure with the extension property and two specified points -/
abbrev JBExtensionPairTest : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; {_p : ℕ × ℕ // L.IsExtensionPair ℕ ℕ}
noncomputable abbrev JBExtensionPairTestProperty (x : JBExtensionPairTest) : Prop := by
  rcases x with ⟨L,s,⟨⟨x,y⟩,h⟩⟩
  exact letI := s; ∀ f : FGEquiv L ℕ ℕ, (f ∈ h.definedAtLeft x ↔ x ∈ f.val.dom) ∧ (f ∈ h.definedAtRight y ↔ y ∈ f.val.cod)
end JBExtensionPairDomainsModels
section JBIncreasingSubstructureLimitsModels
open FirstOrder FirstOrder.Language
/-- a monotone sequence of substructures -/
abbrev JBSubstructureLimit : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; ℕ →o L.Substructure ℕ
noncomputable abbrev JBSubstructureLimitProperty (x : JBSubstructureLimit) : Prop := by
  rcases x with ⟨L,s,S⟩
  exact letI := s; ∀ x, (DirectLimit.Equiv_iSup S x : ℕ) = DirectLimit.liftInclusion S x
/-- an increasing sequence of partial isomorphisms -/
abbrev JBPartialStructureLimit : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; ℕ →o L.PartialEquiv ℕ ℕ
noncomputable abbrev JBPartialStructureLimitProperty (x : JBPartialStructureLimit) : Prop := by
  rcases x with ⟨L,s,S⟩
  exact letI := s; (DirectLimit.partialEquivLimit S).dom = (⨆ i, (S i).dom) ∧ (DirectLimit.partialEquivLimit S).cod = ⨆ i, (S i).cod
end JBIncreasingSubstructureLimitsModels
section JBDirectedLanguageChainsModels
open FirstOrder FirstOrder.Language
/-- a chain of self embeddings and a tuple at a chosen stage -/
abbrev JBStructureChain : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; (ℕ → L.Embedding ℕ ℕ) × ℕ × (ℕ → ℕ)
noncomputable abbrev JBStructureChainProperty (x : JBStructureChain) : Prop := by
  rcases x with ⟨L,s,e,i,x⟩
  exact letI := s; let f := FirstOrder.Language.DirectedSystem.natLERec (L := L) (G' := fun _ => ℕ) e; DirectLimit.unify (G := fun _ => ℕ) f (fun a => Structure.Sigma.mk (G := fun _ => ℕ) f i (x a)) i (by rintro _ ⟨_,rfl⟩; exact le_rfl) = x
/-- a chain of embeddings, a stage and an element -/
abbrev JBStructureLimitMap : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; (ℕ → L.Embedding ℕ ℕ) × ℕ × ℕ
noncomputable abbrev JBStructureLimitMapProperty (x : JBStructureLimitMap) : Prop := by
  rcases x with ⟨L,s,e,i,x⟩
  exact letI := s; let f := FirstOrder.Language.DirectedSystem.natLERec (L := L) (G' := fun _ => ℕ) e; let a := DirectLimit.of L ℕ (fun _ => ℕ) f i x; DirectLimit.equiv_lift L ℕ (fun _ => ℕ) f (fun _ => ℕ) f (fun _ => FirstOrder.Language.Equiv.refl L ℕ) (fun _ _ _ _ => rfl) a = a
end JBDirectedLanguageChainsModels
/-- Lift of the localization relation. -/
noncomputable abbrev LocalizationClassLift (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Σ g : A, {x : ((Algebra.Generators.localizationAway (Localization.Away g) g).comp d.2).toExtension.Cotangent // Algebra.Extension.Cotangent.map ((Algebra.Generators.localizationAway (Localization.Away g) g).ofComp d.2).toExtensionHom x = Algebra.Generators.cMulXSubOneCotangent (Localization.Away g) g}
noncomputable abbrev LocalizationClassLiftOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : LocalizationClassLift R A) : Prop := x.1 = d
/-- Composite localization class. -/
noncomputable abbrev LocalizationCompositeClass (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Σ g : A, ((Algebra.Generators.localizationAway (Localization.Away g) g).comp d.2).toExtension.Cotangent
noncomputable abbrev LocalizationCompositeClassOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : LocalizationCompositeClass R A) : Prop := x.1 = d
noncomputable abbrev SectionLocalizationClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : LocalizationClassLift R A) : LocalizationCompositeClass R A := let g := x.2.1; ⟨x.1,g,Algebra.Generators.cotangentCompAwaySec g x.1.2 x.2.2.val (Algebra.Generators.cMulXSubOneCotangent (Localization.Away g) g)⟩
noncomputable abbrev SplitLocalizationClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : LocalizationClassLift R A) : LocalizationCompositeClass R A := let g := x.2.1; ⟨x.1,g,(Algebra.Generators.cotangentCompLocalizationAwayEquiv g x.1.2 x.2.2.property).symm (0,Algebra.Generators.cMulXSubOneCotangent (Localization.Away g) g)⟩
noncomputable abbrev UnderlyingLocalizationClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : LocalizationClassLift R A) : LocalizationCompositeClass R A := let g := x.2.1; ⟨x.1,g,x.2.2.val⟩
/-- Localization parameter. -/
noncomputable abbrev LocalizedGeneratorChoice (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ _ : GeneratorFamilyData R A, A
noncomputable abbrev LocalizedGeneratorChoiceOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : LocalizedGeneratorChoice R A) : Prop := x.1 = d
/-- Localized infinitesimal value. -/
noncomputable abbrev LocalizedInfinitesimalValue (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Σ g : A, Localization.Away (Ideal.Quotient.mk (d.2.ker ^ 2) (d.2.σ g))
noncomputable abbrev LocalizedInfinitesimalValueOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : LocalizedInfinitesimalValue R A) : Prop := x.1 = d
noncomputable abbrev LocalizedNewVariableImage {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : LocalizedGeneratorChoice R A) : LocalizedInfinitesimalValue R A := ⟨x.1,x.2,Algebra.Generators.compLocalizationAwayAlgHom (Localization.Away x.2) x.2 x.1.2 (MvPolynomial.X (.inl ()))⟩
noncomputable abbrev LocalizedInverseOfLift {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : LocalizedGeneratorChoice R A) : LocalizedInfinitesimalValue R A := ⟨x.1,x.2,IsLocalization.Away.invSelf (Ideal.Quotient.mk (x.1.2.ker ^ 2) (x.1.2.σ x.2))⟩
noncomputable abbrev LocalizationJacobianValue {R : Type} [CommRing R] (r : R) : AwayClassData R := ⟨r,(Algebra.PreSubmersivePresentation.localizationAway (Localization.Away r) r).jacobian⟩
noncomputable abbrev LocalizationParameterValue {R : Type} [CommRing R] (r : R) : AwayClassData R := ⟨r,algebraMap R (Localization.Away r) r⟩
/-- Localized quotient element. -/
noncomputable abbrev LocalizedQuotientElement (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ _ : ExtensionData R A, Σ M : Submonoid A, Localization M
noncomputable abbrev LocalizedQuotientElementOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : LocalizedQuotientElement R A) : Prop := x.1 = d
/-- Localized extension representative. -/
noncomputable abbrev LocalizedExtensionRepresentative (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ M : Submonoid A, (Algebra.Extension.localization (S' := Localization M) M d).Ring
noncomputable abbrev LocalizedExtensionRepresentativeOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : LocalizedExtensionRepresentative R A) : Prop := x.1 = d
noncomputable abbrev LocalizedExtensionSection {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : LocalizedQuotientElement R A) : LocalizedExtensionRepresentative R A := let P := Algebra.Extension.localization (S' := Localization x.2.1) x.2.1 x.1; ⟨x.1,x.2.1,P.σ x.2.2⟩
noncomputable abbrev LocalizedExtensionProjection {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : LocalizedExtensionRepresentative R A) : LocalizedQuotientElement R A := let P := Algebra.Extension.localization (S' := Localization x.2.1) x.2.1 x.1; ⟨x.1,x.2.1,algebraMap P.Ring (Localization x.2.1) x.2.2⟩
/-- Kernel tensor datum. -/
noncomputable abbrev RelativeKernelTensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ B : CommAlgCat.{0} A, B × ↥d.ker
noncomputable abbrev RelativeKernelTensorOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : RelativeKernelTensor R A) : Prop := x.1 = d
/-- Relative differential tensor. -/
noncomputable abbrev RelativeCotangentDifferential (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ B : CommAlgCat.{0} A, letI := Algebra.compHom B (algebraMap d.Ring A); TensorProduct d.Ring B (KaehlerDifferential R d.Ring)
noncomputable abbrev RelativeCotangentDifferentialOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : RelativeCotangentDifferential R A) : Prop := x.1 = d
noncomputable abbrev RelativeComplexOnTensor {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RelativeKernelTensor R A) : RelativeCotangentDifferential R A := let B := x.2.1; letI := Algebra.compHom B (algebraMap x.1.Ring A); letI : IsScalarTower x.1.Ring A B := .of_algebraMap_eq' rfl; ⟨x.1,B,KaehlerDifferential.cotangentComplexBaseChange R A x.1.Ring B (TensorProduct.tmul x.1.Ring x.2.2.1 x.2.2.2)⟩
noncomputable abbrev RelativeTensorOfDifferential {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RelativeKernelTensor R A) : RelativeCotangentDifferential R A := let B := x.2.1; letI := Algebra.compHom B (algebraMap x.1.Ring A); letI : IsScalarTower x.1.Ring A B := .of_algebraMap_eq' rfl; ⟨x.1,B,x.2.2.1 • TensorProduct.tmul x.1.Ring (1 : B) (KaehlerDifferential.D R x.1.Ring x.2.2.2.val)⟩
/-- Element of the direct product. -/
noncomputable abbrev GroupProductPoint (G N : Type) [Group G] [Group N] : Type :=
  N × G
noncomputable abbrev SemidirectCoordinates {N G : Type} [Group G] [Group N] (x : SemidirectElementData G N) : GroupProductPoint G N := SemidirectProduct.equivProd x.2
noncomputable abbrev DirectAsSemidirect {N G : Type} [Group G] [Group N] (x : GroupProductPoint G N) : SemidirectElementData G N := ⟨1,SemidirectProduct.mulEquivProd.symm x⟩
noncomputable abbrev SemidirectFactorProduct {N G : Type} [Group G] [Group N] (x : SemidirectElementData G N) : SemidirectElementData G N := ⟨x.1,SemidirectProduct.inl x.2.left * SemidirectProduct.inr (SemidirectProduct.rightHom x.2)⟩
noncomputable abbrev SemidirectSplitImage {N G : Type} [Group G] [Group N] (x : SemidirectElementData G N) : SemidirectElementData G N := ⟨x.1,SemidirectProduct.inr_splitting x.1 ((SemidirectProduct.toGroupExtension x.1).rightHom x.2)⟩
/-- Compatible endomorphism datum. -/
noncomputable abbrev HnnCompatibleMap (G : Type) [Group G] : Type :=
  Σ d : HnnDatum G, Σ f : G →* G, {y : G // ∀ a : d.A, y * f ↑a = f (d.iso a : G) * y}
noncomputable abbrev HnnCompatibleMapOf {G : Type} [Group G] (d : HnnDatum G) (x : HnnCompatibleMap G) : Prop := x.1 = d
/-- Associated source element. -/
noncomputable abbrev HnnAssociatedElement (G : Type) [Group G] : Type :=
  Σ d : HnnDatum G, ↥d.A
noncomputable abbrev HnnAssociatedElementOf {G : Type} [Group G] (d : HnnDatum G) (x : HnnAssociatedElement G) : Prop := x.1 = d
noncomputable abbrev HnnStableConjugate {G : Type} [Group G] (x : HnnAssociatedElement G) : HnnElement G := ⟨x.1,HNNExtension.t * HNNExtension.of x.2.val * HNNExtension.t⁻¹⟩
noncomputable abbrev HnnEquivalenceImage {G : Type} [Group G] (x : HnnAssociatedElement G) : HnnElement G := ⟨x.1,HNNExtension.of (x.1.iso x.2 : G)⟩
noncomputable abbrev UniversalHnnMap {G : Type} [Group G] (x : HnnCompatibleMap G) : G → G := fun g => HNNExtension.lift (φ := x.1.iso) x.2.1 x.2.2.val x.2.2.property (HNNExtension.of g)
noncomputable abbrev OriginalHnnMap {G : Type} [Group G] (x : HnnCompatibleMap G) : G → G := x.2.1
noncomputable abbrev UniversalHnnStable {G : Type} [Group G] (x : HnnCompatibleMap G) : G := HNNExtension.lift (φ := x.1.iso) x.2.1 x.2.2.val x.2.2.property HNNExtension.t
noncomputable abbrev OriginalHnnStable {G : Type} [Group G] (x : HnnCompatibleMap G) : G := x.2.2.val
/-- Nonidentity letter in the free product of copies. -/
noncomputable abbrev NontrivialCopyLetter (I M : Type) [Monoid M] : Type :=
  I × {x : M // x ≠ 1}
noncomputable abbrev CopyLetterElement {M I : Type} [Monoid M] (x : NontrivialCopyLetter I M) : M := x.2.val
noncomputable abbrev CopyLetterEmbedding {M I : Type} [Monoid M] (x : NontrivialCopyLetter I M) : MonoidCopiesData I M := Monoid.CoprodI.of (i := x.1) x.2.val
noncomputable abbrev CopyLetterWord {M I : Type} [Monoid M] (x : NontrivialCopyLetter I M) : MonoidTreeData I M := ⟨x.1,x.1,Monoid.CoprodI.NeWord.singleton x.2.val x.2.property⟩
noncomputable abbrev CopyFirstLetter {M I : Type} [Monoid M] (x : MonoidTreeData I M) : M := Monoid.CoprodI.NeWord.head x.2.2
noncomputable abbrev CopyLastLetter {M I : Type} [Monoid M] (x : MonoidTreeData I M) : M := Monoid.CoprodI.NeWord.last x.2.2
noncomputable abbrev CopyTreeProduct {M I : Type} [Monoid M] (x : MonoidTreeData I M) : MonoidCopiesData I M := Monoid.CoprodI.NeWord.prod x.2.2
/-- Marked endomorphism system on copies. -/
noncomputable abbrev CopyMapEvaluation (I M : Type) [Monoid M] : Type :=
  (I → M →* M) × I × M
noncomputable abbrev CopyInducedMap {M I : Type} [Monoid M] (x : CopyMapEvaluation I M) : M := Monoid.CoprodI.lift (M := fun _ : I => M) x.1 (Monoid.CoprodI.of (i := x.2.1) x.2.2)
noncomputable abbrev CopyPrescribedValue {M I : Type} [Monoid M] (x : CopyMapEvaluation I M) : M := x.1 x.2.1 x.2.2
/-- Marked base element. -/
noncomputable abbrev AmalgamBaseChoice (G : Type) [Group G] : Type 1 :=
  Σ d : AmalgamData G, d.I × G
noncomputable abbrev AmalgamBaseChoiceOf {G : Type} [Group G] (d : AmalgamData G) (x : AmalgamBaseChoice G) : Prop := x.1 = d
/-- Compatible map system. -/
noncomputable abbrev AmalgamCompatibleSystem (G : Type) [Group G] : Type 1 :=
  Σ d : AmalgamData G, letI := d.groups; {f : (∀ i, d.F i →* G) × (G →* G) // ∀ i, (f.1 i).comp (d.maps i) = f.2}
noncomputable abbrev AmalgamCompatibleSystemOf {G : Type} [Group G] (d : AmalgamData G) (x : AmalgamCompatibleSystem G) : Prop := x.1 = d
noncomputable abbrev AmalgamBaseInclusion {G : Type} [Group G] (x : AmalgamBaseChoice G) : AmalgamElement G := letI := x.1.groups; ⟨x.1,Monoid.PushoutI.base x.1.maps x.2.2⟩
noncomputable abbrev AmalgamFactorInclusion {G : Type} [Group G] (x : AmalgamBaseChoice G) : AmalgamElement G := letI := x.1.groups; ⟨x.1,Monoid.PushoutI.of x.2.1 (x.1.maps x.2.1 x.2.2)⟩
noncomputable abbrev AmalgamCoproductInclusion {G : Type} [Group G] (x : AmalgamBaseChoice G) : AmalgamElement G := letI := x.1.groups; ⟨x.1,Monoid.PushoutI.ofCoprodI (Monoid.CoprodI.of (i := x.2.1) (x.1.maps x.2.1 x.2.2))⟩
noncomputable abbrev AmalgamLiftedSystem {G : Type} [Group G] (x : AmalgamCompatibleSystem G) : G → G := letI := x.1.groups; fun g => (Monoid.PushoutI.lift (φ := x.1.maps) x.2.val.1 x.2.val.2 x.2.property) (Monoid.PushoutI.base x.1.maps g)
noncomputable abbrev AmalgamEquivalenceSystem {G : Type} [Group G] (x : AmalgamCompatibleSystem G) : G → G := letI := x.1.groups; fun g => (Monoid.PushoutI.homEquiv (φ := x.1.maps)).symm x.2 (Monoid.PushoutI.base x.1.maps g)
noncomputable abbrev AmalgamChosenSystem {G : Type} [Group G] (x : AmalgamCompatibleSystem G) : G → G := letI := x.1.groups; fun g => x.2.val.2 g
section JBOrderedLanguageInterpretationsModels
open FirstOrder FirstOrder.Language
/-- a first order interpretation of natural number order -/
abbrev JBOrderLanguageModel : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ o : L.IsOrdered, {s : L.Structure ℕ // @OrderedStructure L ℕ o inferInstance s}
noncomputable abbrev JBOrderLanguageModelProperty (x : JBOrderLanguageModel) : Prop := by
  rcases x with ⟨L,o,⟨s,h⟩⟩
  exact letI := o; letI := s; L.noTopOrderSentence.Realize ℕ ∧ ¬L.noBotOrderSentence.Realize ℕ ∧ ¬L.denselyOrderedSentence.Realize ℕ
/-- an ordered interpretation and two terms with their assignments -/
abbrev JBOrderTermModel : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ o : L.IsOrdered, {s : L.Structure ℕ // @OrderedStructure L ℕ o inferInstance s} × L.Term (ℕ ⊕ Fin 1) × L.Term (ℕ ⊕ Fin 1) × (ℕ → ℕ) × (Fin 1 → ℕ)
noncomputable abbrev JBOrderTermModelProperty (x : JBOrderTermModel) : Prop := by
  rcases x with ⟨L,o,⟨s,h⟩,t,u,v,xs⟩
  exact letI := o; letI := s; ((t.le u).Realize v xs ↔ t.realize (Sum.elim v xs) ≤ u.realize (Sum.elim v xs)) ∧ ((t.lt u).Realize v xs ↔ t.realize (Sum.elim v xs) < u.realize (Sum.elim v xs))
end JBOrderedLanguageInterpretationsModels
section JBRingLanguageOperationsModels
open FirstOrder FirstOrder.Language FirstOrder.Ring
local instance : CompatibleRing ℚ := compatibleRingOfRing ℚ
/-- two ring terms and a rational valuation -/
abbrev JBRingSymbolEvaluation : Type _ := FirstOrder.Language.ring.Term ℕ × FirstOrder.Language.ring.Term ℕ × (ℕ → ℚ)
noncomputable abbrev JBRingSymbolEvaluationProperty (x : JBRingSymbolEvaluation) : Prop := by
  rcases x with ⟨t,u,v⟩
  exact (addFunc.apply₂ t u).realize v = t.realize v + u.realize v ∧ (mulFunc.apply₂ t u).realize v = t.realize v * u.realize v ∧ (negFunc.apply₁ t).realize v = -t.realize v ∧ (Constants.term zeroFunc).realize v = 0 ∧ (Constants.term oneFunc).realize v = 1
/-- a ring equivalence of the rationals -/
abbrev JBRingSymbolIsomorphism : Type _ := ℚ ≃+* ℚ
noncomputable abbrev JBRingSymbolIsomorphismProperty (x : JBRingSymbolIsomorphism) : Prop := by
  let e := x
  exact ∀ x : ℚ, (languageEquivEquivRingEquiv.symm e) x = e x
end JBRingLanguageOperationsModels
section JBMonicPolynomialSentencesModels
open FirstOrder FirstOrder.Language FirstOrder.Ring
local instance : CompatibleRing ℚ := compatibleRingOfRing ℚ
/-- a degree with rational coefficients and evaluation point -/
abbrev JBMonicPolynomialValue : Type _ := Σ n : ℕ, Fin (n+1) → ℚ
noncomputable abbrev JBMonicPolynomialValueProperty (x : JBMonicPolynomialValue) : Prop := by
  rcases x with ⟨n,v⟩
  exact (termOfFreeCommRing (FirstOrder.Field.genericMonicPoly n)).realize v = FreeCommRing.lift v (FirstOrder.Field.genericMonicPoly n)
/-- the degree of a monic polynomial -/
abbrev JBMonicRootSentence : Type _ := ℕ
noncomputable abbrev JBMonicRootSentenceProperty (x : JBMonicRootSentence) : Prop := by
  let n := x
  exact (FirstOrder.Field.genericMonicPolyHasRoot n).Realize ℚ ↔ ∀ p : {p : Polynomial ℚ // p.Monic ∧ p.natDegree = n}, ∃ x, p.val.eval x = 0
/-- a natural numeral in the rational ring language -/
abbrev JBCharacteristicSentence : Type _ := ℕ
noncomputable abbrev JBCharacteristicSentenceProperty (x : JBCharacteristicSentence) : Prop := by
  let n := x
  exact (FirstOrder.Field.eqZero n).Realize ℚ ↔ n = 0
end JBMonicPolynomialSentencesModels
section JBHomomorphismSubstructuresModels
open FirstOrder FirstOrder.Language
/-- a structure and a language endomorphism -/
abbrev JBLanguageRange : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Hom ℕ ℕ
noncomputable abbrev JBLanguageRangeProperty (x : JBLanguageRange) : Prop := by
  rcases x with ⟨L,s,f⟩
  exact letI := s; f.range.subtype.toHom.comp (Hom.codRestrict f.range f f.mem_range_self) = f
/-- a pair of endomorphisms in the same language -/
abbrev JBLanguageEqualizer : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Hom ℕ ℕ × L.Hom ℕ ℕ
noncomputable abbrev JBLanguageEqualizerProperty (x : JBLanguageEqualizer) : Prop := by
  rcases x with ⟨L,s,f,g⟩
  exact letI := s; f.domRestrict (f.eqLocus g) = g.domRestrict (f.eqLocus g)
end JBHomomorphismSubstructuresModels
section JBSubstructureImagesModels
open FirstOrder FirstOrder.Language
/-- a structure with a self embedding -/
abbrev JBLanguageEmbeddingRange : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Embedding ℕ ℕ
noncomputable abbrev JBLanguageEmbeddingRangeProperty (x : JBLanguageEmbeddingRange) : Prop := by
  rcases x with ⟨L,s,f⟩
  exact letI := s; f.toHom.range.subtype.comp (Embedding.codRestrict f.toHom.range f f.toHom.mem_range_self) = f ∧ ∀ x, (f.equivRange x : ℕ) = f x
/-- an embedding and a substructure of its source -/
abbrev JBLanguageEmbeddingImage : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Embedding ℕ ℕ × L.Substructure ℕ
noncomputable abbrev JBLanguageEmbeddingImageProperty (x : JBLanguageEmbeddingImage) : Prop := by
  rcases x with ⟨L,s,f,p⟩
  exact letI := s; ∀ x : p, (f.substructureEquivMap p x : ℕ) = f.domRestrict p x
end JBSubstructureImagesModels
section JBSubstructureInclusionsModels
open FirstOrder FirstOrder.Language
/-- a pair of nested substructures -/
abbrev JBSubstructureInclusion : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; Σ p : L.Substructure ℕ, {q : L.Substructure ℕ // p ≤ q}
noncomputable abbrev JBSubstructureInclusionProperty (x : JBSubstructureInclusion) : Prop := by
  rcases x with ⟨L,s,p,⟨q,h⟩⟩
  exact letI := s; q.subtype.comp (Substructure.inclusion h) = p.subtype
/-- a structure and a substructure -/
abbrev JBSubstructureTop : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Substructure ℕ
noncomputable abbrev JBSubstructureTopProperty (x : JBSubstructureTop) : Prop := by
  rcases x with ⟨L,s,p⟩
  exact letI := s; ∀ x : p, Substructure.topEquiv (Substructure.inclusion (show p ≤ ⊤ from le_top) x) = p.subtype x
end JBSubstructureInclusionsModels
section JBSubstructureAdjunctionsModels
open FirstOrder FirstOrder.Language
/-- a homomorphism and substructure -/
abbrev JBSubstructureInjective : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; {f : L.Hom ℕ ℕ // Function.Injective f} × L.Substructure ℕ
noncomputable abbrev JBSubstructureInjectiveProperty (x : JBSubstructureInjective) : Prop := by
  rcases x with ⟨L,s,⟨f,h⟩,p⟩
  exact letI := s; let a := Substructure.gciMapComap h; a.choice (p.map f) (by rw [a.u_l_eq]) = p
/-- a homomorphism and substructure -/
abbrev JBSubstructureSurjective : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; {f : L.Hom ℕ ℕ // Function.Surjective f} × L.Substructure ℕ
noncomputable abbrev JBSubstructureSurjectiveProperty (x : JBSubstructureSurjective) : Prop := by
  rcases x with ⟨L,s,⟨f,h⟩,p⟩
  exact letI := s; let a := Substructure.giMapComap h; a.choice (p.comap f) (by rw [a.l_u_eq]) = p
end JBSubstructureAdjunctionsModels
section JBPartialLanguageEquivalencesModels
open FirstOrder FirstOrder.Language
/-- a structure with a self embedding -/
abbrev JBTotalPartialEquivalence : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Embedding ℕ ℕ
noncomputable abbrev JBTotalPartialEquivalenceProperty (x : JBTotalPartialEquivalence) : Prop := by
  rcases x with ⟨L,s,f⟩
  exact letI := s; FirstOrder.Language.PartialEquiv.toEmbeddingOfEqTop (f := f.toPartialEquiv) rfl = f
/-- a structure with an isomorphism of substructures -/
abbrev JBPartialLanguageEmbedding : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.PartialEquiv ℕ ℕ
noncomputable abbrev JBPartialLanguageEmbeddingProperty (x : JBPartialLanguageEmbedding) : Prop := by
  rcases x with ⟨L,s,f⟩
  exact letI := s; ∀ x : f.dom, f.toEmbedding x = (f.toEquiv x : ℕ)
/-- a partial isomorphism and substructures on either side -/
abbrev JBPartialLanguageRestriction : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; Σ f : L.PartialEquiv ℕ ℕ, {p : L.Substructure ℕ // p ≤ f.dom} × {q : L.Substructure ℕ // q ≤ f.cod}
noncomputable abbrev JBPartialLanguageRestrictionProperty (x : JBPartialLanguageRestriction) : Prop := by
  rcases x with ⟨L,s,f,⟨p,h⟩,⟨q,j⟩⟩
  exact letI := s; (f.domRestrict h).dom = p ∧ (f.codRestrict j).cod = q
end JBPartialLanguageEquivalencesModels
section JBElementaryMapComparisonsModels
open FirstOrder FirstOrder.Language
/-- a self embedding preserving the truth of formulas -/
abbrev JBElementaryUnit : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.ElementaryEmbedding ℕ ℕ
noncomputable abbrev JBElementaryUnitProperty (x : JBElementaryUnit) : Prop := by
  rcases x with ⟨L,s,e⟩
  exact letI := s; (e.comp (ElementaryEmbedding.refl L ℕ)).toHom = e.toHom ∧ ((ElementaryEmbedding.refl L ℕ).comp e).toHom = e.toHom
/-- an isomorphism of a structure with itself -/
abbrev JBElementaryIso : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.Equiv ℕ ℕ
noncomputable abbrev JBElementaryIsoProperty (x : JBElementaryIso) : Prop := by
  rcases x with ⟨L,s,e⟩
  exact letI := s; let t := e.toEmbedding.toElementaryEmbedding (by intro n φ x a h; exact ⟨e.symm a, by simpa using h⟩); ∀ x, t x = e.toElementaryEmbedding x
end JBElementaryMapComparisonsModels
section JBTotalLanguageMapsModels
open FirstOrder FirstOrder.Language
/-- a partial isomorphism defined and surjective everywhere -/
abbrev JBTotalLanguageMap : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; {f : L.PartialEquiv ℕ ℕ // f.dom = ⊤ ∧ f.cod = ⊤}
noncomputable abbrev JBTotalLanguageMapProperty (x : JBTotalLanguageMap) : Prop := by
  rcases x with ⟨L,s,⟨f,h,k⟩⟩
  exact letI := s; (FirstOrder.Language.PartialEquiv.toEquivOfEqTop h k).toEmbedding = FirstOrder.Language.PartialEquiv.toEmbeddingOfEqTop h
/-- a structure with a distinguished elementary substructure -/
abbrev JBElementaryInclusion : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ s : L.Structure ℕ, letI := s; L.ElementarySubstructure ℕ
noncomputable abbrev JBElementaryInclusionProperty (x : JBElementaryInclusion) : Prop := by
  rcases x with ⟨L,s,p⟩
  exact letI := s; Function.Injective p.subtype
end JBTotalLanguageMapsModels
section JBRealizedCompleteTypesModels
open FirstOrder FirstOrder.Language
/-- a theory, a model and a countable tuple -/
abbrev JBTypeRealization : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Σ M : Theory.ModelType.{0,0,0} T, ℕ → M
noncomputable abbrev JBTypeRealizationProperty (x : JBTypeRealization) : Prop := by
  rcases x with ⟨L,T,M,v⟩
  exact T.typeOf v ∈ T.realizedTypes M ℕ
/-- a tuple in a model and a formula -/
abbrev JBTypeMembership : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Σ M : Theory.ModelType.{0,0,0} T, (ℕ → M) × L.Formula ℕ
noncomputable abbrev JBTypeMembershipProperty (x : JBTypeMembership) : Prop := by
  rcases x with ⟨L,T,M,v,φ⟩
  exact T.typeOf v ∈ T.typesWith (Formula.equivSentence φ) ↔ φ.Realize v
end JBRealizedCompleteTypesModels
section JBInducedLanguageStructuresModels
open FirstOrder FirstOrder.Language
/-- a structure with a permutation of its carrier -/
abbrev JBInducedStructure : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × _root_.Equiv.Perm ℕ
noncomputable abbrev JBInducedStructureProperty (x : JBInducedStructure) : Prop := by
  rcases x with ⟨L,s,e⟩
  exact letI := s; ∀ x : ℕ, (e.bundledInducedEquiv L x : e.bundledInduced L) = e.inducedStructureEquiv (L := L) x ∧ e.inducedStructureEquiv (L := L) x = e x
/-- an interpreted function symbol and a proposed value -/
abbrev JBGraphFormula : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.Functions n × (Fin n → ℕ) × ℕ
noncomputable abbrev JBGraphFormulaProperty (x : JBGraphFormula) : Prop := by
  rcases x with ⟨L,n,s,f,x,y⟩
  exact letI := s; (Formula.graph f).Realize (Fin.cons y x : Fin (n+1) → ℕ) ↔ Structure.funMap f x = y
end JBInducedLanguageStructuresModels
section JBModelCarrierChangesModels
open FirstOrder FirstOrder.Language
/-- a model and a subtheory -/
abbrev JBSubtheoryCarrier : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Theory.ModelType.{0,0,0} T × {U : L.Theory // U ⊆ T}
noncomputable abbrev JBSubtheoryCarrierProperty (x : JBSubtheoryCarrier) : Prop := by
  rcases x with ⟨L,T,M,⟨U,h⟩⟩
  exact M.subtheoryModel h = (M.subtheoryModel h).is_model.bundled ∧ (M.subtheoryModel h).Carrier = M.Carrier
/-- a model with a small carrier -/
abbrev JBSmallModelCarrier : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ T : L.Theory, Theory.ModelType.{0,0,0} T
noncomputable abbrev JBSmallModelCarrierProperty (x : JBSmallModelCarrier) : Prop := by
  rcases x with ⟨L,T,M⟩
  exact Nonempty ((Theory.ModelType.shrink.{0,0,0,0} M).Carrier ≃ (Theory.ModelType.ulift.{0,0,0,0} M).Carrier)
end JBModelCarrierChangesModels
/-- Parallel morphism comparison. -/
noncomputable abbrev ExtensionDifferencePoint (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ Q : ExtensionData R A, d.Hom Q × d.Hom Q × d.Ring
noncomputable abbrev ExtensionDifferencePointOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : ExtensionDifferencePoint R A) : Prop := x.1 = d
/-- Bidirectional homology comparison. -/
noncomputable abbrev ExtensionHomologyComparison (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ Q : ExtensionData R A, d.Hom Q × Q.Hom d × d.H1Cotangent
noncomputable abbrev ExtensionHomologyComparisonOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : ExtensionHomologyComparison R A) : Prop := x.1 = d
noncomputable abbrev DifferenceByDifferential {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionDifferencePoint R A) : ExtensionCotangentData R A := ⟨x.2.1,Algebra.Extension.Hom.sub x.2.2.1 x.2.2.2.1 (TensorProduct.tmul x.1.Ring (1 : A) (KaehlerDifferential.D R x.1.Ring x.2.2.2.2))⟩
noncomputable abbrev DifferenceFromKernel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionDifferencePoint R A) : ExtensionCotangentData R A := ⟨x.2.1,Algebra.Extension.Cotangent.mk (Algebra.Extension.Hom.subToKer x.2.2.1 x.2.2.2.1 x.2.2.2.2)⟩
noncomputable abbrev FirstHomologyRoundTrip {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionHomologyComparison R A) : ExtensionFirstData R A := ⟨x.1,Algebra.Extension.H1Cotangent.map x.2.2.2.1 (Algebra.Extension.H1Cotangent.equiv x.2.2.1 x.2.2.2.1 x.2.2.2.2)⟩
noncomputable abbrev FirstHomologyDeparture {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionHomologyComparison R A) : ExtensionFirstData R A := ⟨x.1,x.2.2.2.2⟩
/-- Marked algebra surjection. -/
noncomputable abbrev MarkedAlgebraSurjection (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ S : CommAlgCat.{0} R, {f : S →ₐ[R] A // Function.Surjective f} × A
noncomputable abbrev ExtensionFromAlgebraSurjection {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedAlgebraSurjection R A) : ExtensionData R A := Algebra.Extension.ofSurjective x.2.1.val x.2.1.property
noncomputable abbrev TargetOfAlgebraSurjection {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedAlgebraSurjection R A) : A := x.2.2
noncomputable abbrev TrivialExtensionPoint {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedAlgebraSurjection R A) : ExtensionRingData R A := ⟨Algebra.Extension.self R A,x.2.2⟩
noncomputable abbrev UniversalVariableImage {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (x : ExtensionData R A) : ExtensionRingData R A := ⟨x,(Algebra.Extension.defaultHom R A x).toRingHom (MvPolynomial.X a)⟩
/-- Tensor of generator polynomials. -/
noncomputable abbrev ExtendedGeneratorTensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Σ B : CommAlgCat.{0} R, TensorProduct R B d.2.Ring
noncomputable abbrev ExtendedGeneratorTensorOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : ExtendedGeneratorTensor R A) : Prop := x.1 = d
/-- Polynomial over extended scalars. -/
noncomputable abbrev ExtendedGeneratorPolynomial (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Σ B : CommAlgCat.{0} R, MvPolynomial d.1 B
noncomputable abbrev ExtendedGeneratorPolynomialOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : ExtendedGeneratorPolynomial R A) : Prop := x.1 = d
noncomputable abbrev TensorToGeneratorPolynomial {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtendedGeneratorTensor R A) : ExtendedGeneratorPolynomial R A := ⟨x.1,x.2.1,(Algebra.Generators.baseChangeFromBaseChange x.1.2 x.2.1).toRingHom x.2.2⟩
noncomputable abbrev GeneratorPolynomialToTensor {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtendedGeneratorPolynomial R A) : ExtendedGeneratorTensor R A := ⟨x.1,x.2.1,(Algebra.Generators.baseChangeToBaseChange x.1.2 x.2.1).toRingHom x.2.2⟩
/-- Relative generator index. -/
noncomputable abbrev GeneratorSectionOverSubalgebra (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Subalgebra R A × d.1
noncomputable abbrev GeneratorSectionOverSubalgebraOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : GeneratorSectionOverSubalgebra R A) : Prop := x.1 = d
/-- Polynomial over an intermediate subalgebra. -/
noncomputable abbrev IntermediateGeneratorPolynomial (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Σ B : Subalgebra R A, MvPolynomial d.1 B
noncomputable abbrev IntermediateGeneratorPolynomialOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : IntermediateGeneratorPolynomial R A) : Prop := x.1 = d
/-- Relative section argument. -/
noncomputable abbrev IntermediateGeneratorSection (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ _ : GeneratorFamilyData R A, Subalgebra R A × A
noncomputable abbrev IntermediateGeneratorSectionOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : IntermediateGeneratorSection R A) : Prop := x.1 = d
noncomputable abbrev IntermediateGeneratorVariable {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorSectionOverSubalgebra R A) : IntermediateGeneratorPolynomial R A := ⟨x.1,x.2.1,MvPolynomial.X x.2.2⟩
noncomputable abbrev IntermediateGeneratorImage {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorSectionOverSubalgebra R A) : IntermediateGeneratorPolynomial R A := ⟨x.1,x.2.1,(Algebra.Generators.toExtendScalars (S := x.2.1) x.1.2).toAlgHom (MvPolynomial.X x.2.2)⟩
noncomputable abbrev IntermediateGeneratorLift {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : IntermediateGeneratorSection R A) : IntermediateGeneratorPolynomial R A := ⟨x.1,x.2.1,(Algebra.Generators.extendScalars (S := x.2.1) x.1.2).σ x.2.2⟩
noncomputable abbrev IntermediateGeneratorMap {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : IntermediateGeneratorSection R A) : IntermediateGeneratorPolynomial R A := ⟨x.1,x.2.1,MvPolynomial.map (algebraMap R x.2.1) (x.1.2.σ x.2.2)⟩
/-- Cotangent homology class. -/
noncomputable abbrev GeneratorHomologyClass (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, d.2.toExtension.H1Cotangent
noncomputable abbrev GeneratorHomologyClassOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : GeneratorHomologyClass R A) : Prop := x.1 = d
/-- Homology transport datum. -/
noncomputable abbrev FirstHomologyTransport (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  Σ _ : AlgebraFirstHomology R A, (A ≃ₐ[R] A)
noncomputable abbrev FirstHomologyTransportOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : AlgebraFirstHomology R A) (x : FirstHomologyTransport R A) : Prop := x.1 = d
noncomputable abbrev GeneratorClassIntrinsic {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorHomologyClass R A) : AlgebraFirstHomology R A := Algebra.Generators.equivH1Cotangent x.1.2 x.2
noncomputable abbrev GeneratorClassUniversal {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorHomologyClass R A) : AlgebraFirstHomology R A := Algebra.Generators.H1Cotangent.equiv x.1.2 (Algebra.Generators.self R A) x.2
noncomputable abbrev FirstHomologyViaEquivalence {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FirstHomologyTransport R A) : AlgebraFirstHomology R A := Algebra.H1Cotangent.mapEquiv R A A x.2 x.1
noncomputable abbrev FirstHomologyViaMap {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FirstHomologyTransport R A) : AlgebraFirstHomology R A := let f := fun {B : Type} [CommRing B] [Algebra R B] (e : A ≃ₐ[R] B) => letI := e.toRingHom.toAlgebra; letI : IsScalarTower R A B := .of_algebraMap_eq' e.toAlgHom.comp_algebraMap.symm; Algebra.H1Cotangent.map R R A B x.1; f x.2
/-- Relation index pair. -/
noncomputable abbrev SubmersiveCoordinatePair (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, d.2.1.val × d.2.1.val
noncomputable abbrev SubmersiveCoordinatePairOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : SubmersiveCoordinatePair R A) : Prop := x.1 = d
noncomputable abbrev SubmersiveDifferentialValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveCoordinatePair R A) : A := letI := x.1.2.1.property; let q := x.1.2.2.toPreSubmersivePresentation; MvPolynomial.aeval q.val (Algebra.PreSubmersivePresentation.differential q (Algebra.PreSubmersivePresentation.basis q x.2.2) x.2.1)
noncomputable abbrev SubmersivePartialValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveCoordinatePair R A) : A := letI := x.1.2.1.property; let q := x.1.2.2.toPreSubmersivePresentation; MvPolynomial.aeval q.val (MvPolynomial.pderiv (q.map x.2.1) (q.relation x.2.2))
/-- Polynomial residue class. -/
noncomputable abbrev PresentationQuotientClass (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : AlgebraPresentationData R A, d.2.2.Quotient
noncomputable abbrev PresentationQuotientClassOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : AlgebraPresentationData R A) (x : PresentationQuotientClass R A) : Prop := x.1 = d
noncomputable abbrev PresentationResidueValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationQuotientClass R A) : A := Algebra.Presentation.quotientEquiv x.1.2.2 x.2
noncomputable abbrev PresentationResidueLift {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (a : A) (d : AlgebraPresentationData R A) : PresentationQuotientClass R A := ⟨d,d.2.2.quotientEquiv.symm a⟩
/-- Polynomial in no variables. -/
noncomputable abbrev NullaryPolynomial (R : Type) [CommRing R] : Type :=
  MvPolynomial PEmpty.{1} R
noncomputable abbrev ScalarGeneratorLift {R : Type} [CommRing R] (x : R) : NullaryPolynomial R := (Algebra.Generators.id (R := R)).σ x
noncomputable abbrev ScalarPresentationLift {R : Type} [CommRing R] (x : R) : NullaryPolynomial R := (Algebra.Presentation.id.{0,0,0} R).σ x
noncomputable abbrev ScalarSubmersiveLift {R : Type} [CommRing R] (x : R) : NullaryPolynomial R := (Algebra.SubmersivePresentation.id.{0,0,0} R).σ x
noncomputable abbrev EmptyVariablesValue {R : Type} [CommRing R] (x : NullaryPolynomial R) : R := MvPolynomial.aeval (R := R) (PEmpty.elim : PEmpty.{1} → R) x
/-- Presubmersive model over a subring. -/
noncomputable abbrev RelativePresubmersiveModel (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, letI := d.2.1.property; Σ B : {b : Subalgebra ℤ R // d.2.2.HasCoeffs b}, letI := B.property; Algebra.PreSubmersivePresentation B.val (d.2.2.ModelOfHasCoeffs B.val) d.1 d.2.1.val
noncomputable abbrev RelativePresubmersiveModelOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : RelativePresubmersiveModel R A) : Prop := x.1 = d
noncomputable abbrev DirectPresubmersiveModel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveData R A) : RelativePresubmersiveModel R A := letI := x.2.1.property; let B := Algebra.adjoin ℤ x.2.2.coeffs; letI h : x.2.2.HasCoeffs B := ⟨fun r hr => ⟨⟨r,Algebra.subset_adjoin hr⟩,rfl⟩⟩; ⟨x,⟨B,h⟩,Algebra.PreSubmersivePresentation.ofHasCoeffs x.2.2.toPreSubmersivePresentation B⟩
noncomputable abbrev UnderlyingSubmersiveModel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveData R A) : RelativePresubmersiveModel R A := letI := x.2.1.property; let B := Algebra.adjoin ℤ x.2.2.coeffs; letI h : x.2.2.HasCoeffs B := ⟨fun r hr => ⟨⟨r,Algebra.subset_adjoin hr⟩,rfl⟩⟩; ⟨x,⟨B,h⟩,(Algebra.SubmersivePresentation.ofHasCoeffs x.2.2 B).toPreSubmersivePresentation⟩
/-- Marked relation in a presentation tower. -/
noncomputable abbrev MarkedUpperRelation (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ B : Subalgebra R A, AlgebraPresentationData R B × (Σ q : AlgebraPresentationData B A, q.2.1)
noncomputable abbrev CompositeUpperEquation {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedUpperRelation R A) : GeneratorPolynomialData R A := let p := x.2.1.2.2; let q := x.2.2.1.2.2; let r := x.2.2.2; ⟨⟨_,(q.comp p).toGenerators⟩,(q.comp p).relation (.inl r)⟩
noncomputable abbrev LiftUpperEquation {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedUpperRelation R A) : GeneratorPolynomialData R A := let p := x.2.1.2.2; let q := x.2.2.1.2.2; let r := x.2.2.2; ⟨⟨_,(q.comp p).toGenerators⟩,Algebra.Presentation.compRelationAux q p r⟩
noncomputable abbrev LiftUpperEquationKernel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedUpperRelation R A) : GeneratorPolynomialData R A := let p := x.2.1.2.2; let q := x.2.2.1.2.2; let r := x.2.2.2; ⟨⟨_,(q.comp p).toGenerators⟩,(Algebra.Generators.kerCompPreimage q.toGenerators p.toGenerators ⟨q.relation r,q.relation_mem_ker r⟩).val⟩
/-- a floating point configuration and sign -/
abbrev JBSignedFloatZero : Type _ := FP.FloatCfg × Bool
noncomputable abbrev JBSignedFloatZeroProperty (x : JBSignedFloatZero) : Prop := by
  rcases x with ⟨c,s⟩
  exact letI := c; let z := FP.Float.zero s; z.isZero = true ∧ ∃ h : z.isFinite = true, FP.toRat z h = 0
/-- an index list and a family of sets -/
abbrev JBProductRestrictions : Type _ := List ℕ × (ℕ → Set ℕ)
noncomputable abbrev JBProductRestrictionsProperty (x : JBProductRestrictions) : Prop := by
  rcases x with ⟨l,t⟩
  exact List.TProd.mk (α := fun _ : ℕ => ℕ) l ⁻¹' Set.tprod l t = {i | i ∈ l}.pi t
/-- a multiplicative map and an input -/
abbrev JBMonoidSingleton : Type _ := (ℕ →* ℕ) × ℕ
noncomputable abbrev JBMonoidSingletonProperty (x : JBMonoidSingleton) : Prop := by
  rcases x with ⟨f,a⟩
  exact SetSemiring.imageHom f (SetSemiring.singletonMonoidHom a) = SetSemiring.singletonMonoidHom (f a)
/-- a new index and value beside an indexed family -/
abbrev JBFiniteFamilyExtension : Type _ := Σ s : Finset ℕ, {a : ℕ // a ∉ s} × ℕ × (Π i ∈ s, ℕ)
noncomputable abbrev JBFiniteFamilyExtensionProperty (x : JBFiniteFamilyExtension) : Prop := by
  rcases x with ⟨s,⟨a,h⟩,b,f⟩
  exact Finset.consPiProd (fun _ => ℕ) h (Finset.prodPiCons (fun _ => ℕ) h (b,f)) = (b,f) ∧ Finset.insertPiProd (fun _ => ℕ) (a := a) (s := s) (Finset.prodPiInsert (fun _ => ℕ) (b,f)) = (b,f)
/-- a minuend and a subtrahend -/
abbrev JBNaturalDifference : Type _ := ℕ × ℕ
noncomputable abbrev JBNaturalDifferenceProperty (x : JBNaturalDifference) : Prop := by
  rcases x with ⟨a,b⟩
  exact Nat.psub' a b = Nat.psub a b
/-- a first comparison and a secondary comparison -/
abbrev JBTiedComparison : Type _ := Ordering × Ordering
noncomputable abbrev JBTiedComparisonProperty (x : JBTiedComparison) : Prop := by
  rcases x with ⟨a,b⟩
  exact Ordering.dthen a (fun _ => b) = a.then b
/-- two maps with the same target -/
abbrev JBPullbackSquare : Type _ := (ℕ → ℕ) × (ℕ → ℕ)
noncomputable abbrev JBPullbackSquareProperty (x : JBPullbackSquare) : Prop := by
  rcases x with ⟨f,g⟩
  exact Function.PullbackSelf.map_fst (f := f) (g := g) ⁻¹' Function.pullbackDiagonal f = Function.pullbackDiagonal (@Function.Pullback.snd ℕ ℕ ℕ f g)
/-- a natural number map and an embedding of its source -/
abbrev JBPullbackInclusion : Type _ := (ℕ → ℕ) × (ℕ ↪ ℕ)
noncomputable abbrev JBPullbackInclusionProperty (x : JBPullbackInclusion) : Prop := by
  rcases x with ⟨f,g⟩
  exact Function.mapPullback (f₁ := f ∘ g) (g₁ := f ∘ g) (f₂ := f) (g₂ := f) g id g rfl rfl ⁻¹' Function.pullbackDiagonal f = Function.pullbackDiagonal (f ∘ g)
/-- a permutation and a fixed size multiset -/
abbrev JBSymReindexing : Type _ := Σ n : ℕ, Equiv.Perm ℕ × Sym ℕ n
noncomputable abbrev JBSymReindexingProperty (x : JBSymReindexing) : Prop := by
  rcases x with ⟨n,e,s⟩
  exact Sym.map e.symm (Sym.equivCongr e s) = s
/-- a position in a nonempty finite ordinal -/
abbrev JBInitialInsertion : Type _ := Σ n : ℕ, Fin2 (n+1)
noncomputable abbrev JBInitialInsertionProperty (x : JBInitialInsertion) : Prop := by
  rcases x with ⟨n,i⟩
  exact Fin2.insertPerm .fz i = i
/-- a signed binary number and a truncation length -/
abbrev JBSignedDigits : Type _ := SNum × ℕ
noncomputable abbrev JBSignedDigitsProperty (x : JBSignedDigits) : Prop := by
  rcases x with ⟨z,n⟩
  exact (SNum.bits z (n+1)).head = SNum.head z
/-- a finite partition of the whole set of natural numbers -/
abbrev JBPartitionParts : Type _ := Finpartition (Set.univ : Set ℕ)
noncomputable abbrev JBPartitionPartsProperty (x : JBPartitionParts) : Prop := by
  let p := x
  exact p.isPartition_parts.finpartition = p
/-- an element with an occurrence index in a multiset -/
abbrev JBMultisetOccurrence : Type _ := Σ m : Multiset ℕ, Σ a : ℕ, Fin (m.count a)
noncomputable abbrev JBMultisetOccurrenceProperty (x : JBMultisetOccurrence) : Prop := by
  rcases x with ⟨m,a,i⟩
  exact (↑(m.mkToType a i) : ℕ) = a
/-- a predicate satisfied at some natural number -/
abbrev JBSearchBound : Type _ := {p : ℕ → Prop // ∃ n, p n}
noncomputable abbrev JBSearchBoundProperty (x : JBSearchBound) : Prop := by
  rcases x with ⟨p,h⟩
  exact WellFounded (Nat.Upto.GT p)
/-- two comparison symbols from equality and weak and strict inequality -/
abbrev JBStrengthComparison : Type _ := Mathlib.Ineq × Mathlib.Ineq
noncomputable abbrev JBStrengthComparisonProperty (x : JBStrengthComparison) : Prop := by
  rcases x with ⟨a,b⟩
  exact a.cmp b = .eq ↔ a = b
/-- a subgroup of permutations, a generator, a coset orbit and an exponent -/
abbrev JBCyclicCosetOrbit : Type _ := Σ H : Subgroup (Equiv.Perm ℕ), Σ g : Equiv.Perm ℕ, MulAction.orbitRel.Quotient (Subgroup.zpowers g) (Equiv.Perm ℕ ⧸ H) × ℤ
noncomputable abbrev JBCyclicCosetOrbitProperty (x : JBCyclicCosetOrbit) : Prop := by
  rcases x with ⟨H,g,q,k⟩
  exact Subgroup.quotientEquivSigmaZMod H g (g ^ k • q.out) = ⟨q,k⟩
/-- a transition function, initial state and attained result -/
abbrev JBStoppingTrace : Type _ := Σ f : PFun ℕ (ℕ ⊕ ℕ), {p : ℕ × ℕ // p.2 ∈ f.fix p.1}
noncomputable abbrev JBStoppingTraceProperty (x : JBStoppingTrace) : Prop := by
  rcases x with ⟨f,⟨⟨a,b⟩,h⟩⟩
  exact let v := PFun.fixInduction (C := fun _ => {x // b ∈ f.fix x}) h (fun x hx _ => ⟨x,hx⟩); let w := PFun.fixInduction' (C := fun _ => {x // Sum.inl b ∈ f x}) h (fun x hx => ⟨x,hx⟩) (fun _ _ _ _ t => t); v.val = a ∧ Sum.inl b ∈ f w.val
/-- a computation stream with an attained value -/
abbrev JBParallelWitness : Type _ := Σ S : Stream'.WSeq (Computation ℕ), {a // a ∈ Computation.parallel S}
noncomputable abbrev JBParallelWitnessProperty (x : JBParallelWitness) : Prop := by
  rcases x with ⟨S,⟨a,h⟩⟩
  exact let w := Computation.parallelRec (S := S) (fun n => {c // c ∈ S ∧ n ∈ c}) (fun c hc n hn => ⟨c,hc,hn⟩) h; w.val ∈ S ∧ a ∈ w.val
/-- a strictly decreasing list of natural numbers -/
abbrev JBDescendingLex : Type _ := List.chains (fun a b : ℕ => a < b)
noncomputable abbrev JBDescendingLexProperty (x : JBDescendingLex) : Prop := by
  let l := x
  exact Acc (List.lex_chains (fun a b : ℕ => a < b)) l
/-- a sequence from bottom to top in weak covering steps -/
abbrev JBFiniteFlagRange : Type _ := Σ n : ℕ, {f : Fin (n+1) → Set (Fin 3) // f 0 = ⊥ ∧ f (.last n) = ⊤ ∧ ∀ k : Fin n, f k.castSucc ⩿ f k.succ}
noncomputable abbrev JBFiniteFlagRangeProperty (x : JBFiniteFlagRange) : Prop := by
  rcases x with ⟨n,⟨f,h,l,c⟩⟩
  exact ∀ i, f i ∈ Flag.rangeFin f h l c
section JBFormulaWeakeningModels
open FirstOrder FirstOrder.Language
/-- a formula with three increasing bounds -/
abbrev JBFormulaBounds : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ k m n : ℕ, {_φ : L.BoundedFormula ℕ k // k ≤ m ∧ m ≤ n}
noncomputable abbrev JBFormulaBoundsProperty (x : JBFormulaBounds) : Prop := by
  rcases x with ⟨L,k,m,n,⟨φ,h,j⟩⟩
  exact (φ.castLE h).castLE j = φ.castLE (h.trans j)
/-- a formula with a finite variable bound -/
abbrev JBFormulaMapping : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.BoundedFormula ℕ n
noncomputable abbrev JBFormulaMappingProperty (x : JBFormulaMapping) : Prop := by
  rcases x with ⟨L,n,φ⟩
  exact (φ.mapTermRel (fun _ => id) (fun _ => id) fun _ => id) = φ
/-- two bounded formulas and a map of variable labels -/
abbrev JBFormulaRelabel : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ k n : ℕ, L.BoundedFormula ℕ k × L.BoundedFormula ℕ k × (ℕ → ℕ ⊕ Fin n)
noncomputable abbrev JBFormulaRelabelProperty (x : JBFormulaRelabel) : Prop := by
  rcases x with ⟨L,k,n,φ,ψ,g⟩
  exact (φ.imp ψ).relabel g = (φ.relabel g).imp (ψ.relabel g)
end JBFormulaWeakeningModels
section JBFormulaAssignmentsModels
open FirstOrder FirstOrder.Language
/-- a structure, a bounded formula and assignments outside the last variable -/
abbrev JBExistentialAssignment : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.BoundedFormula ℕ (n+1) × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBExistentialAssignmentProperty (x : JBExistentialAssignment) : Prop := by
  rcases x with ⟨L,n,s,φ,v,xs⟩
  exact letI := s; φ.ex.Realize v xs ↔ ∃ a : ℕ, φ.Realize v (Fin.snoc xs a)
/-- a formula interpreted after inserting variable slots -/
abbrev JBShiftAssignment : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n k : ℕ, L.Structure ℕ × L.BoundedFormula ℕ n × (ℕ → ℕ) × (Fin (n+k) → ℕ) × Fin (n+1)
noncomputable abbrev JBShiftAssignmentProperty (x : JBShiftAssignment) : Prop := by
  rcases x with ⟨L,n,k,s,φ,v,xs,m⟩
  exact letI := s; (φ.liftAt k m.val).Realize v xs ↔ φ.Realize v (xs ∘ fun i => if ↑i < m.val then Fin.castAdd k i else Fin.addNat i k)
end JBFormulaAssignmentsModels
section JBFormulaConstantsModels
open FirstOrder FirstOrder.Language
/-- a formula with natural number labels for free variables -/
abbrev JBNamedFormula : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Formula ℕ
noncomputable abbrev JBNamedFormulaProperty (x : JBNamedFormula) : Prop := by
  rcases x with ⟨L,φ⟩
  exact Formula.equivSentence.symm (Formula.equivSentence φ) = φ
/-- a function symbol and its argument terms with two kinds of variables -/
abbrev JBLeftVariables : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Functions n × (Fin n → L.Term (ℕ ⊕ ℕ))
noncomputable abbrev JBLeftVariablesProperty (x : JBLeftVariables) : Prop := by
  rcases x with ⟨L,n,f,t⟩
  exact (Term.func f t).varFinsetLeft = Finset.univ.biUnion (fun i => (t i).varFinsetLeft)
end JBFormulaConstantsModels
section JBFiniteFormulaFamiliesModels
open FirstOrder FirstOrder.Language
/-- a structure, indexed formulas and a variable assignment -/
abbrev JBBoundedFormulaFamily : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ k n : ℕ, L.Structure ℕ × (Fin k → L.BoundedFormula ℕ n) × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBBoundedFormulaFamilyProperty (x : JBBoundedFormulaFamily) : Prop := by
  rcases x with ⟨L,k,n,s,f,v,xs⟩
  exact letI := s; ((BoundedFormula.iInf f).Realize v xs ↔ ∀ b, (f b).Realize v xs) ∧ ((BoundedFormula.iSup f).Realize v xs ↔ ∃ b, (f b).Realize v xs)
/-- a structure, indexed formulas and a variable assignment -/
abbrev JBFormulaFamily : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ k : ℕ, L.Structure ℕ × (Fin k → L.Formula ℕ) × (ℕ → ℕ)
noncomputable abbrev JBFormulaFamilyProperty (x : JBFormulaFamily) : Prop := by
  rcases x with ⟨L,k,s,f,v⟩
  exact letI := s; ((Formula.iInf f).Realize v ↔ ∀ b, (f b).Realize v) ∧ ((Formula.iSup f).Realize v ↔ ∃ b, (f b).Realize v)
end JBFiniteFormulaFamiliesModels
section JBQuantifierBlocksModels
open FirstOrder FirstOrder.Language
/-- a structure, bounded formula and free variable assignment -/
abbrev JBQuantifierBlock : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.BoundedFormula ℕ n × (ℕ → ℕ)
noncomputable abbrev JBQuantifierBlockProperty (x : JBQuantifierBlock) : Prop := by
  rcases x with ⟨L,n,s,φ,v⟩
  exact letI := s; (φ.alls.Realize v ↔ ∀ xs : Fin n → ℕ, φ.Realize v xs) ∧ (φ.exs.Realize v ↔ ∃ xs : Fin n → ℕ, φ.Realize v xs)
/-- a structure and a formula with indexed variables -/
abbrev JBIndexedQuantifierBlock : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.Formula (ℕ ⊕ Fin n) × (ℕ → ℕ)
noncomputable abbrev JBIndexedQuantifierBlockProperty (x : JBIndexedQuantifierBlock) : Prop := by
  rcases x with ⟨L,n,s,φ,v⟩
  exact letI := s; ((φ.iAlls (Fin n)).Realize v ↔ ∀ i : Fin n → ℕ, φ.Realize (Sum.elim v i)) ∧ ((φ.iExs (Fin n)).Realize v ↔ ∃ i : Fin n → ℕ, φ.Realize (Sum.elim v i)) ∧ ((φ.iExsUnique (Fin n)).Realize v ↔ ∃! i : Fin n → ℕ, φ.Realize (Sum.elim v i))
end JBQuantifierBlocksModels
section JBFirstOrderSubstitutionsModels
open FirstOrder FirstOrder.Language
/-- a structure, term, substitution and assignment -/
abbrev JBTermSubstitution : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Term ℕ × (ℕ → L.Term ℕ) × (ℕ → ℕ)
noncomputable abbrev JBTermSubstitutionProperty (x : JBTermSubstitution) : Prop := by
  rcases x with ⟨L,s,t,f,v⟩
  exact letI := s; (t.subst f).realize v = t.realize fun a => (f a).realize v
/-- a structure, formula, substitution and assignments -/
abbrev JBFormulaSubstitution : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.BoundedFormula ℕ n × (ℕ → L.Term ℕ) × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBFormulaSubstitutionProperty (x : JBFormulaSubstitution) : Prop := by
  rcases x with ⟨L,n,s,φ,f,v,xs⟩
  exact letI := s; (φ.subst f).Realize v xs ↔ φ.Realize (fun a => (f a).realize v) xs
/-- a term with natural variable labels -/
abbrev JBFunctionSubstitution : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Term ℕ
noncomputable abbrev JBFunctionSubstitutionProperty (x : JBFunctionSubstitution) : Prop := by
  rcases x with ⟨L,t⟩
  exact t.substFunc Functions.term = t
end JBFirstOrderSubstitutionsModels
section JBInterpretationOfSymbolsModels
open FirstOrder FirstOrder.Language
/-- a structure, constant symbol and assignment -/
abbrev JBConstantInterpretation : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Constants × (ℕ → ℕ)
noncomputable abbrev JBConstantInterpretationProperty (x : JBConstantInterpretation) : Prop := by
  rcases x with ⟨L,s,c,v⟩
  exact letI := s; c.term.realize v = (constantMap c : ℕ)
/-- a structure and a function symbol with term arguments -/
abbrev JBFunctionInterpretationOne : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Functions 1 × L.Term ℕ × (ℕ → ℕ)
noncomputable abbrev JBFunctionInterpretationOneProperty (x : JBFunctionInterpretationOne) : Prop := by
  rcases x with ⟨L,s,f,t,v⟩
  exact letI := s; (f.apply₁ t).realize v = Structure.funMap f ![t.realize v]
/-- a structure and a function symbol with term arguments -/
abbrev JBFunctionInterpretationTwo : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Functions 2 × L.Term ℕ × L.Term ℕ × (ℕ → ℕ)
noncomputable abbrev JBFunctionInterpretationTwoProperty (x : JBFunctionInterpretationTwo) : Prop := by
  rcases x with ⟨L,s,f,t,u,v⟩
  exact letI := s; (f.apply₂ t u).realize v = Structure.funMap f ![t.realize v, u.realize v]
end JBInterpretationOfSymbolsModels
section JBFreeRelationAtomsModels
open FirstOrder FirstOrder.Language
/-- an interpreted relation with argument terms and a variable assignment -/
abbrev JBFormulaRelationMany : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ k : ℕ, L.Structure ℕ × L.Relations k × (Fin k → L.Term ℕ) × (ℕ → ℕ)
noncomputable abbrev JBFormulaRelationManyProperty (x : JBFormulaRelationMany) : Prop := by
  rcases x with ⟨L,k,s,r,t,v⟩
  exact letI := s; (r.formula t).Realize v ↔ Structure.RelMap r fun j => (t j).realize v
/-- an interpreted relation with argument terms and a variable assignment -/
abbrev JBFormulaRelationOne : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Relations 1 × L.Term ℕ × (ℕ → ℕ)
noncomputable abbrev JBFormulaRelationOneProperty (x : JBFormulaRelationOne) : Prop := by
  rcases x with ⟨L,s,r,t,v⟩
  exact letI := s; (r.formula₁ t).Realize v ↔ Structure.RelMap r ![t.realize v]
/-- an interpreted relation with argument terms and a variable assignment -/
abbrev JBFormulaRelationTwo : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Relations 2 × L.Term ℕ × L.Term ℕ × (ℕ → ℕ)
noncomputable abbrev JBFormulaRelationTwoProperty (x : JBFormulaRelationTwo) : Prop := by
  rcases x with ⟨L,s,r,t,u,v⟩
  exact letI := s; (r.formula₂ t u).Realize v ↔ Structure.RelMap r ![t.realize v, u.realize v]
end JBFreeRelationAtomsModels
section JBBoundedRelationAtomsModels
open FirstOrder FirstOrder.Language
/-- an interpreted relation with argument terms and a variable assignment -/
abbrev JBBoundedFormulaRelationMany : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ k : ℕ, Σ n : ℕ, L.Structure ℕ × L.Relations k × (Fin k → L.Term (ℕ ⊕ Fin n)) × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBBoundedFormulaRelationManyProperty (x : JBBoundedFormulaRelationMany) : Prop := by
  rcases x with ⟨L,k,n,s,r,t,v,xs⟩
  exact letI := s; (r.boundedFormula t).Realize v xs ↔ Structure.RelMap r fun j => (t j).realize (Sum.elim v xs)
/-- an interpreted relation with argument terms and a variable assignment -/
abbrev JBBoundedFormulaRelationOne : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.Relations 1 × L.Term (ℕ ⊕ Fin n) × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBBoundedFormulaRelationOneProperty (x : JBBoundedFormulaRelationOne) : Prop := by
  rcases x with ⟨L,n,s,r,t,v,xs⟩
  exact letI := s; (r.boundedFormula₁ t).Realize v xs ↔ Structure.RelMap r ![t.realize (Sum.elim v xs)]
/-- an interpreted relation with argument terms and a variable assignment -/
abbrev JBBoundedFormulaRelationTwo : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.Relations 2 × L.Term (ℕ ⊕ Fin n) × L.Term (ℕ ⊕ Fin n) × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBBoundedFormulaRelationTwoProperty (x : JBBoundedFormulaRelationTwo) : Prop := by
  rcases x with ⟨L,n,s,r,t,u,v,xs⟩
  exact letI := s; (r.boundedFormula₂ t u).Realize v xs ↔ Structure.RelMap r ![t.realize (Sum.elim v xs), u.realize (Sum.elim v xs)]
end JBBoundedRelationAtomsModels
section JBLogicalSerializationsModels
open FirstOrder FirstOrder.Language
/-- a list of first order terms -/
abbrev JBTermSerialization : Type _ := Σ L : FirstOrder.Language.{0,0}, List (L.Term ℕ)
noncomputable abbrev JBTermSerializationProperty (x : JBTermSerialization) : Prop := by
  rcases x with ⟨L,l⟩
  exact Term.listDecode (l.flatMap Term.listEncode) = l ∧ Function.Injective (Term.encoding.encode : L.Term ℕ → _)
/-- a list of formulas each with its own variable bound -/
abbrev JBFormulaSerialization : Type _ := Σ L : FirstOrder.Language.{0,0}, List (Σ n, L.BoundedFormula ℕ n)
noncomputable abbrev JBFormulaSerializationProperty (x : JBFormulaSerialization) : Prop := by
  rcases x with ⟨L,l⟩
  exact BoundedFormula.listDecode (l.flatMap (fun φ => φ.2.listEncode)) = l ∧ Function.Injective (BoundedFormula.encoding.encode : (Σ n, L.BoundedFormula ℕ n) → _)
end JBLogicalSerializationsModels
section JBRestrictedAssignmentsModels
open FirstOrder FirstOrder.Language
/-- an interpreted term and a valuation -/
abbrev JBRestrictedTerm : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Term ℕ × (ℕ → ℕ)
noncomputable abbrev JBRestrictedTermProperty (x : JBRestrictedTerm) : Prop := by
  rcases x with ⟨L,s,t,v⟩
  exact letI := s; (t.restrictVar (fun i => i.val)).realize v = t.realize v
/-- a term on two groups of variables and two assignments -/
abbrev JBRestrictedTermLeft : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Structure ℕ × L.Term (ℕ ⊕ ℕ) × (ℕ → ℕ) × (ℕ → ℕ)
noncomputable abbrev JBRestrictedTermLeftProperty (x : JBRestrictedTermLeft) : Prop := by
  rcases x with ⟨L,s,t,v,w⟩
  exact letI := s; (t.restrictVarLeft (fun i => i.val)).realize (Sum.elim v w) = t.realize (Sum.elim v w)
/-- a bounded formula with a structure and assignments -/
abbrev JBRestrictedFormula : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.BoundedFormula ℕ n × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBRestrictedFormulaProperty (x : JBRestrictedFormula) : Prop := by
  rcases x with ⟨L,n,s,φ,v,xs⟩
  exact letI := s; (φ.restrictFreeVar (fun i => i.val)).Realize v xs ↔ φ.Realize v xs
end JBRestrictedAssignmentsModels
section JBPrenexImplicationsModels
open FirstOrder FirstOrder.Language
/-- an antecedent and a prenex consequent -/
abbrev JBImplicationPrenex : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, {φ : L.BoundedFormula ℕ n // φ.IsPrenex} × {ψ : L.BoundedFormula ℕ n // ψ.IsPrenex}
noncomputable abbrev JBImplicationPrenexProperty (x : JBImplicationPrenex) : Prop := by
  rcases x with ⟨L,n,⟨φ,h⟩,⟨ψ,j⟩⟩
  exact (φ.toPrenexImp ψ).IsPrenex
/-- an antecedent and a prenex consequent -/
abbrev JBImplicationPrenexRight : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, {φ : L.BoundedFormula ℕ n // φ.IsQF} × {ψ : L.BoundedFormula ℕ n // ψ.IsPrenex}
noncomputable abbrev JBImplicationPrenexRightProperty (x : JBImplicationPrenexRight) : Prop := by
  rcases x with ⟨L,n,⟨φ,h⟩,⟨ψ,j⟩⟩
  exact (φ.toPrenexImpRight ψ).IsPrenex
end JBPrenexImplicationsModels
section JBBoundVariableAssignmentsModels
open FirstOrder FirstOrder.Language
/-- a formula and an assignment on the sum of its variable types -/
abbrev JBCombinedFormula : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.BoundedFormula ℕ n × (ℕ ⊕ Fin n → ℕ)
noncomputable abbrev JBCombinedFormulaProperty (x : JBCombinedFormula) : Prop := by
  rcases x with ⟨L,n,s,φ,v⟩
  exact letI := s; φ.toFormula.Realize v ↔ φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr)
/-- a pair of terms with free and bound variable assignments -/
abbrev JBCombinedTerm : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.Structure ℕ × L.Term (ℕ ⊕ Fin n) × L.Term (ℕ ⊕ Fin n) × (ℕ → ℕ) × (Fin n → ℕ)
noncomputable abbrev JBCombinedTermProperty (x : JBCombinedTerm) : Prop := by
  rcases x with ⟨L,n,s,t,u,v,xs⟩
  exact letI := s; (t.bdEqual u).Realize v xs ↔ t.realize (Sum.elim v xs) = u.realize (Sum.elim v xs)
end JBBoundVariableAssignmentsModels
section JBLanguageTransportsModels
open FirstOrder FirstOrder.Language
/-- a language equivalence and a term in the source language -/
abbrev JBTransportTerm : Type _ := Σ L M : FirstOrder.Language.{0,0},  LEquiv L M × L.Term ℕ
noncomputable abbrev JBTransportTermProperty (x : JBTransportTerm) : Prop := by
  rcases x with ⟨L,M,e,x⟩
  exact (e.trans (LEquiv.refl M)).onTerm.symm ((e.trans (LEquiv.refl M)).onTerm x) = x
/-- a language equivalence and a bounded formula in the source language -/
abbrev JBTransportBoundedFormula : Type _ := Σ L M : FirstOrder.Language.{0,0}, Σ n : ℕ,  LEquiv L M × L.BoundedFormula ℕ n
noncomputable abbrev JBTransportBoundedFormulaProperty (x : JBTransportBoundedFormula) : Prop := by
  rcases x with ⟨L,M,n,e,x⟩
  exact (e.trans (LEquiv.refl M)).onBoundedFormula.symm ((e.trans (LEquiv.refl M)).onBoundedFormula x) = x
/-- a language equivalence and a formula in the source language -/
abbrev JBTransportFormula : Type _ := Σ L M : FirstOrder.Language.{0,0},  LEquiv L M × L.Formula ℕ
noncomputable abbrev JBTransportFormulaProperty (x : JBTransportFormula) : Prop := by
  rcases x with ⟨L,M,e,x⟩
  exact (e.trans (LEquiv.refl M)).onFormula.symm ((e.trans (LEquiv.refl M)).onFormula x) = x
/-- a language equivalence and a sentence in the source language -/
abbrev JBTransportSentence : Type _ := Σ L M : FirstOrder.Language.{0,0},  LEquiv L M × L.Sentence
noncomputable abbrev JBTransportSentenceProperty (x : JBTransportSentence) : Prop := by
  rcases x with ⟨L,M,e,x⟩
  exact (e.trans (LEquiv.refl M)).onSentence.symm ((e.trans (LEquiv.refl M)).onSentence x) = x
end JBLanguageTransportsModels
section JBNamingTermVariablesModels
open FirstOrder FirstOrder.Language
/-- a term with two groups of variables -/
abbrev JBNamedTerm : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Term (ℕ ⊕ ℕ)
noncomputable abbrev JBNamedTermProperty (x : JBNamedTerm) : Prop := by
  rcases x with ⟨L,t⟩
  exact t.varsToConstants.constantsToVars = t
/-- a term with three groups of variables -/
abbrev JBLeftNamedTerm : Type _ := Σ L : FirstOrder.Language.{0,0}, L.Term ((ℕ ⊕ ℕ) ⊕ ℕ)
noncomputable abbrev JBLeftNamedTermProperty (x : JBLeftNamedTerm) : Prop := by
  rcases x with ⟨L,t⟩
  exact Term.constantsVarsEquivLeft (Term.constantsVarsEquivLeft.symm t) = t
/-- a bounded formula on two groups of variables -/
abbrev JBNamedBoundedFormula : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, L.BoundedFormula (ℕ ⊕ ℕ) n
noncomputable abbrev JBNamedBoundedFormulaProperty (x : JBNamedBoundedFormula) : Prop := by
  rcases x with ⟨L,n,φ⟩
  exact BoundedFormula.constantsVarsEquiv (BoundedFormula.constantsVarsEquiv.symm φ) = φ
end JBNamingTermVariablesModels
section JBVariablePermutationsModels
open FirstOrder FirstOrder.Language
/-- a permutation and a first order term -/
abbrev JBTermPermutation : Type _ := Σ L : FirstOrder.Language.{0,0}, _root_.Equiv.Perm ℕ × L.Term ℕ
noncomputable abbrev JBTermPermutationProperty (x : JBTermPermutation) : Prop := by
  rcases x with ⟨L,e,t⟩
  exact (Term.relabelEquiv e t).relabel e.symm = t
/-- a permutation and a bounded formula -/
abbrev JBFormulaPermutation : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, _root_.Equiv.Perm ℕ × L.BoundedFormula ℕ n
noncomputable abbrev JBFormulaPermutationProperty (x : JBFormulaPermutation) : Prop := by
  rcases x with ⟨L,n,e,φ⟩
  exact (BoundedFormula.relabelEquiv e).symm (BoundedFormula.relabelEquiv e φ) = φ
/-- term and relation permutations acting on a formula -/
abbrev JBComponentPermutation : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ n : ℕ, (∀ k, _root_.Equiv.Perm (L.Term (ℕ ⊕ Fin k))) × (∀ k, _root_.Equiv.Perm (L.Relations k)) × L.BoundedFormula ℕ n
noncomputable abbrev JBComponentPermutationProperty (x : JBComponentPermutation) : Prop := by
  rcases x with ⟨L,n,t,r,φ⟩
  exact (BoundedFormula.mapTermRelEquiv t r).symm (BoundedFormula.mapTermRelEquiv t r φ) = φ
end JBVariablePermutationsModels
/-- A module presentation and a target in which to solve the relations. -/
structure PresentedMapProblem (R : Type) [CommRing R] where
  rel : Module.Relations.{0,0} R
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  s : rel.Solution M
  hs : s.IsPresentation
/-- Presentation solution in a target module. -/
noncomputable abbrev SolvedModulePresentation (R : Type) [CommRing R] : Type 1 :=
  Σ d : PresentedMapProblem R, d.rel.Solution d.N
/-- Linear map on a presented module. -/
noncomputable abbrev PresentedModuleMap (R : Type) [CommRing R] : Type 1 :=
  Σ d : PresentedMapProblem R, d.M →ₗ[R] d.N
noncomputable abbrev DescentSolution {R : Type} [CommRing R] (x : SolvedModulePresentation R) : PresentedModuleMap R := ⟨x.1,Module.Relations.Solution.IsPresentation.desc x.1.hs x.2⟩
noncomputable abbrev PostcomposeSolution {R : Type} [CommRing R] (x : PresentedModuleMap R) : SolvedModulePresentation R := ⟨x.1,Module.Relations.Solution.postcomp x.1.s x.2⟩
noncomputable abbrev DescendByQuotient {R : Type} [CommRing R] (x : SolvedModulePresentation R) : PresentedModuleMap R := ⟨x.1,(Module.Relations.Solution.fromQuotient x.2).comp (Module.Relations.Solution.IsPresentation.linearEquiv x.1.hs).symm.toLinearMap⟩
noncomputable abbrev PresentMapEquiv {R : Type} [CommRing R] (x : PresentedModuleMap R) : SolvedModulePresentation R := ⟨x.1,Module.Relations.Solution.IsPresentation.linearMapEquiv x.1.hs x.2⟩
/-- Linear assignment annihilating the relations. -/
noncomputable abbrev RelationAnnihilator (R : Type) [CommRing R] : Type 1 :=
  Σ d : Module.Relations.{0,0} R, Σ M : ModuleCat.{0} R, {f : (d.G →₀ R) →ₗ[R] M // f.comp (Module.Relations.map d) = 0}
/-- Assignment solving a system of linear relations. -/
noncomputable abbrev RelationAssignment (R : Type) [CommRing R] : Type 1 :=
  Σ d : Module.Relations.{0,0} R, Σ M : ModuleCat.{0} R, d.Solution M
noncomputable abbrev AssignmentByColumns {R : Type} [CommRing R] (x : RelationAnnihilator R) : RelationAssignment R := ⟨x.1,x.2.1,Module.Relations.Solution.ofπ (relations := x.1) x.2.2.val (fun r => by simpa using DFunLike.congr_fun x.2.2.property (Finsupp.single r 1))⟩
noncomputable abbrev AssignmentByComposition {R : Type} [CommRing R] (x : RelationAnnihilator R) : RelationAssignment R := ⟨x.1,x.2.1,Module.Relations.Solution.ofπ' (relations := x.1) x.2.2.val x.2.2.property⟩
noncomputable abbrev QuotientGeneratorSolution {R : Type} [Ring R] (x : RelationGenerator R) : RelationPoint R := ⟨x.1,(Module.Relations.Solution.ofQuotient x.1).var x.2⟩
/-- A family of solutions with a marked summand generator. -/
structure SummandRelationData (R : Type) [CommRing R] where
  I : Type
  M : I → ModuleCat.{0} R
  r : I → Module.Relations.{0,0} R
  s : ∀ i, (r i).Solution (M i)
  i : I
  g : (r i).G
/-- Two solutions with a chosen generator in each. -/
structure TensorRelationData (R : Type) [CommRing R] where
  M : ModuleCat.{0} R
  N : ModuleCat.{0} R
  r : Module.Relations.{0,0} R
  t : Module.Relations.{0,0} R
  s : r.Solution M
  u : t.Solution N
  g : r.G
  h : t.G
/-- Marked system of summand solutions. -/
noncomputable abbrev SummandRelationSystem (R : Type) [CommRing R] : Type 1 :=
  SummandRelationData R
/-- Value in a direct sum of solution modules. -/
noncomputable abbrev SummandRelationValue (R : Type) [CommRing R] : Type 1 :=
  Σ x : SummandRelationSystem R, DirectSum x.I (fun i => ↥(x.M i))
noncomputable abbrev DirectSolutionValue {R : Type} [CommRing R] (x : SummandRelationSystem R) : SummandRelationValue R := letI := Classical.decEq x.I; ⟨x,let y : (Module.Relations.directSum x.r).Solution (DirectSum x.I (fun i => ↥(x.M i))) := Module.Relations.Solution.directSum (M := fun i => ↥(x.M i)) (relations := x.r) x.s; y.var ⟨x.i,x.g⟩⟩
noncomputable abbrev DirectSummandValue {R : Type} [CommRing R] (x : SummandRelationSystem R) : SummandRelationValue R := letI := Classical.decEq x.I; ⟨x,DirectSum.lof R x.I (fun i => ↥(x.M i)) x.i ((x.s x.i).var x.g)⟩
noncomputable abbrev DirectRestrictedValue {R : Type} [CommRing R] (x : SummandRelationSystem R) : SummandRelationValue R := letI := Classical.decEq x.I; ⟨x,(Module.Relations.Solution.directSumEquiv (relations := x.r) (Module.Relations.Solution.directSum (M := fun i => ↥(x.M i)) (relations := x.r) x.s) x.i).var x.g⟩
/-- Marked pair of module solutions. -/
noncomputable abbrev TensorRelationSystem (R : Type) [CommRing R] : Type 1 :=
  TensorRelationData R
/-- Value in a tensor product of solution modules. -/
noncomputable abbrev TensorRelationValue (R : Type) [CommRing R] : Type 1 :=
  Σ x : TensorRelationSystem R, TensorProduct R x.M x.N
noncomputable abbrev TensorSolutionPoint {R : Type} [CommRing R] (x : TensorRelationSystem R) : TensorRelationValue R := ⟨x,let y : (Module.Relations.tensor x.r x.t).Solution (TensorProduct R x.M x.N) := Module.Relations.Solution.tensor x.s x.u; y.var (x.g,x.h)⟩
noncomputable abbrev TensorOfSolutionValues {R : Type} [CommRing R] (x : TensorRelationSystem R) : TensorRelationValue R := ⟨x,TensorProduct.tmul R (x.s.var x.g) (x.u.var x.h)⟩
/-- Element of the extension kernel. -/
noncomputable abbrev ExtensionKernelPoint (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, ↥(Algebra.Extension.ker d)
noncomputable abbrev ExtensionKernelPointOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : ExtensionKernelPoint R A) : Prop := x.1 = d
/-- Element of the extension conormal module. -/
noncomputable abbrev KernelCotangentPoint (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, d.ker.Cotangent
noncomputable abbrev KernelCotangentPointOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : KernelCotangentPoint R A) : Prop := x.1 = d
noncomputable abbrev ExtensionKernelInclusion {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionKernelPoint R A) : ExtensionRingData R A := ⟨x.1,x.2.val⟩
noncomputable abbrev ExtensionKernelClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionKernelPoint R A) : ExtensionCotangentData R A := ⟨x.1,Algebra.Extension.Cotangent.mk x.2⟩
noncomputable abbrev ExtensionConormalClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionKernelPoint R A) : KernelCotangentPoint R A := ⟨x.1,Ideal.toCotangent x.1.ker x.2⟩
noncomputable abbrev ExtensionConormalView {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionCotangentData R A) : KernelCotangentPoint R A := ⟨x.1,Algebra.Extension.Cotangent.val x.2⟩
noncomputable abbrev ExtensionConormalLift {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : KernelCotangentPoint R A) : ExtensionCotangentData R A := ⟨x.1,Algebra.Extension.Cotangent.of x.2⟩
noncomputable abbrev ExtensionKernelZero {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionKernelPoint R A) : Prop := x.2 = 0
/-- Source cotangent class. -/
noncomputable abbrev ExtensionSourceClass (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionMorphData R A, d.1.Cotangent
noncomputable abbrev ExtensionSourceClassOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionMorphData R A) (x : ExtensionSourceClass R A) : Prop := x.1 = d
/-- Source cotangent cycle. -/
noncomputable abbrev ExtensionSourceCycle (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionMorphData R A, d.1.H1Cotangent
noncomputable abbrev ExtensionSourceCycleOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionMorphData R A) (x : ExtensionSourceCycle R A) : Prop := x.1 = d
/-- Source cotangent vector. -/
noncomputable abbrev ExtensionSourceDifferential (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionMorphData R A, d.1.CotangentSpace
noncomputable abbrev ExtensionSourceDifferentialOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionMorphData R A) (x : ExtensionSourceDifferential R A) : Prop := x.1 = d
noncomputable abbrev PushExtensionCotangent {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionSourceClass R A) : ExtensionCotangentData R A := ⟨x.1.2.1,Algebra.Extension.Cotangent.map x.1.2.2 x.2⟩
noncomputable abbrev PushExtensionHomology {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionSourceCycle R A) : ExtensionFirstData R A := ⟨x.1.2.1,Algebra.Extension.H1Cotangent.map x.1.2.2 x.2⟩
noncomputable abbrev PushExtensionSpace {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionSourceDifferential R A) : ExtensionSpaceData R A := ⟨x.1.2.1,Algebra.Extension.CotangentSpace.map x.1.2.2 x.2⟩
noncomputable abbrev ExtensionSourceDifferentialOfClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionSourceClass R A) : ExtensionSourceDifferential R A := ⟨x.1,x.1.1.cotangentComplex x.2⟩
noncomputable abbrev ExtensionSourceCycleClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionSourceCycle R A) : ExtensionSourceClass R A := ⟨x.1,x.2.val⟩
/-- A tower with generating systems for both steps. -/
structure AlgebraTowerWithGenerators (R : Type) [CommRing R] where
  S : Type
  T : Type
  [rs : CommRing S]
  [rt : CommRing T]
  [as₁ : Algebra R S]
  [as₂ : Algebra R T]
  [as₃ : Algebra S T]
  [tower : IsScalarTower R S T]
  I : Type
  J : Type
  P : Algebra.Generators R S I
  Q : Algebra.Generators S T J
/-- Lower generator polynomial. -/
noncomputable abbrev AlgebraTowerPolynomial (R : Type) [CommRing R] : Type 1 :=
  Σ d : AlgebraTowerWithGenerators R, letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; d.P.Ring
/-- Combined generator polynomial. -/
noncomputable abbrev CombinedTowerPolynomial (R : Type) [CommRing R] : Type 1 :=
  Σ d : AlgebraTowerWithGenerators R, letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; (Algebra.Generators.comp d.Q d.P).Ring
/-- Upper generator polynomial. -/
noncomputable abbrev UpperTowerPolynomial (R : Type) [CommRing R] : Type 1 :=
  Σ d : AlgebraTowerWithGenerators R, letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; d.Q.Ring
noncomputable abbrev EmbedTowerPolynomial {R : Type} [CommRing R] (x : AlgebraTowerPolynomial R) : CombinedTowerPolynomial R := let d := x.1; letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; ⟨d,(Algebra.Generators.toComp d.Q d.P).toAlgHom x.2⟩
noncomputable abbrev ProjectTowerPolynomial {R : Type} [CommRing R] (x : CombinedTowerPolynomial R) : UpperTowerPolynomial R := let d := x.1; letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; ⟨d,(Algebra.Generators.ofComp d.Q d.P).toAlgHom x.2⟩
noncomputable abbrev ConstantTowerPolynomial {R : Type} [CommRing R] (x : AlgebraTowerPolynomial R) : UpperTowerPolynomial R := let d := x.1; letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; ⟨d,MvPolynomial.C (algebraMap d.P.Ring d.S x.2)⟩
noncomputable abbrev UpperTowerVanishes {R : Type} [CommRing R] (x : UpperTowerPolynomial R) : Prop := let d := x.1; letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; x.2 = 0
/-- Source polynomial. -/
noncomputable abbrev GeneratorInputPolynomial (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorMorphData R A, d.1.2.Ring
noncomputable abbrev GeneratorInputPolynomialOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorMorphData R A) (x : GeneratorInputPolynomial R A) : Prop := x.1 = d
noncomputable abbrev GeneratorExtensionImage {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorInputPolynomial R A) : ExtensionRingData R A := ⟨x.1.2.1.2.toExtension,(Algebra.Generators.Hom.toExtensionHom x.1.2.2).toAlgHom x.2⟩
noncomputable abbrev GeneratorPolynomialImage {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorInputPolynomial R A) : ExtensionRingData R A := ⟨x.1.2.1.2.toExtension,Algebra.Generators.Hom.toAlgHom x.1.2.2 x.2⟩
noncomputable abbrev GeneratorsExtensionMorphism {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorMorphData R A) : ExtensionMorphData R A := ⟨x.1.2.toExtension,x.2.1.2.toExtension,Algebra.Generators.Hom.toExtensionHom x.2.2⟩
noncomputable abbrev GeneratorIdentityEnd {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorFamilyData R A) : GeneratorMorphData R A := ⟨x,x,Algebra.Generators.Hom.id x.2⟩
noncomputable abbrev GeneratorPolynomialExtension {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorFamilyData R A) : ExtensionData R A := Algebra.Generators.toExtension x.2
noncomputable abbrev GeneratorSourceVanishes {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorInputPolynomial R A) : Prop := x.2 ∈ Algebra.Generators.ker x.1.1.2
/-- Generating system of a principal localization. -/
noncomputable abbrev LocalizationGeneratorData (R : Type) [CommRing R] : Type :=
  Σ r : R, Algebra.Generators R (Localization.Away r) Unit
/-- Single relation presentation of a principal localization. -/
noncomputable abbrev LocalizationPresentationData (R : Type) [CommRing R] : Type :=
  Σ r : R, Algebra.Presentation R (Localization.Away r) Unit Unit
/-- Submersive presentation of a principal localization. -/
noncomputable abbrev LocalizationSubmersiveData (R : Type) [CommRing R] : Type :=
  Σ r : R, Algebra.SubmersivePresentation R (Localization.Away r) Unit Unit
noncomputable abbrev PrincipalLocalizationGenerator {R : Type} [CommRing R] (r : R) : LocalizationGeneratorData R := ⟨r,Algebra.Generators.localizationAway (Localization.Away r) r⟩
noncomputable abbrev PrincipalLocalizationRelation {R : Type} [CommRing R] (r : R) : LocalizationPresentationData R := ⟨r,Algebra.Presentation.localizationAway (Localization.Away r) r⟩
noncomputable abbrev PrincipalLocalizationSubmersion {R : Type} [CommRing R] (r : R) : LocalizationSubmersiveData R := ⟨r,Algebra.SubmersivePresentation.localizationAway (Localization.Away r) r⟩
noncomputable abbrev PrincipalPresentationSystem {R : Type} [CommRing R] (x : LocalizationPresentationData R) : LocalizationGeneratorData R := ⟨x.1,x.2.toGenerators⟩
noncomputable abbrev PrincipalSubmersionPresentation {R : Type} [CommRing R] (x : LocalizationSubmersiveData R) : LocalizationPresentationData R := ⟨x.1,x.2.toPresentation⟩
noncomputable abbrev PrincipalSubmersionJacobian {R : Type} [CommRing R] (x : LocalizationSubmersiveData R) : AwayClassData R := ⟨x.1,x.2.jacobian⟩
noncomputable abbrev PrincipalSingleGenerator {R : Type} [CommRing R] (x : LocalizationGeneratorData R) : AwayClassData R := ⟨x.1,x.2.val ()⟩
section
attribute [local instance] Algebra.TensorProduct.rightAlgebra
/-- Base change datum. -/
noncomputable abbrev ExtensionScalarChange (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, CommAlgCat.{0} R × d.Ring
noncomputable abbrev ExtensionScalarChangeOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : ExtensionScalarChange R A) : Prop := x.1 = d
/-- Element of a scalar extended presentation. -/
noncomputable abbrev ChangedExtensionPoint (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Σ T : CommAlgCat.{0} R, (Algebra.Extension.baseChange (T := T) d).Ring
noncomputable abbrev ChangedExtensionPointOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : ChangedExtensionPoint R A) : Prop := x.1 = d
noncomputable abbrev ExtensionScalarPoint {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionScalarChange R A) : ChangedExtensionPoint R A := ⟨x.1,x.2.1,(Algebra.Extension.toBaseChange (P := x.1) x.2.1).toRingHom x.2.2⟩
noncomputable abbrev ExtensionScalarTensor {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionScalarChange R A) : ChangedExtensionPoint R A := ⟨x.1,x.2.1,TensorProduct.tmul R (1 : x.2.1) x.2.2⟩
noncomputable abbrev ExtensionInfinitesimal {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionData R A) : ExtensionData R A := Algebra.Extension.infinitesimal x
noncomputable abbrev ExtensionReductionMorph {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionData R A) : ExtensionMorphData R A := ⟨x,x.infinitesimal,Algebra.Extension.toInfinitesimal x⟩
noncomputable abbrev ExtensionMorphTarget {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionMorphData R A) : ExtensionData R A := x.2.1
noncomputable abbrev ChangedExtensionPointZero {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ChangedExtensionPoint R A) : Prop := x.2.2 = 0
end
/-- Candidate coefficient ring. -/
noncomputable abbrev CoefficientCandidate (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  AlgebraPresentationData R A × Subalgebra ℤ R
noncomputable abbrev CoefficientCandidateOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : AlgebraPresentationData R A) (x : CoefficientCandidate R A) : Prop := x.1 = d
/-- Candidate descent ring. -/
noncomputable abbrev SubmersiveCoefficientCandidate (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  SubmersiveData R A × Subalgebra ℤ R
noncomputable abbrev SubmersiveCoefficientCandidateOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : SubmersiveCoefficientCandidate R A) : Prop := x.1 = d
noncomputable abbrev MinimalPresentationRing {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : AlgebraPresentationData R A) : CoefficientCandidate R A := ⟨x,Algebra.Presentation.core x.2.2⟩
noncomputable abbrev OrdinaryCoefficientCandidate {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveCoefficientCandidate R A) : CoefficientCandidate R A := letI := x.1.2.1.property; ⟨⟨x.1.1,x.1.2.1.val,x.1.2.2.toPresentation⟩,x.2⟩
noncomputable abbrev EnoughRelationCoefficients {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : CoefficientCandidate R A) : Prop := Algebra.Presentation.HasCoeffs x.1.2.2 x.2
noncomputable abbrev EnoughSubmersiveCoefficients {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveCoefficientCandidate R A) : Prop := letI := x.1.2.1.property; Algebra.SubmersivePresentation.HasCoeffs x.1.2.2 x.2
/-- Element of the extended coefficient model. -/
noncomputable abbrev ExtendedCoefficientModel (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : AlgebraPresentationData R A, TensorProduct d.2.2.Core R (d.2.2.ModelOfHasCoeffs d.2.2.Core)
noncomputable abbrev ExtendedCoefficientModelOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : AlgebraPresentationData R A) (x : ExtendedCoefficientModel R A) : Prop := x.1 = d
noncomputable abbrev EvaluateExtendedModel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtendedCoefficientModel R A) : A := Algebra.Presentation.tensorModelOfHasCoeffsHom (P := x.1.2.2) x.1.2.2.Core x.2
noncomputable abbrev EquivalentExtendedValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtendedCoefficientModel R A) : A := Algebra.Presentation.tensorModelOfHasCoeffsEquiv (P := x.1.2.2) x.1.2.2.Core x.2
noncomputable abbrev ExtendedCoefficientInverse {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : A) (d : AlgebraPresentationData R A) : ExtendedCoefficientModel R A := ⟨d,Algebra.Presentation.tensorModelOfHasCoeffsInv d.2.2 d.2.2.Core x⟩
noncomputable abbrev ExtendedCoefficientZero {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtendedCoefficientModel R A) : Prop := x.2 = 0
/-- Finite submersive reindexing. -/
noncomputable abbrev FiniteSubmersiveRelabeling (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  Σ k l : ℕ, Algebra.SubmersivePresentation R A (Fin k) (Fin l) × Equiv.Perm (Fin k) × Equiv.Perm (Fin l)
noncomputable abbrev InitialGeneratorExcess {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FiniteSubmersiveRelabeling R A) : ℝ := ↑(Algebra.Presentation.dimension x.2.2.1.toPresentation)
noncomputable abbrev FinalGeneratorExcess {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FiniteSubmersiveRelabeling R A) : ℝ := ↑(Algebra.Presentation.dimension (Algebra.Presentation.reindex x.2.2.1.toPresentation x.2.2.2.1 x.2.2.2.2))
noncomputable abbrev InitialJacobianValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FiniteSubmersiveRelabeling R A) : A := x.2.2.1.toPreSubmersivePresentation.jacobian
noncomputable abbrev FinalJacobianValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FiniteSubmersiveRelabeling R A) : A := (Algebra.PreSubmersivePresentation.reindex x.2.2.1.toPreSubmersivePresentation x.2.2.2.1 x.2.2.2.2).jacobian
noncomputable abbrev SubmersiveJacobianValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : FiniteSubmersiveRelabeling R A) : A := (Algebra.SubmersivePresentation.reindex x.2.2.1 x.2.2.2.1 x.2.2.2.2).toPreSubmersivePresentation.jacobian
/-- A family of polynomial equations and distinct variables assigned to them. -/
structure IndexedPolynomialSystem (R : Type) [CommRing R] where
  I : Type
  J : Type
  rel : J → MvPolynomial I R
  assign : J ↪ I
/-- Polynomial system marked by distinct variables. -/
noncomputable abbrev PolynomialEquationChoice (R : Type) [CommRing R] : Type 1 :=
  IndexedPolynomialSystem R
/-- Presentation of a polynomial system quotient. -/
noncomputable abbrev EquationPresentation (R : Type) [CommRing R] : Type 1 :=
  Σ d : PolynomialEquationChoice R, Algebra.Presentation R (MvPolynomial d.I R ⧸ (Ideal.span (Set.range d.rel))) d.I d.J
/-- Generator family of a polynomial system quotient. -/
noncomputable abbrev EquationGenerators (R : Type) [CommRing R] : Type 1 :=
  Σ d : PolynomialEquationChoice R, Algebra.Generators R (MvPolynomial d.I R ⧸ (Ideal.span (Set.range d.rel))) d.I
/-- Presubmersive presentation of a polynomial system quotient. -/
noncomputable abbrev EquationPrePresentation (R : Type) [CommRing R] : Type 1 :=
  Σ d : PolynomialEquationChoice R, Algebra.PreSubmersivePresentation R (MvPolynomial d.I R ⧸ (Ideal.span (Set.range d.rel))) d.I d.J
noncomputable abbrev CanonicalEquationPresentation {R : Type} [CommRing R] (x : PolynomialEquationChoice R) : EquationPresentation R := ⟨x,Algebra.Presentation.naive (v := x.rel)⟩
noncomputable abbrev CanonicalEquationGenerators {R : Type} [CommRing R] (x : PolynomialEquationChoice R) : EquationGenerators R := ⟨x,Algebra.Generators.naive (I := Ideal.span (Set.range x.rel))⟩
noncomputable abbrev CanonicalEquationPrePresentation {R : Type} [CommRing R] (x : PolynomialEquationChoice R) : EquationPrePresentation R := ⟨x,Algebra.PreSubmersivePresentation.naive (v := x.rel) x.assign x.assign.injective⟩
noncomputable abbrev EquationPresentationGenerators {R : Type} [CommRing R] (x : EquationPresentation R) : EquationGenerators R := ⟨x.1,x.2.toGenerators⟩
noncomputable abbrev EquationPresentationForget {R : Type} [CommRing R] (x : EquationPrePresentation R) : EquationPresentation R := ⟨x.1,x.2.toPresentation⟩
/-- Algebra generator index. -/
noncomputable abbrev GeneratorDirection (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, d.1
noncomputable abbrev GeneratorDirectionOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : GeneratorDirection R A) : Prop := x.1 = d
/-- Marked kernel polynomial. -/
noncomputable abbrev GeneratorRelationDirection (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, d.1 × ↥d.2.ker
noncomputable abbrev GeneratorRelationDirectionOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : GeneratorRelationDirection R A) : Prop := x.1 = d
noncomputable abbrev GeneratorDifferentialBasis {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorDirection R A) : ExtensionSpaceData R A := ⟨x.1.2.toExtension,Algebra.Generators.cotangentSpaceBasis x.1.2 x.2⟩
noncomputable abbrev GeneratorDifferentialForm {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorDirection R A) : ExtensionSpaceData R A := ⟨x.1.2.toExtension,TensorProduct.tmul x.1.2.toExtension.Ring (1 : A) (KaehlerDifferential.D R x.1.2.toExtension.Ring (MvPolynomial.X x.2))⟩
noncomputable abbrev GeneratorRestrictedCoefficient {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorRelationDirection R A) : A := Algebra.Generators.cotangentRestrict x.1.2 (u := id) Function.injective_id (Algebra.Extension.Cotangent.mk x.2.2) x.2.1
noncomputable abbrev GeneratorPartialCoefficient {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorRelationDirection R A) : A := MvPolynomial.aeval (R := R) x.1.2.val (MvPolynomial.pderiv x.2.1 x.2.2.val)
/-- Relation coordinate vector. -/
noncomputable abbrev RelationCoordinateTuple (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, d.2.1.val → A
noncomputable abbrev RelationCoordinateTupleOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : RelationCoordinateTuple R A) : Prop := x.1 = d
/-- Pair of relation indices. -/
noncomputable abbrev RelationIndexPair (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, d.2.1.val × d.2.1.val
noncomputable abbrev RelationIndexPairOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : RelationIndexPair R A) : Prop := x.1 = d
noncomputable abbrev JacobianTupleAction {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RelationCoordinateTuple R A) : RelationCoordinateTuple R A := letI := x.1.2.1.property; ⟨x.1,Algebra.PreSubmersivePresentation.aevalDifferential x.1.2.2.toPreSubmersivePresentation x.2⟩
noncomputable abbrev JacobianTupleInverse {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RelationCoordinateTuple R A) : RelationCoordinateTuple R A := letI := x.1.2.1.property; ⟨x.1,(Algebra.SubmersivePresentation.aevalDifferentialEquiv x.1.2.2).symm x.2⟩
noncomputable abbrev JacobianTupleBasisEntry {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RelationIndexPair R A) : A := letI := x.1.2.1.property; Algebra.SubmersivePresentation.basisDeriv x.1.2.2 x.2.1 x.2.2
noncomputable abbrev JacobianTuplePartial {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RelationIndexPair R A) : A := letI := x.1.2.1.property; MvPolynomial.aeval (R := R) x.1.2.2.val (MvPolynomial.pderiv (x.1.2.2.map x.2.2) (x.1.2.2.relation x.2.1))
noncomputable abbrev RelationTupleZero {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RelationCoordinateTuple R A) : Prop := x.2 = 0
/-- Source kernel element. -/
noncomputable abbrev SourceKernelArgument (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionMorphData R A, ↥d.1.ker
noncomputable abbrev SourceKernelArgumentOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionMorphData R A) (x : SourceKernelArgument R A) : Prop := x.1 = d
noncomputable abbrev MappedExtensionKernel {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SourceKernelArgument R A) : ExtensionRingData R A := letI := x.1.2.2.toRingHom.toAlgebra; ⟨x.1.2.1,(Algebra.Extension.Hom.mapKer x.1.2.2 rfl x.2).val⟩
noncomputable abbrev MappedExtensionElement {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SourceKernelArgument R A) : ExtensionRingData R A := ⟨x.1.2.1,Algebra.Extension.Hom.toAlgHom x.1.2.2 x.2.val⟩
noncomputable abbrev ExtensionAfterSourceIdentity {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionMorphData R A) : ExtensionMorphData R A := ⟨x.1,x.2.1,Algebra.Extension.Hom.comp x.2.2 (.id x.1)⟩
noncomputable abbrev ReconstructedExtensionMorphism {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionMorphData R A) : ExtensionMorphData R A := ⟨x.1,x.2.1,Algebra.Extension.Hom.ofAlgHom x.2.2.toAlgHom (by ext1 y; exact x.2.2.algebraMap_toRingHom y)⟩
/-- Cotangent tensor. -/
noncomputable abbrev ExtensionCotangentTensor (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, TensorProduct d.Ring A d.ker
noncomputable abbrev ExtensionCotangentTensorOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : ExtensionCotangentTensor R A) : Prop := x.1 = d
noncomputable abbrev ClassOfCotangentTensor {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionCotangentTensor R A) : ExtensionCotangentData R A := ⟨x.1,Algebra.Extension.cotangentEquiv x.1 x.2⟩
noncomputable abbrev TensorOfCotangentClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionCotangentData R A) : ExtensionCotangentTensor R A := ⟨x.1,(Algebra.Extension.cotangentEquiv x.1).symm x.2⟩
noncomputable abbrev DifferentialProjection {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionSpaceData R A) : KaehlerDifferential R A := Algebra.Extension.toKaehler x.1 x.2
noncomputable abbrev DifferentialProjectionZero {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : KaehlerDifferential R A) : Prop := x = 0
/-- Relative cotangent class over the presenting ring. -/
noncomputable abbrev RingRelativeClass (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, (Algebra.Extension.extendScalars d).Cotangent
noncomputable abbrev RingRelativeClassOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : RingRelativeClass R A) : Prop := x.1 = d
/-- Relative cotangent cycle over the presenting ring. -/
noncomputable abbrev RingRelativeCycle (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, d.extendScalars.H1Cotangent
noncomputable abbrev RingRelativeCycleOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : RingRelativeCycle R A) : Prop := x.1 = d
/-- Intrinsic homology class over the presenting ring. -/
noncomputable abbrev PresentationRingHomology (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : ExtensionData R A, Algebra.H1Cotangent d.Ring A
noncomputable abbrev PresentationRingHomologyOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : ExtensionData R A) (x : PresentationRingHomology R A) : Prop := x.1 = d
noncomputable abbrev PromoteCotangent {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ExtensionCotangentData R A) : RingRelativeClass R A := ⟨x.1,Algebra.Extension.Cotangent.map (Algebra.Extension.toExtendScalars x.1) x.2⟩
noncomputable abbrev RestoreCotangent {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RingRelativeClass R A) : ExtensionCotangentData R A := ⟨x.1,Algebra.Extension.cotangentExtendScalarsEquiv x.1 x.2⟩
noncomputable abbrev RelativeCycleClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RingRelativeCycle R A) : RingRelativeClass R A := ⟨x.1,Algebra.Extension.h1Cotangentι x.2⟩
noncomputable abbrev RelativeSurjectionClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RingRelativeCycle R A) : RingRelativeClass R A := ⟨x.1,Algebra.Extension.h1CotangentEquivOfSurjective x.1.extendScalars Function.surjective_id x.2⟩
noncomputable abbrev IntrinsicPresentationClass {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : RingRelativeCycle R A) : PresentationRingHomology R A := ⟨x.1,Algebra.Extension.h1CotangentExtendScalarsEquiv x.1 x.2⟩
noncomputable abbrev IntrinsicToCotangent {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationRingHomology R A) : ExtensionCotangentData R A := ⟨x.1,Algebra.Extension.h1CotangentEquivCotangent x.1 x.2⟩
/-- Scalar extension choice. -/
noncomputable abbrev PresentationBaseDatum (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ _ : SubmersiveData R A, CommAlgCat.{0} R
noncomputable abbrev PresentationBaseDatumOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : PresentationBaseDatum R A) : Prop := x.1 = d
/-- Presentation after scalar extension. -/
noncomputable abbrev ChangedPresentationDatum (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, Σ T : CommAlgCat.{0} R, Algebra.Presentation T (TensorProduct R T A) d.1 d.2.1.val
noncomputable abbrev ChangedPresentationDatumOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : ChangedPresentationDatum R A) : Prop := x.1 = d
/-- Extended generator system. -/
noncomputable abbrev ChangedGeneratorDatum (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, Σ T : CommAlgCat.{0} R, Algebra.Generators T (TensorProduct R T A) d.1
noncomputable abbrev ChangedGeneratorDatumOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : ChangedGeneratorDatum R A) : Prop := x.1 = d
noncomputable abbrev DirectPresentationChange {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationBaseDatum R A) : ChangedPresentationDatum R A := letI := x.1.2.1.property; ⟨x.1,x.2,Algebra.Presentation.baseChange x.2 x.1.2.2.toPresentation⟩
noncomputable abbrev PrePresentationChange {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationBaseDatum R A) : ChangedPresentationDatum R A := letI := x.1.2.1.property; ⟨x.1,x.2,(Algebra.PreSubmersivePresentation.baseChange x.2 x.1.2.2.toPreSubmersivePresentation).toPresentation⟩
noncomputable abbrev SubmersionChange {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationBaseDatum R A) : ChangedPresentationDatum R A := letI := x.1.2.1.property; ⟨x.1,x.2,(Algebra.SubmersivePresentation.baseChange x.2 x.1.2.2).toPresentation⟩
noncomputable abbrev ChangeSystemGenerators {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationBaseDatum R A) : ChangedGeneratorDatum R A := letI := x.1.2.1.property; ⟨x.1,x.2,Algebra.Generators.baseChange x.2 x.1.2.2.toGenerators⟩
noncomputable abbrev ChangedPresentationGenerators {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ChangedPresentationDatum R A) : ChangedGeneratorDatum R A := ⟨x.1,x.2.1,x.2.2.toGenerators⟩
/-- Automorphism for transport. -/
noncomputable abbrev PresentationTransportChoice (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  SubmersiveData R A × (A ≃ₐ[R] A)
noncomputable abbrev PresentationTransportChoiceOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : PresentationTransportChoice R A) : Prop := x.1 = d
noncomputable abbrev TransportSubmersive {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationTransportChoice R A) : SubmersiveData R A := letI := x.1.2.1.property; ⟨x.1.1,x.1.2.1,Algebra.SubmersivePresentation.ofAlgEquiv x.1.2.2 x.2⟩
noncomputable abbrev TransportPresubmersive {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationTransportChoice R A) : PreSubmersiveData R A := letI := x.1.2.1.property; ⟨x.1.1,x.1.2.1.val,Algebra.PreSubmersivePresentation.ofAlgEquiv x.1.2.2.toPreSubmersivePresentation x.2⟩
noncomputable abbrev TransportOrdinary {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationTransportChoice R A) : AlgebraPresentationData R A := letI := x.1.2.1.property; ⟨x.1.1,x.1.2.1.val,Algebra.Presentation.ofAlgEquiv x.1.2.2.toPresentation x.2⟩
noncomputable abbrev TransportGenerators {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : PresentationTransportChoice R A) : GeneratorFamilyData R A := letI := x.1.2.1.property; ⟨x.1.1,Algebra.Generators.ofAlgEquiv x.1.2.2.toGenerators x.2⟩
/-- A tower with finite submersive presentations for both steps. -/
structure PresentationTowerData (R : Type) [CommRing R] where
  S : Type
  T : Type
  [rs : CommRing S]
  [rt : CommRing T]
  [as₁ : Algebra R S]
  [as₂ : Algebra R T]
  [as₃ : Algebra S T]
  [tower : IsScalarTower R S T]
  n : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  P : Algebra.SubmersivePresentation R S (Fin n) (Fin m)
  Q : Algebra.SubmersivePresentation S T (Fin u) (Fin v)
/-- Tower of finite submersive presentations. -/
noncomputable abbrev FiniteSubmersiveTower (R : Type) [CommRing R] : Type 1 :=
  PresentationTowerData R
noncomputable abbrev ComposedGeneratorExcess {R : Type} [CommRing R] (d : FiniteSubmersiveTower R) : ℝ := letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; ↑((Algebra.PreSubmersivePresentation.comp d.Q.toPreSubmersivePresentation d.P.toPreSubmersivePresentation).dimension : ℕ)
noncomputable abbrev SumGeneratorExcess {R : Type} [CommRing R] (d : FiniteSubmersiveTower R) : ℝ := letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; ↑((d.Q.dimension + d.P.dimension) : ℕ)
/-- Composite presentation in a tower. -/
noncomputable abbrev PresentationTowerComposite (R : Type) [CommRing R] : Type 1 :=
  Σ d : FiniteSubmersiveTower R, letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; Algebra.Presentation R d.T (Fin d.u ⊕ Fin d.n) (Fin d.v ⊕ Fin d.m)
noncomputable abbrev DirectCompositePresentation {R : Type} [CommRing R] (d : FiniteSubmersiveTower R) : PresentationTowerComposite R := letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; ⟨d,Algebra.Presentation.comp d.Q.toPresentation d.P.toPresentation⟩
noncomputable abbrev SubmersiveCompositePresentation {R : Type} [CommRing R] (d : FiniteSubmersiveTower R) : PresentationTowerComposite R := letI := d.rs; letI := d.rt; letI := d.as₁; letI := d.as₂; letI := d.as₃; letI := d.tower; ⟨d,(Algebra.SubmersivePresentation.comp d.Q d.P).toPresentation⟩
/-- Submersive ring of definition. -/
noncomputable abbrev SubmersiveRingOfDefinition (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, letI := d.2.1.property; {B : Subalgebra ℤ R // d.2.2.HasCoeffs B}
noncomputable abbrev SubmersiveRingOfDefinitionOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : SubmersiveRingOfDefinition R A) : Prop := x.1 = d
noncomputable abbrev DescendedJacobianValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveRingOfDefinition R A) : A := letI := x.1.2.1.property; letI := x.2.property; MvPolynomial.aeval x.1.2.2.val (Algebra.SubmersivePresentation.jacobianOfHasCoeffs x.1.2.2 x.2.val)
noncomputable abbrev DescendedInverseValue {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveRingOfDefinition R A) : A := letI := x.1.2.1.property; letI := x.2.property; MvPolynomial.aeval x.1.2.2.val (Algebra.SubmersivePresentation.invJacobianOfHasCoeffs x.1.2.2 x.2.val)
noncomputable abbrev OriginalJacobianInverse {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveData R A) : A := letI := x.2.1.property; ↑(x.2.2.jacobian_isUnit.unit⁻¹)
/-- Marked coefficient descent. -/
noncomputable abbrev MarkedSubmersiveDescent (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, letI := d.2.1.property; {B : Subalgebra ℤ R // d.2.2.HasCoeffs B} × d.2.1.val
noncomputable abbrev MarkedSubmersiveDescentOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : MarkedSubmersiveDescent R A) : Prop := x.1 = d
noncomputable abbrev EquationCoefficients {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : AlgebraPresentationData R A) : Set R := Algebra.Presentation.coeffs x.2.2
noncomputable abbrev DescentCoefficients {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : SubmersiveData R A) : Set R := letI := x.2.1.property; Algebra.SubmersivePresentation.coeffs x.2.2
/-- Polynomial in the presentation variables. -/
noncomputable abbrev DescentWitnessPolynomial (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : SubmersiveData R A, MvPolynomial d.1 R
noncomputable abbrev DescentWitnessPolynomialOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : SubmersiveData R A) (x : DescentWitnessPolynomial R A) : Prop := x.1 = d
noncomputable abbrev JacobianMultiplier {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedSubmersiveDescent R A) : DescentWitnessPolynomial R A := letI := x.1.2.1.property; letI := x.2.1.property; ⟨x.1,Algebra.SubmersivePresentation.jacobianRelations x.1.2.2 x.2.2⟩
noncomputable abbrev MappedJacobianMultiplier {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : MarkedSubmersiveDescent R A) : DescentWitnessPolynomial R A := letI := x.1.2.1.property; letI := x.2.1.property; ⟨x.1,MvPolynomial.map (algebraMap x.2.1.val R) (Algebra.SubmersivePresentation.jacobianRelationsOfHasCoeffs x.1.2.2 x.2.1.val x.2.2)⟩
/-- Algebra given by a scalar isomorphism. -/
noncomputable abbrev AlgebraByScalarIsomorphism (R : Type) [CommRing R] : Type 1 :=
  {S : CommAlgCat.{0} R // Function.Bijective (algebraMap R S)}
/-- Empty algebra presentation. -/
noncomputable abbrev EmptyPresentationData (R : Type) [CommRing R] : Type 1 :=
  Σ S : CommAlgCat.{0} R, Algebra.Presentation R S PEmpty.{1} PEmpty.{1}
/-- Empty generating system. -/
noncomputable abbrev EmptyGeneratorData (R : Type) [CommRing R] : Type 1 :=
  Σ S : CommAlgCat.{0} R, Algebra.Generators R S PEmpty.{1}
noncomputable abbrev EmptyPresentationByScalars {R : Type} [CommRing R] (x : AlgebraByScalarIsomorphism R) : EmptyPresentationData R := ⟨x.val,Algebra.Presentation.ofBijectiveAlgebraMap x.property⟩
noncomputable abbrev PreEmptyPresentationByScalars {R : Type} [CommRing R] (x : AlgebraByScalarIsomorphism R) : EmptyPresentationData R := ⟨x.val,(Algebra.PreSubmersivePresentation.ofBijectiveAlgebraMap x.property).toPresentation⟩
noncomputable abbrev SubEmptyPresentationByScalars {R : Type} [CommRing R] (x : AlgebraByScalarIsomorphism R) : EmptyPresentationData R := ⟨x.val,(Algebra.SubmersivePresentation.ofBijectiveAlgebraMap x.property).toPresentation⟩
noncomputable abbrev EmptySystemByScalars {R : Type} [CommRing R] (x : AlgebraByScalarIsomorphism R) : EmptyGeneratorData R := ⟨x.val,Algebra.Generators.ofSurjectiveAlgebraMap x.property.surjective⟩
noncomputable abbrev EmptySystemByPresentation {R : Type} [CommRing R] (x : EmptyPresentationData R) : EmptyGeneratorData R := ⟨x.1,x.2.toGenerators⟩
/-- Polynomial presentation indexed by scalars. -/
noncomputable abbrev FreePolynomialPresentation (R : Type) [CommRing R] : Type :=
  Σ I : Set R, Algebra.Presentation R (MvPolynomial ↥I R) ↥I PEmpty.{1}
/-- Polynomial generating system indexed by scalars. -/
noncomputable abbrev FreePolynomialSystem (R : Type) [CommRing R] : Type :=
  Σ I : Set R, Algebra.Generators R (MvPolynomial ↥I R) ↥I
noncomputable abbrev CanonicalFreePolynomialPresentation {R : Type} [CommRing R] (I : Set R) : FreePolynomialPresentation R := ⟨I,Algebra.Presentation.mvPolynomial R ↥I⟩
noncomputable abbrev PreFreePolynomialPresentation {R : Type} [CommRing R] (I : Set R) : FreePolynomialPresentation R := ⟨I,(Algebra.PreSubmersivePresentation.mvPolynomial R ↥I).toPresentation⟩
noncomputable abbrev SubFreePolynomialPresentation {R : Type} [CommRing R] (I : Set R) : FreePolynomialPresentation R := ⟨I,(Algebra.SubmersivePresentation.mvPolynomial R ↥I).toPresentation⟩
noncomputable abbrev CanonicalFreePolynomialSystem {R : Type} [CommRing R] (I : Set R) : FreePolynomialSystem R := ⟨I,Algebra.Generators.mvPolynomial R ↥I⟩
noncomputable abbrev UnderlyingFreePolynomialSystem {R : Type} [CommRing R] (x : FreePolynomialPresentation R) : FreePolynomialSystem R := ⟨x.1,x.2.toGenerators⟩
/-- Chain of two substitutions. -/
noncomputable abbrev ComposableSubstitutions (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Σ h k : GeneratorFamilyData R A, d.2.Hom h.2 × h.2.Hom k.2
noncomputable abbrev ComposableSubstitutionsOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : ComposableSubstitutions R A) : Prop := x.1 = d
noncomputable abbrev SuccessiveGeneratorComposite {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : ComposableSubstitutions R A) : GeneratorMorphData R A := ⟨x.1,x.2.2.1,Algebra.Generators.Hom.comp x.2.2.2.2 x.2.2.2.1⟩
noncomputable abbrev GeneratorSectionArrow {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorFamilyData R A) : GeneratorMorphData R A := ⟨x,x,Algebra.Generators.defaultHom x.2 x.2⟩
noncomputable abbrev SubstitutionThroughPolynomials {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorMorphData R A) : GeneratorMorphData R A := ⟨x.1,x.2.1,Algebra.Generators.Hom.equivAlgHom.symm ⟨x.2.2.toAlgHom,x.2.2.algebraMap_toAlgHom⟩⟩
noncomputable abbrev SubstitutionRightUnit {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorMorphData R A) : GeneratorMorphData R A := ⟨x.1,x.2.1,x.2.2.comp (.id x.1.2)⟩
/-- Generating subset. -/
noncomputable abbrev AlgebraGeneratingSubset (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type :=
  {s : Set A // Algebra.adjoin R s = ⊤}
noncomputable abbrev GeneratedBySubset {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : AlgebraGeneratingSubset R A) : GeneratorFamilyData R A := ⟨x.val,Algebra.Generators.ofSet x.property⟩
noncomputable abbrev GeneratorFamilyRange {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorFamilyData R A) : Set A := Set.range x.2.val
noncomputable abbrev GeneratingSubsetValues {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : AlgebraGeneratingSubset R A) : Set A := x.val
noncomputable abbrev ResectionFromValues {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorFamilyData R A) : GeneratorFamilyData R A := ⟨x.1,Algebra.Generators.ofSurjective x.2.val (fun a => ⟨x.2.σ a,x.2.aeval_val_σ a⟩)⟩
noncomputable abbrev ResectionFromMap {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorFamilyData R A) : GeneratorFamilyData R A := ⟨x.1,Algebra.Generators.ofAlgHom (MvPolynomial.aeval x.2.val) (fun a => ⟨x.2.σ a,x.2.aeval_val_σ a⟩)⟩
/-- Generator reordering. -/
noncomputable abbrev GeneratorReordering (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ d : GeneratorFamilyData R A, Equiv.Perm d.1
noncomputable abbrev GeneratorReorderingOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : GeneratorReordering R A) : Prop := x.1 = d
noncomputable abbrev ReorderedGeneratingSystem {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorReordering R A) : GeneratorFamilyData R A := ⟨x.1.1,Algebra.Generators.reindex x.1.2 x.2⟩
/-- Generator enlargement. -/
noncomputable abbrev GeneratorEnlargement (R A : Type) [CommRing R] [CommRing A] [Algebra R A] : Type 1 :=
  Σ _ : GeneratorFamilyData R A, Σ I : Type, I → A
noncomputable abbrev GeneratorEnlargementOf {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (d : GeneratorFamilyData R A) (x : GeneratorEnlargement R A) : Prop := x.1 = d
noncomputable abbrev EnlargedGeneratingSystem {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorEnlargement R A) : GeneratorFamilyData R A := ⟨_,Algebra.Generators.extend x.1.2 x.2.2⟩
noncomputable abbrev CombinedGeneratorValues {A R : Type} [CommRing R] [CommRing A] [Algebra R A] (x : GeneratorEnlargement R A) : Set A := Set.range x.1.2.val ∪ Set.range x.2.2
/-- a finite set and a multiset of prescribed size -/
abbrev JBSymMembership : Type _ := Σ n : ℕ, Finset ℕ × Sym ℕ n
noncomputable abbrev JBSymMembershipProperty (x : JBSymMembership) : Prop := by
  rcases x with ⟨n,s,m⟩
  exact m ∈ s.sym n ↔ ∀ a ∈ m, a ∈ s
/-- a nonempty symmetric tuple of optional natural numbers -/
abbrev JBSymOption : Type _ := Σ n : ℕ, Sym (Option ℕ) (n+1)
noncomputable abbrev JBSymOptionProperty (x : JBSymOption) : Prop := by
  rcases x with ⟨n,s⟩
  exact SymOptionSuccEquiv.decode (SymOptionSuccEquiv.encode s) = s
/-- a multiset with two compatible cardinality witnesses -/
abbrev JBSymTransportation : Type _ := Σ n : ℕ, Σ m : Multiset ℕ, {k : ℕ // m.card = k ∧ k = n}
noncomputable abbrev JBSymTransportationProperty (x : JBSymTransportation) : Prop := by
  rcases x with ⟨n,m,k,h,e⟩
  exact (Sym.cast e (Sym.mk m h) : Multiset ℕ) = m
/-- a list of natural numbers -/
abbrev JBListSymmetricPairs : Type _ := List ℕ
noncomputable abbrev JBListSymmetricPairsProperty (x : JBListSymmetricPairs) : Prop := by
  let l := x
  exact l.sym2.map (Sym2.equivSym ℕ) = l.sym 2
abbrev JBSymWithZeroBase : Type := ℕ × ℕ

/-- a tuple containing zero -/
abbrev JBSymWithZeroSource : Type _ := Σ z : JBSymWithZeroBase, {s : Sym (Fin (z.1+1)) (z.2+1) // 0 ∈ s}
/-- the remaining tuple -/
abbrev JBSymWithZeroTarget : Type _ := Σ z : JBSymWithZeroBase, Sym (Fin (z.1+1)) z.2
noncomputable abbrev JBSymWithZeroEquiv : JBSymWithZeroSource ≃ JBSymWithZeroTarget := Equiv.sigmaCongrRight fun z => Sym.e1 (n := z.1) (k := z.2)
noncomputable abbrev JBSymWithZeroForward (x : JBSymWithZeroSource) : JBSymWithZeroTarget := JBSymWithZeroEquiv x
noncomputable abbrev JBSymWithZeroBackward (x : JBSymWithZeroTarget) : JBSymWithZeroSource := JBSymWithZeroEquiv.symm x
abbrev JBSymWithoutZeroBase : Type := ℕ × ℕ

/-- a tuple avoiding zero -/
abbrev JBSymWithoutZeroSource : Type _ := Σ z : JBSymWithoutZeroBase, {s : Sym (Fin (z.1+2)) z.2 // 0 ∉ s}
/-- the tuple with every index decreased by one -/
abbrev JBSymWithoutZeroTarget : Type _ := Σ z : JBSymWithoutZeroBase, Sym (Fin (z.1+1)) z.2
noncomputable abbrev JBSymWithoutZeroEquiv : JBSymWithoutZeroSource ≃ JBSymWithoutZeroTarget := Equiv.sigmaCongrRight fun z => Sym.e2 (n := z.1) (k := z.2)
noncomputable abbrev JBSymWithoutZeroForward (x : JBSymWithoutZeroSource) : JBSymWithoutZeroTarget := JBSymWithoutZeroEquiv x
noncomputable abbrev JBSymWithoutZeroBackward (x : JBSymWithoutZeroTarget) : JBSymWithoutZeroSource := JBSymWithoutZeroEquiv.symm x
abbrev JBSymInsertionBase : Type := Σ s : Finset ℕ, {a : ℕ // a ∉ s} × ℕ

/-- a symmetric tuple after adjoining a new letter -/
abbrev JBSymInsertionSource : Type _ := Σ z : JBSymInsertionBase, ↥((insert z.2.1.val z.1).sym z.2.2)
/-- the multiplicity of the new letter and the remaining tuple -/
abbrev JBSymInsertionTarget : Type _ := Σ z : JBSymInsertionBase, Σ i : Fin (z.2.2 + 1), ↥(z.1.sym (z.2.2 - i.val))
noncomputable abbrev JBSymInsertionEquiv : JBSymInsertionSource ≃ JBSymInsertionTarget := Equiv.sigmaCongrRight fun z => Finset.symInsertEquiv (n := z.2.2) z.2.1.property
noncomputable abbrev JBSymInsertionForward (x : JBSymInsertionSource) : JBSymInsertionTarget := JBSymInsertionEquiv x
noncomputable abbrev JBSymInsertionBackward (x : JBSymInsertionTarget) : JBSymInsertionSource := JBSymInsertionEquiv.symm x
/-- a collection of bounds, available indices and a proposed selection -/
abbrev JBListDependentChoice : Type _ := Σ s : List ℕ, (∀ a : ℕ, List (Fin a)) × (∀ i ∈ s, Fin i)
noncomputable abbrev JBListDependentChoiceProperty (x : JBListDependentChoice) : Prop := by
  rcases x with ⟨s,t,f⟩
  exact f ∈ List.pi s t ↔ ∀ i (h : i ∈ s), f i h ∈ t i
/-- a collection of bounds, available indices and a proposed selection -/
abbrev JBFinsetDependentChoice : Type _ := Σ s : Finset ℕ, (∀ a : ℕ, Finset (Fin a)) × (∀ i ∈ s, Fin i)
noncomputable abbrev JBFinsetDependentChoiceProperty (x : JBFinsetDependentChoice) : Prop := by
  rcases x with ⟨s,t,f⟩
  exact f ∈ Finset.pi s t ↔ ∀ i (h : i ∈ s), f i h ∈ t i
/-- a collection of bounds, available indices and a proposed selection -/
abbrev JBMultisetDependentChoice : Type _ := Σ s : Multiset ℕ, (∀ a : ℕ, Multiset (Fin a)) × (∀ i ∈ s, Fin i)
noncomputable abbrev JBMultisetDependentChoiceProperty (x : JBMultisetDependentChoice) : Prop := by
  rcases x with ⟨s,t,f⟩
  exact f ∈ Multiset.pi s t ↔ ∀ i (h : i ∈ s), f i h ∈ t i
/-- a selection of bounded indices on a nonempty list -/
abbrev JBListProductChoice : Type _ := Σ a : ℕ, Σ l : List ℕ, ∀ i ∈ a :: l, Fin i
noncomputable abbrev JBListProductChoiceProperty (x : JBListProductChoice) : Prop := by
  rcases x with ⟨a,l,f⟩
  exact List.Pi.cons a l (List.Pi.head f) (List.Pi.tail f) = f
/-- a selection on a multiset with distinguished member -/
abbrev JBMultisetProductChoice : Type _ := Σ a : ℕ, Σ l : Multiset ℕ, ∀ i ∈ a ::ₘ l, Fin i
noncomputable abbrev JBMultisetProductChoiceProperty (x : JBMultisetProductChoice) : Prop := by
  rcases x with ⟨a,l,f⟩
  exact Multiset.Pi.cons l a (f a (Multiset.mem_cons_self _ _)) (fun i hi => f i (Multiset.mem_cons_of_mem hi)) = f
/-- a new bound and value together with a finite selection -/
abbrev JBFinsetProductChoice : Type _ := Σ a : ℕ, Σ s : Finset ℕ, Fin a × (∀ i ∈ s, Fin i)
noncomputable abbrev JBFinsetProductChoiceProperty (x : JBFinsetProductChoice) : Prop := by
  rcases x with ⟨a,s,b,f⟩
  exact Finset.Pi.cons s a b f a (Finset.mem_insert_self _ _) = b
abbrev JBConsCoordinateBase : Type := Σ s : Finset ℕ, {a : ℕ // a ∉ s}

/-- a bounded choice on a set with a new coordinate -/
abbrev JBConsCoordinateSource : Type _ := Σ z : JBConsCoordinateBase, (∀ i ∈ Finset.cons z.2.val z.1 z.2.property, Fin (i+1))
/-- the new choice and the original family -/
abbrev JBConsCoordinateTarget : Type _ := Σ z : JBConsCoordinateBase, Fin (z.2.val+1) × (∀ i ∈ z.1, Fin (i+1))
noncomputable abbrev JBConsCoordinateEquiv : JBConsCoordinateSource ≃ JBConsCoordinateTarget := Equiv.sigmaCongrRight fun z => Finset.consPiProdEquiv (fun i => Fin (i+1)) z.2.property
noncomputable abbrev JBConsCoordinateForward (x : JBConsCoordinateSource) : JBConsCoordinateTarget := JBConsCoordinateEquiv x
noncomputable abbrev JBConsCoordinateBackward (x : JBConsCoordinateTarget) : JBConsCoordinateSource := JBConsCoordinateEquiv.symm x
abbrev JBInsertCoordinateBase : Type := Σ s : Finset ℕ, {a : ℕ // a ∉ s}

/-- a bounded choice after insertion -/
abbrev JBInsertCoordinateSource : Type _ := Σ z : JBInsertCoordinateBase, (∀ i ∈ insert z.2.val z.1, Fin (i+1))
/-- the new choice and remaining coordinates -/
abbrev JBInsertCoordinateTarget : Type _ := Σ z : JBInsertCoordinateBase, Fin (z.2.val+1) × (∀ i ∈ z.1, Fin (i+1))
noncomputable abbrev JBInsertCoordinateEquiv : JBInsertCoordinateSource ≃ JBInsertCoordinateTarget := Equiv.sigmaCongrRight fun z => Finset.insertPiProdEquiv (fun i => Fin (i+1)) z.2.property
noncomputable abbrev JBInsertCoordinateForward (x : JBInsertCoordinateSource) : JBInsertCoordinateTarget := JBInsertCoordinateEquiv x
noncomputable abbrev JBInsertCoordinateBackward (x : JBInsertCoordinateTarget) : JBInsertCoordinateSource := JBInsertCoordinateEquiv.symm x
abbrev JBNewOptionalPointBase : Type := Σ s : Finset ℕ, {a : ℕ // a ∉ s}

/-- an element after adjoining a new point -/
abbrev JBNewOptionalPointSource : Type _ := Σ z : JBNewOptionalPointBase, ↥(insert z.2.val z.1)
/-- an original letter or the distinguished extra point -/
abbrev JBNewOptionalPointTarget : Type _ := Σ z : JBNewOptionalPointBase, Option ↥z.1
noncomputable abbrev JBNewOptionalPointEquiv : JBNewOptionalPointSource ≃ JBNewOptionalPointTarget := Equiv.sigmaCongrRight fun z => Finset.subtypeInsertEquivOption z.2.property
noncomputable abbrev JBNewOptionalPointForward (x : JBNewOptionalPointSource) : JBNewOptionalPointTarget := JBNewOptionalPointEquiv x
noncomputable abbrev JBNewOptionalPointBackward (x : JBNewOptionalPointTarget) : JBNewOptionalPointSource := JBNewOptionalPointEquiv.symm x
/-- a singleton tuple and a finitely supported family of finite tuples -/
abbrev JBSeparatedSupport : Type _ := (Fin 1 → ℤ) × DFinsupp (fun i : ℕ => Fin (i+1) → ℤ)
noncomputable abbrev JBSeparatedSupportProperty (x : JBSeparatedSupport) : Prop := by
  rcases x with ⟨a,f⟩
  exact let B : Option ℕ → Type := fun i => Fin (i.getD 0 + 1) → ℤ; DFinsupp.equivProdDFinsupp (α := B) (DFinsupp.extendWith (α := B) a f) = (a,f)
/-- a marked occurrence and an equality of multisets -/
abbrev JBMultisetEmbedding : Type _ := Σ s t : Multiset ℕ, {_x : ↥s // s = t}
noncomputable abbrev JBMultisetEmbeddingProperty (x : JBMultisetEmbedding) : Prop := by
  rcases x with ⟨s,t,x,h⟩
  exact Multiset.coeEmbedding t (Multiset.cast h x) = Multiset.coeEmbedding s x
/-- a finitely supported exponent vector -/
abbrev JBDegLexCoordinates : Type _ := Finsupp ℕ ℕ
noncomputable abbrev JBDegLexCoordinatesProperty (x : JBDegLexCoordinates) : Prop := by
  let f := x
  exact ofDegLex (toDegLex f) = f ∧ DegLex.rec (β := fun _ => Finsupp ℕ ℕ) id (toDegLex f) = f
/-- a monomial order and an exponent vector with an extra bottom element -/
abbrev JBExtendedMonomialOrder : Type _ := MonomialOrder.{0,0} ℕ × WithBot (Finsupp ℕ ℕ)
noncomputable abbrev JBExtendedMonomialOrderProperty (x : JBExtendedMonomialOrder) : Prop := by
  rcases x with ⟨m,f⟩
  exact m.toWithBotSyn.symm (m.toWithBotSyn f) = f
/-- a multiset, map and marked occurrence -/
abbrev JBMultisetOccurrenceMap : Type _ := Σ s : Multiset ℕ, (ℕ → ℕ) × ↥s
noncomputable abbrev JBMultisetOccurrenceMapProperty (x : JBMultisetOccurrenceMap) : Prop := by
  rcases x with ⟨s,f,a⟩
  exact ((Multiset.mapEquivAux s f).out.1 a : ℕ) = f a
/-- an array index with three blocks of dimensions -/
abbrev JBHolorIndexAssociation : Type _ := Σ a b c : List ℕ, HolorIndex (a ++ b ++ c)
noncomputable abbrev JBHolorIndexAssociationProperty (x : JBHolorIndexAssociation) : Prop := by
  rcases x with ⟨a,b,c,x⟩
  exact HolorIndex.assocLeft (HolorIndex.assocRight (ds₁ := a) (ds₂ := b) (ds₃ := c) x) = x
/-- a natural number array with three blocks of dimensions -/
abbrev JBHolorAssociation : Type _ := Σ a b c : List ℕ, Holor ℕ (a ++ b ++ c)
noncomputable abbrev JBHolorAssociationProperty (x : JBHolorAssociation) : Prop := by
  rcases x with ⟨a,b,c,x⟩
  exact Holor.assocLeft (Holor.assocRight (ds₁ := a) (ds₂ := b) (ds₃ := c) x) = x
/-- two generating sets -/
abbrev JBPrincipalFilterBasis : Type _ := Set ℕ × Set ℕ
noncomputable abbrev JBPrincipalFilterBasisProperty (x : JBPrincipalFilterBasis) : Prop := by
  rcases x with ⟨s,t⟩
  exact let a := Filter.Realizer.principal s; let b := Filter.Realizer.principal t; (a.sup b).F ((),()) = s ∪ t ∧ (a.inf b).F ((),()) = s ∩ t ∧ (a.prod b).F ((),()) = Set.prod s t
/-- a function and a principal generator -/
abbrev JBPrincipalFilterBasisImage : Type _ := (ℕ → ℕ) × Set ℕ
noncomputable abbrev JBPrincipalFilterBasisImageProperty (x : JBPrincipalFilterBasisImage) : Prop := by
  rcases x with ⟨f,s⟩
  exact let b := Filter.Realizer.principal s; (b.map f).F () = f '' s ∧ (b.comap f).F () = f ⁻¹' s
/-- a finite set of excluded points -/
abbrev JBCofiniteBasis : Type _ := Finset ℕ
noncomputable abbrev JBCofiniteBasisProperty (x : JBCofiniteBasis) : Prop := by
  let s := x
  exact (@Filter.Realizer.cofinite ℕ _).F s = {i | i ∉ s} ∧ (@Filter.Realizer.top ℕ).F () = Set.univ ∧ (@Filter.Realizer.bot ℕ).F () = ∅
/-- a filter with a basis and a permutation of its indices -/
abbrev JBFilterBasisReindex : Type _ := Σ f : Filter ℕ, Σ b : Filter.Realizer.{0,0} f, b.σ ≃ b.σ
noncomputable abbrev JBFilterBasisReindexProperty (x : JBFilterBasisReindex) : Prop := by
  rcases x with ⟨f,b,e⟩
  exact ∀ i : b.σ, (Filter.Realizer.ofEquiv b e).F i = b.F (e.symm i)
/-- an indexed meet basis and a test set -/
abbrev JBFilterBasisGenerator : Type _ := CFilter (Set ℕ) ℕ × Set ℕ
noncomputable abbrev JBFilterBasisGeneratorProperty (x : JBFilterBasisGenerator) : Prop := by
  rcases x with ⟨b,s⟩
  exact s ∈ b.toFilter ↔ ∃ i, b i ⊆ s
/-- a filter and one of its members -/
abbrev JBFilterCanonical : Type _ := Σ f : Filter ℕ, ↥f.sets
noncomputable abbrev JBFilterCanonicalProperty (x : JBFilterCanonical) : Prop := by
  rcases x with ⟨f,s⟩
  exact (Filter.Realizer.ofFilter f).F s = s.val
/-- a basis and an equality of filters -/
abbrev JBFilterTransport : Type _ := Σ f g : Filter ℕ, {_b : Filter.Realizer.{0,0} f // f = g}
noncomputable abbrev JBFilterTransportProperty (x : JBFilterTransport) : Prop := by
  rcases x with ⟨f,g,b,h⟩
  exact (Filter.Realizer.ofEq h b).σ = b.σ
/-- an index set and a family of sets -/
abbrev JBPrincipalBind : Type _ := Set ℕ × (ℕ → Set ℕ)
noncomputable abbrev JBPrincipalBindProperty (x : JBPrincipalBind) : Prop := by
  rcases x with ⟨s,t⟩
  exact (Filter.Realizer.bind (Filter.Realizer.principal s) (fun i => Filter.Realizer.principal (t i))).F ⟨(), fun _ _ => ()⟩ = ⋃ i ∈ s, t i
/-- a family of principal generators -/
abbrev JBPrincipalISup : Type _ := ℕ → Set ℕ
noncomputable abbrev JBPrincipalISupProperty (x : JBPrincipalISup) : Prop := by
  let t := x
  exact (Filter.Realizer.iSup (fun i => Filter.Realizer.principal (t i))).F (fun _ => ()) = ⋃ i, t i
/-- a basis on the naturals, a permutation of labels and an index -/
abbrev JBTopologyReindex : Type _ := Ctop ℕ ℕ × (ℕ ≃ ℕ) × ℕ
noncomputable abbrev JBTopologyReindexProperty (x : JBTopologyReindex) : Prop := by
  rcases x with ⟨b,e,i⟩
  letI : TopologicalSpace ℕ := b.toTopsp
  exact (b.toRealizer.ofEquiv e).F i = b (e.symm i) ∧ (b.ofEquiv e) i = b (e.symm i)
/-- a topology, point and open neighborhood -/
abbrev JBTopologyNeighborhood : Type _ := Σ _t : TopologicalSpace ℕ, Σ x : ℕ, {s : Set ℕ // IsOpen s ∧ x ∈ s}
noncomputable abbrev JBTopologyNeighborhoodProperty (x : JBTopologyNeighborhood) : Prop := by
  rcases x with ⟨t,x,s,ho,hx⟩
  exact ((@Ctop.Realizer.id ℕ t).nhds x).F ⟨⟨s,ho⟩,hx⟩ = s
/-- a map and a source point -/
abbrev JBDiagonalPoint : Type _ := (ℕ → ℕ) × ℕ
noncomputable abbrev JBDiagonalPointProperty (x : JBDiagonalPoint) : Prop := by
  rcases x with ⟨f,x⟩
  exact toPullbackDiag f x ∈ Function.pullbackDiagonal f
/-- two maps with a pair of source points over the same target -/
abbrev JBProjectedDiagonal : Type _ := Σ f g : ℕ → ℕ, Function.Pullback f g
noncomputable abbrev JBProjectedDiagonalProperty (x : JBProjectedDiagonal) : Prop := by
  rcases x with ⟨f,g,p⟩
  exact Function.PullbackSelf.map_snd (f := f) (g := g) (toPullbackDiag Function.Pullback.fst p) = toPullbackDiag g p.snd
/-- a natural base point with an integer fiber coordinate -/
abbrev JBConstantBundlePoint : Type _ := Bundle.TotalSpace ℤ (fun _ : ℕ => ℤ)
noncomputable abbrev JBConstantBundlePointProperty (x : JBConstantBundlePoint) : Prop := by
  let p := x
  exact (Bundle.TotalSpace.toProd ℕ ℤ).symm (Bundle.TotalSpace.toProd ℕ ℤ p) = p
/-- a family of bounded indices and a selected row -/
abbrev JBDMatrixColumn : Type _ := (∀ i : ℕ, Fin (i+1)) × ℕ
noncomputable abbrev JBDMatrixColumnProperty (x : JBDMatrixColumn) : Prop := by
  rcases x with ⟨f,i⟩
  exact DMatrix.col f i () = f i ∧ DMatrix.row f () i = f i
/-- a matrix of bounded naturals and one position -/
abbrev JBDMatrixMap : Type _ := DMatrix ℕ ℕ (fun i j => Fin (i+j+1)) × ℕ × ℕ
noncomputable abbrev JBDMatrixMapProperty (x : JBDMatrixMap) : Prop := by
  rcases x with ⟨m,i,j⟩
  exact (DMatrix.map m (β := fun _ _ => ℕ) (fun {_ _} a => a.val)) i j = (m i j).val
abbrev JBSymSparseMultiplicityBase : Type 1 := Type × ℕ

/-- an unordered tuple of a prescribed length -/
abbrev JBSymSparseMultiplicitySource : Type _ := Σ z : JBSymSparseMultiplicityBase, Sym z.1 z.2
/-- a finitely supported count function of that weight -/
abbrev JBSymSparseMultiplicityTarget : Type _ := Σ z : JBSymSparseMultiplicityBase, {p : Finsupp z.1 ℕ // p.sum (fun _ => id) = z.2}
noncomputable abbrev JBSymSparseMultiplicityEquiv : JBSymSparseMultiplicitySource ≃ JBSymSparseMultiplicityTarget := Equiv.sigmaCongrRight fun z => by classical exact Sym.equivNatSum z.1 z.2
noncomputable abbrev JBSymSparseMultiplicityForward (x : JBSymSparseMultiplicitySource) : JBSymSparseMultiplicityTarget := JBSymSparseMultiplicityEquiv x
noncomputable abbrev JBSymSparseMultiplicityBackward (x : JBSymSparseMultiplicityTarget) : JBSymSparseMultiplicitySource := JBSymSparseMultiplicityEquiv.symm x
abbrev JBSymDenseMultiplicityBase : Type := ℕ × ℕ

/-- a tuple over a finite alphabet -/
abbrev JBSymDenseMultiplicitySource : Type _ := Σ z : JBSymDenseMultiplicityBase, Sym (Fin z.1) z.2
/-- the full vector of letter counts -/
abbrev JBSymDenseMultiplicityTarget : Type _ := Σ z : JBSymDenseMultiplicityBase, {p : Fin z.1 → ℕ // ∑ i, p i = z.2}
noncomputable abbrev JBSymDenseMultiplicityEquiv : JBSymDenseMultiplicitySource ≃ JBSymDenseMultiplicityTarget := Equiv.sigmaCongrRight fun z => Sym.equivNatSumOfFintype (Fin z.1) z.2
noncomputable abbrev JBSymDenseMultiplicityForward (x : JBSymDenseMultiplicitySource) : JBSymDenseMultiplicityTarget := JBSymDenseMultiplicityEquiv x
noncomputable abbrev JBSymDenseMultiplicityBackward (x : JBSymDenseMultiplicityTarget) : JBSymDenseMultiplicitySource := JBSymDenseMultiplicityEquiv.symm x
/-- a well-founded tree labelled by its branching numbers -/
abbrev JBFiniteArityTree : Type _ := WType (fun n : ℕ => Fin n)
noncomputable abbrev JBFiniteArityTreeProperty (x : JBFiniteArityTree) : Prop := by
  let t := x
  exact let e := WType.equivSigma (fun n : ℕ => Fin n); e.symm (e t) = t ∧ 0 < WType.depth t
/-- the zero or successor constructor -/
abbrev JBNaturalConstructor : Type _ := WType.Natα
noncomputable abbrev JBNaturalConstructorProperty (x : JBNaturalConstructor) : Prop := by
  let a := x
  exact let e : WType.Natα ≃ PUnit.{1} ⊕ PUnit.{1} := WType.NatαEquivPUnitSumPUnit; e.symm (e a) = a
abbrev JBQuotientProductBase : Type := Setoid ℕ × Setoid ℤ

/-- two classes under separate equivalence relations -/
abbrev JBQuotientProductSource : Type _ := Σ z : JBQuotientProductBase, Quotient z.1 × Quotient z.2
/-- a class under the product relation -/
abbrev JBQuotientProductTarget : Type _ := Σ z : JBQuotientProductBase, Quotient (z.1.prod z.2)
noncomputable abbrev JBQuotientProductEquiv : JBQuotientProductSource ≃ JBQuotientProductTarget := Equiv.sigmaCongrRight fun z => Setoid.prodQuotientEquiv z.1 z.2
noncomputable abbrev JBQuotientProductForward (x : JBQuotientProductSource) : JBQuotientProductTarget := JBQuotientProductEquiv x
noncomputable abbrev JBQuotientProductBackward (x : JBQuotientProductTarget) : JBQuotientProductSource := JBQuotientProductEquiv.symm x
abbrev JBQuotientFamilyBase : Type := (∀ n : ℕ, Setoid (Fin (n+1)))

/-- a family of classes for varying relations -/
abbrev JBQuotientFamilySource : Type _ := Σ z : JBQuotientFamilyBase, (∀ i, Quotient (z i))
/-- a class of functions up to pointwise equivalence -/
abbrev JBQuotientFamilyTarget : Type _ := Σ z : JBQuotientFamilyBase, Quotient (@piSetoid ℕ (fun i => Fin (i+1)) z)
noncomputable abbrev JBQuotientFamilyEquiv : JBQuotientFamilySource ≃ JBQuotientFamilyTarget := Equiv.sigmaCongrRight fun z => Setoid.piQuotientEquiv z
noncomputable abbrev JBQuotientFamilyForward (x : JBQuotientFamilySource) : JBQuotientFamilyTarget := JBQuotientFamilyEquiv x
noncomputable abbrev JBQuotientFamilyBackward (x : JBQuotientFamilyTarget) : JBQuotientFamilySource := JBQuotientFamilyEquiv.symm x
/-- a dyadic coordinate and a precision -/
abbrev JBDyadicStepAddition : Type _ := Dyadic × ℤ
noncomputable abbrev JBDyadicStepAdditionProperty (x : JBDyadicStepAddition) : Prop := by
  rcases x with ⟨a,p⟩
  exact Dyadic.toRealAddMonoidHom (a + Dyadic.step p) = Dyadic.toRealOrderEmbedding a + Dyadic.toRealOrderEmbedding (Dyadic.step p)
/-- two dyadic numbers -/
abbrev JBDyadicOrderTest : Type _ := Dyadic × Dyadic
noncomputable abbrev JBDyadicOrderTestProperty (x : JBDyadicOrderTest) : Prop := by
  rcases x with ⟨a,b⟩
  exact Dyadic.toRealOrderEmbedding a ≤ Dyadic.toRealOrderEmbedding b ↔ a ≤ b
abbrev JBLexBottomBase : Type 1 := Type

/-- a subset with a formal bottom -/
abbrev JBLexBottomSource : Type _ := Σ z : JBLexBottomBase, WithBot (Set z)
/-- a lexicographic sum with one point first -/
abbrev JBLexBottomTarget : Type _ := Σ z : JBLexBottomBase, Lex (PUnit.{1} ⊕ Set z)
noncomputable abbrev JBLexBottomEquiv : JBLexBottomSource ≃ JBLexBottomTarget := Equiv.sigmaCongrRight fun z => (WithBot.orderIsoPUnitSumLex (α := Set z)).toEquiv
noncomputable abbrev JBLexBottomForward (x : JBLexBottomSource) : JBLexBottomTarget := JBLexBottomEquiv x
noncomputable abbrev JBLexBottomBackward (x : JBLexBottomTarget) : JBLexBottomSource := JBLexBottomEquiv.symm x
abbrev JBLexTopBase : Type 1 := Type

/-- a subset with a formal top -/
abbrev JBLexTopSource : Type _ := Σ z : JBLexTopBase, WithTop (Set z)
/-- a lexicographic sum with one point last -/
abbrev JBLexTopTarget : Type _ := Σ z : JBLexTopBase, Lex (Set z ⊕ PUnit.{1})
noncomputable abbrev JBLexTopEquiv : JBLexTopSource ≃ JBLexTopTarget := Equiv.sigmaCongrRight fun z => (WithTop.orderIsoSumLexPUnit (α := Set z)).toEquiv
noncomputable abbrev JBLexTopForward (x : JBLexTopSource) : JBLexTopTarget := JBLexTopEquiv x
noncomputable abbrev JBLexTopBackward (x : JBLexTopTarget) : JBLexTopSource := JBLexTopEquiv.symm x
/-- a list of indices, a dependent family and a listed index -/
abbrev JBTProdComponent : Type _ := Σ l : List ℕ, (∀ i : ℕ, Fin (i+1)) × {i : ℕ // i ∈ l}
noncomputable abbrev JBTProdComponentProperty (x : JBTProdComponent) : Prop := by
  rcases x with ⟨l,f,i,h⟩
  exact List.TProd.elim (List.TProd.mk l f) h = f i
/-- a tuple indexed by a complete enumeration without repetitions -/
abbrev JBTProdComponents : Type _ := Σ n : ℕ, Σ l : List (Fin n), {_v : List.TProd (fun i : Fin n => Fin (i.val+1)) l // l.Nodup ∧ ∀ i, i ∈ l}
noncomputable abbrev JBTProdComponentsProperty (x : JBTProdComponents) : Prop := by
  rcases x with ⟨n,l,v,h,c⟩
  exact List.TProd.piEquivTProd (α := fun i : Fin n => Fin (i.val+1)) h c (List.TProd.elim' c v) = v
/-- a function on tuples of varying types -/
abbrev JBHeterogeneousCurry : Type _ := Σ n : ℕ, Σ p : Fin n → Type, ((i : Fin n) → p i) → ℕ
noncomputable abbrev JBHeterogeneousCurryProperty (x : JBHeterogeneousCurry) : Prop := by
  rcases x with ⟨n,p,f⟩
  exact Function.FromTypes.uncurry (Function.FromTypes.curry f) = f
/-- a natural-valued function on a tuple of natural numbers -/
abbrev JBHomogeneousCurry : Type _ := Σ n : ℕ, (Fin n → ℕ) → ℕ
noncomputable abbrev JBHomogeneousCurryProperty (x : JBHomogeneousCurry) : Prop := by
  rcases x with ⟨n,f⟩
  exact Function.OfArity.uncurry (Function.OfArity.curry f) = f
/-- a set on which a selector returns no value -/
abbrev JBStoppingSelection : Type _ := Σ s : Set ℕ, {f : Set ℕ → Option ℕ // f s = none}
noncomputable abbrev JBStoppingSelectionProperty (x : JBStoppingSelection) : Prop := by
  rcases x with ⟨s,f,h⟩
  exact ∀ n, Set.enumerate f s n = none
/-- a finite domain, candidate value and partially defined injection -/
abbrev JBPartialImage : Type _ := Σ _s : Finset ℕ, Σ _b : ℕ, {f : ℕ → Option ℕ // ∀ a a' c, c ∈ f a → c ∈ f a' → a = a'}
noncomputable abbrev JBPartialImageProperty (x : JBPartialImage) : Prop := by
  rcases x with ⟨s,b,f,h⟩
  exact b ∈ Finset.filterMap f s h ↔ ∃ a ∈ s, f a = some b
/-- a relation and an element of its quotient -/
abbrev JBQuotientOut : Type _ := Σ r : ℕ → ℕ → Prop, Quot r
noncomputable abbrev JBQuotientOutProperty (x : JBQuotientOut) : Prop := by
  rcases x with ⟨r,q⟩
  exact Quot.mk r (Quot.out q) = q
/-- a list of natural numbers and an optional initial candidate -/
abbrev JBChooseMinimum : Type _ := List ℕ × Option ℕ
noncomputable abbrev JBChooseMinimumProperty (x : JBChooseMinimum) : Prop := by
  rcases x with ⟨l,o⟩
  exact l.foldl (List.argAux (· < ·)) o = none ↔ l = [] ∧ o = none
/-- a natural prime -/
abbrev JBPrimeSingleton : Type _ := Nat.Primes
noncomputable abbrev JBPrimeSingletonProperty (x : JBPrimeSingleton) : Prop := by
  let p := x
  exact Multiset.card (PrimeMultiset.ofPrime p) = 1
/-- a binary tree labelled by naturals -/
abbrev JBOrderedTreeShape : Type _ := BinaryTree ℕ
noncomputable abbrev JBOrderedTreeShapeProperty (x : JBOrderedTreeShape) : Prop := by
  let t := x
  exact Ordnode.toBinaryTree (BinaryTree.toOrdNode t) = t ∧ t.toOrdNode.size = t.numNodes
/-- a partition indexed by the naturals and a marked point -/
abbrev JBPartitionProjection : Type _ := Σ s : ℕ → Set ℕ, ℕ × IndexedPartition s
noncomputable abbrev JBPartitionProjectionProperty (x : JBPartitionProjection) : Prop := by
  rcases x with ⟨s,x,h⟩
  exact h.equivQuotient (h.index x) = h.proj x
/-- the starting index and initial value -/
abbrev JBRisingRecursion : Type _ := ℕ × ℕ
noncomputable abbrev JBRisingRecursionProperty (x : JBRisingRecursion) : Prop := by
  rcases x with ⟨n,a⟩
  exact Nat.leRec (motive := fun _ _ => ℕ) a (fun {_} _ x => x+1) (Nat.le_refl n) = a
/-- the final index and final value -/
abbrev JBFallingRecursion : Type _ := ℕ × ℕ
noncomputable abbrev JBFallingRecursionProperty (x : JBFallingRecursion) : Prop := by
  rcases x with ⟨n,a⟩
  exact Nat.decreasingInduction (motive := fun _ _ => ℕ) (fun _ _ x => x+1) a (Nat.le_refl n) = a
/-- values at zero and one -/
abbrev JBBinaryRecursion : Type _ := ℕ × ℕ
noncomputable abbrev JBBinaryRecursionProperty (x : JBBinaryRecursion) : Prop := by
  rcases x with ⟨a,b⟩
  exact Nat.binaryRecFromOne (motive := fun _ => ℕ) a b (fun _ _ _ x => x+1) 0 = a ∧ Nat.binaryRecFromOne (motive := fun _ => ℕ) a b (fun _ _ _ x => x+1) 1 = b
/-- a starting integer and an initial value -/
abbrev JBIntDirected : Type _ := ℤ × ℤ
noncomputable abbrev JBIntDirectedProperty (x : JBIntDirected) : Prop := by
  rcases x with ⟨b,a⟩
  exact Int.leInduction (motive := fun _ _ => ℤ) a (fun _ _ x => x+1) b b.le_refl = a ∧ Int.leInductionDown (motive := fun _ _ => ℤ) a (fun _ _ x => x-1) b b.le_refl = a
/-- a base point and prescribed value -/
abbrev JBIntTwoWay : Type _ := ℤ × ℤ
noncomputable abbrev JBIntTwoWayProperty (x : JBIntTwoWay) : Prop := by
  rcases x with ⟨b,a⟩
  exact Int.inductionOn' (motive := fun _ => ℤ) b b a (fun _ _ x => x+1) (fun _ _ x => x-1) = a
/-- a natural number to test for a square factor -/
abbrev JBSquareSearch : Type _ := ℕ
noncomputable abbrev JBSquareSearchProperty (x : JBSquareSearch) : Prop := by
  let n := x
  exact Nat.MinSqFacProp n (Nat.minSqFac n)
/-- a search value and a candidate above its square root -/
abbrev JBSquareCutoff : Type _ := Σ n : ℕ, {k : ℕ // n < k*k}
noncomputable abbrev JBSquareCutoffProperty (x : JBSquareCutoff) : Prop := by
  rcases x with ⟨n,k,h⟩
  exact Nat.minSqFacAux n k = none
/-- a decidable predicate with infinitely many solutions and an index -/
abbrev JBInfiniteEnumeration : Type _ := Σ p : ℕ → Prop, Σ _d : DecidablePred p, {_i : ℕ // (Set.ofPred p).Infinite}
noncomputable abbrev JBInfiniteEnumerationProperty (x : JBInfiniteEnumeration) : Prop := by
  rcases x with ⟨p,d,i,h⟩
  exact (Nat.giCountNth h).choice (Nat.nth p i) (congrArg (Nat.nth p) ((Nat.giCountNth h).l_u_eq i)).le = i
/-- a natural base greater than one and an integer exponent -/
abbrev JBPositiveLogBase : Type _ := {b : ℕ // 1 < b} × ℤ
noncomputable abbrev JBPositiveLogBaseProperty (x : JBPositiveLogBase) : Prop := by
  rcases x with ⟨⟨b,h⟩,z⟩
  exact let a := Int.zpowLogGi ℝ h; let c := Int.clogZPowGi ℝ h; let p : ℤ → Set.Ioi (0 : ℝ) := fun i => ⟨(b : ℝ) ^ i, zpow_pos (show (0:ℝ) < (b:ℝ) by exact_mod_cast Nat.zero_lt_one.trans h) i⟩; a.choice (p z) (congrArg p (a.leftInverse_u_l z)).ge = z ∧ c.choice (p z) (congrArg p (c.l_u_eq z)).le = z
/-- a nonnegative rational number -/
abbrev JBNonnegRationalChoice : Type _ := NNRat
noncomputable abbrev JBNonnegRationalChoiceProperty (x : JBNonnegRationalChoice) : Prop := by
  let q := x
  exact NNRat.gi.choice (q : ℚ) (congrArg (fun r : NNRat => (r : ℚ)) (NNRat.gi.l_u_eq q)).le = q
abbrev JBQuotientLiftBase : Type := Setoid ℕ

/-- an integer-valued function constant on each equivalence class -/
abbrev JBQuotientLiftSource : Type _ := Σ z : JBQuotientLiftBase, {f : ℕ → ℤ // z ≤ Setoid.ker f}
/-- the induced function on the quotient -/
abbrev JBQuotientLiftTarget : Type _ := Σ z : JBQuotientLiftBase, (Quotient z → ℤ)
noncomputable abbrev JBQuotientLiftEquiv : JBQuotientLiftSource ≃ JBQuotientLiftTarget := Equiv.sigmaCongrRight fun z => Setoid.liftEquiv z
noncomputable abbrev JBQuotientLiftForward (x : JBQuotientLiftSource) : JBQuotientLiftTarget := JBQuotientLiftEquiv x
noncomputable abbrev JBQuotientLiftBackward (x : JBQuotientLiftTarget) : JBQuotientLiftSource := JBQuotientLiftEquiv.symm x
abbrev JBQuotientComapBase : Type := (ℕ → ℤ) × Setoid ℤ

/-- a quotient by the pulled-back relation -/
abbrev JBQuotientComapSource : Type _ := Σ z : JBQuotientComapBase, Quotient (Setoid.comap z.1 z.2)
/-- a class attained by the original map -/
abbrev JBQuotientComapTarget : Type _ := Σ z : JBQuotientComapBase, ↥(Set.range (@Quotient.mk'' _ z.2 ∘ z.1))
noncomputable abbrev JBQuotientComapEquiv : JBQuotientComapSource ≃ JBQuotientComapTarget := Equiv.sigmaCongrRight fun z => Setoid.comapQuotientEquiv z.1 z.2
noncomputable abbrev JBQuotientComapForward (x : JBQuotientComapSource) : JBQuotientComapTarget := JBQuotientComapEquiv x
noncomputable abbrev JBQuotientComapBackward (x : JBQuotientComapTarget) : JBQuotientComapSource := JBQuotientComapEquiv.symm x
abbrev JBQuotientRelationBase : Type := Setoid ℕ

/-- a relation containing the given equivalence relation -/
abbrev JBQuotientRelationSource : Type _ := Σ z : JBQuotientRelationBase, {s : Setoid ℕ // z ≤ s}
/-- the corresponding equivalence relation on its quotient -/
abbrev JBQuotientRelationTarget : Type _ := Σ z : JBQuotientRelationBase, Setoid (Quotient z)
noncomputable abbrev JBQuotientRelationEquiv : JBQuotientRelationSource ≃ JBQuotientRelationTarget := Equiv.sigmaCongrRight fun z => (Setoid.correspondence z).toEquiv
noncomputable abbrev JBQuotientRelationForward (x : JBQuotientRelationSource) : JBQuotientRelationTarget := JBQuotientRelationEquiv x
noncomputable abbrev JBQuotientRelationBackward (x : JBQuotientRelationTarget) : JBQuotientRelationSource := JBQuotientRelationEquiv.symm x
abbrev JBQuotientTwiceBase : Type := Σ r : Setoid ℕ, {s : Setoid ℕ // r ≤ s}

/-- an element after quotienting twice -/
abbrev JBQuotientTwiceSource : Type _ := Σ z : JBQuotientTwiceBase, Quotient (Setoid.ker (Quot.mapRight z.2.property))
/-- an element of the quotient by the coarser relation -/
abbrev JBQuotientTwiceTarget : Type _ := Σ z : JBQuotientTwiceBase, Quotient z.2.val
noncomputable abbrev JBQuotientTwiceEquiv : JBQuotientTwiceSource ≃ JBQuotientTwiceTarget := Equiv.sigmaCongrRight fun z => Setoid.quotientQuotientEquivQuotient z.1 z.2.val z.2.property
noncomputable abbrev JBQuotientTwiceForward (x : JBQuotientTwiceSource) : JBQuotientTwiceTarget := JBQuotientTwiceEquiv x
noncomputable abbrev JBQuotientTwiceBackward (x : JBQuotientTwiceTarget) : JBQuotientTwiceSource := JBQuotientTwiceEquiv.symm x
/-- a countable subset of the real line -/
abbrev JBCountableExhaustion : Type _ := {s : Set ℝ // s.Countable}
noncomputable abbrev JBCountableExhaustionProperty (x : JBCountableExhaustion) : Prop := by
  rcases x with ⟨s,h⟩
  exact (⋃ n, h.finiteExhaustion n) = s
/-- a set of natural numbers -/
abbrev JBPowersetUnionChoice : Type _ := Set ℕ
noncomputable abbrev JBPowersetUnionChoiceProperty (x : JBPowersetUnionChoice) : Prop := by
  let s := x
  exact Set.sUnionPowersetGI.choice (Set.powerset s) (congrArg Set.powerset (Set.sUnionPowersetGI.l_u_eq s)).le = s
/-- an equivalence relation on the naturals -/
abbrev JBSetoidClosure : Type _ := Setoid ℕ
noncomputable abbrev JBSetoidClosureProperty (x : JBSetoidClosure) : Prop := by
  let r := x
  exact Setoid.gi.choice r.r (congrArg (fun s : Setoid ℕ => s.r) (Setoid.gi.l_u_eq r)).le = r
/-- a predicate, matching head and arbitrary tail -/
abbrev JBExtractionHead : Type _ := Σ p : ℕ → Prop, Σ _d : DecidablePred p, {x : ℕ // p x} × List ℕ
noncomputable abbrev JBExtractionHeadProperty (x : JBExtractionHead) : Prop := by
  rcases x with ⟨p,d,⟨x,h⟩,l⟩
  exact List.extractp p (x::l) = (some x,l)
/-- a natural key and a list of dependently typed values -/
abbrev JBKeyedExtraction : Type _ := ℕ × List (Σ n : ℕ, Fin n)
noncomputable abbrev JBKeyedExtractionProperty (x : JBKeyedExtraction) : Prop := by
  rcases x with ⟨k,l⟩
  exact List.kextract k l = (List.dlookup k l, List.kerase k l)
/-- the unique entry of a singleton list -/
abbrev JBNonemptyTraversal : Type _ := ℕ
noncomputable abbrev JBNonemptyTraversalProperty (x : JBNonemptyTraversal) : Prop := by
  exact List.recOnNeNil (motive := fun _ _ => ℕ) [x] (by simp) id (fun a _ _ b => a+b) = x ∧ List.recNeNil (motive := fun _ _ => ℕ) id (fun a _ _ b => a+b) [x] (by simp) = x
abbrev JBOptionFinsuppSplitBase : Type 1 := Type

/-- a finitely supported integer family on an enlarged type -/
abbrev JBOptionFinsuppSplitSource : Type _ := Σ z : JBOptionFinsuppSplitBase, Finsupp (Option z) ℤ
/-- the extra value and the remaining family -/
abbrev JBOptionFinsuppSplitTarget : Type _ := Σ z : JBOptionFinsuppSplitBase, ℤ × Finsupp z ℤ
noncomputable abbrev JBOptionFinsuppSplitEquiv : JBOptionFinsuppSplitSource ≃ JBOptionFinsuppSplitTarget := Equiv.sigmaCongrRight fun z => Finsupp.optionEquiv (α := z)
noncomputable abbrev JBOptionFinsuppSplitForward (x : JBOptionFinsuppSplitSource) : JBOptionFinsuppSplitTarget := JBOptionFinsuppSplitEquiv x
noncomputable abbrev JBOptionFinsuppSplitBackward (x : JBOptionFinsuppSplitTarget) : JBOptionFinsuppSplitSource := JBOptionFinsuppSplitEquiv.symm x
abbrev JBSymOneEntryBase : Type 1 := Type

/-- one letter of the given alphabet -/
abbrev JBSymOneEntrySource : Type _ := Σ z : JBSymOneEntryBase, z
/-- the corresponding unordered singleton -/
abbrev JBSymOneEntryTarget : Type _ := Σ z : JBSymOneEntryBase, Sym z 1
noncomputable abbrev JBSymOneEntryEquiv : JBSymOneEntrySource ≃ JBSymOneEntryTarget := Equiv.sigmaCongrRight fun z => Sym.oneEquiv (α := z)
noncomputable abbrev JBSymOneEntryForward (x : JBSymOneEntrySource) : JBSymOneEntryTarget := JBSymOneEntryEquiv x
noncomputable abbrev JBSymOneEntryBackward (x : JBSymOneEntryTarget) : JBSymOneEntrySource := JBSymOneEntryEquiv.symm x
abbrev JBCurriedArityBase : Type := ℕ

/-- a natural-valued operation on tuples -/
abbrev JBCurriedAritySource : Type _ := Σ z : JBCurriedArityBase, ((Fin z → ℕ) → ℕ)
/-- the same operation in curried form -/
abbrev JBCurriedArityTarget : Type _ := Σ z : JBCurriedArityBase, Function.OfArity ℕ ℕ z
noncomputable abbrev JBCurriedArityEquiv : JBCurriedAritySource ≃ JBCurriedArityTarget := Equiv.sigmaCongrRight fun z => Function.OfArity.curryEquiv z
noncomputable abbrev JBCurriedArityForward (x : JBCurriedAritySource) : JBCurriedArityTarget := JBCurriedArityEquiv x
noncomputable abbrev JBCurriedArityBackward (x : JBCurriedArityTarget) : JBCurriedAritySource := JBCurriedArityEquiv.symm x
abbrev JBCurriedFamilyBase : Type 1 := Σ n : ℕ, Fin n → Type

/-- an operation with a family of argument types -/
abbrev JBCurriedFamilySource : Type _ := Σ z : JBCurriedFamilyBase, (((i : Fin z.1) → z.2 i) → ℕ)
/-- its curried form -/
abbrev JBCurriedFamilyTarget : Type _ := Σ z : JBCurriedFamilyBase, Function.FromTypes z.2 ℕ
noncomputable abbrev JBCurriedFamilyEquiv : JBCurriedFamilySource ≃ JBCurriedFamilyTarget := Equiv.sigmaCongrRight fun z => Function.FromTypes.curryEquiv z.2
noncomputable abbrev JBCurriedFamilyForward (x : JBCurriedFamilySource) : JBCurriedFamilyTarget := JBCurriedFamilyEquiv x
noncomputable abbrev JBCurriedFamilyBackward (x : JBCurriedFamilyTarget) : JBCurriedFamilySource := JBCurriedFamilyEquiv.symm x
abbrev JBQuotientClassSetBase : Type := Setoid ℕ

/-- a quotient by an equivalence relation -/
abbrev JBQuotientClassSetSource : Type _ := Σ z : JBQuotientClassSetBase, Quotient z
/-- one of its blocks as a subset -/
abbrev JBQuotientClassSetTarget : Type _ := Σ z : JBQuotientClassSetBase, ↥(Setoid.classes z)
noncomputable abbrev JBQuotientClassSetEquiv : JBQuotientClassSetSource ≃ JBQuotientClassSetTarget := Equiv.sigmaCongrRight fun z => Setoid.quotientEquivClasses z
noncomputable abbrev JBQuotientClassSetForward (x : JBQuotientClassSetSource) : JBQuotientClassSetTarget := JBQuotientClassSetEquiv x
noncomputable abbrev JBQuotientClassSetBackward (x : JBQuotientClassSetTarget) : JBQuotientClassSetSource := JBQuotientClassSetEquiv.symm x
/-- a polynomial functor, coalgebra and state -/
abbrev JBPolyCoalgebra : Type _ := Σ F : PFunctor.{0,0}, (ℕ → F ℕ) × ℕ
noncomputable abbrev JBPolyCoalgebraProperty (x : JBPolyCoalgebra) : Prop := by
  rcases x with ⟨F,f,n⟩
  exact PFunctor.M.dest (PFunctor.M.corec f n) = F.map (PFunctor.M.corec f) (f n)
/-- two trees related by a bisimulation -/
abbrev JBPolyBisimulation : Type _ := Σ F : PFunctor.{0,0}, Σ r : PFunctor.M F → PFunctor.M F → Prop, {x : PFunctor.M F × PFunctor.M F // PFunctor.M.IsBisimulation r ∧ r x.1 x.2}
noncomputable abbrev JBPolyBisimulationProperty (x : JBPolyBisimulation) : Prop := by
  rcases x with ⟨F,r,⟨x,y⟩,h,e⟩
  exact x = y
/-- an element of a composed polynomial functor -/
abbrev JBPolyComposite : Type _ := Σ P Q : PFunctor.{0,0}, PFunctor.comp P Q ℕ
noncomputable abbrev JBPolyCompositeProperty (x : JBPolyComposite) : Prop := by
  rcases x with ⟨P,Q,x⟩
  exact PFunctor.comp.mk P Q (PFunctor.comp.get P Q x) = x
/-- an element of a multivariate polynomial composite -/
abbrev JBMultiPolyComposite : Type _ := Σ n m : ℕ, Σ P : MvPFunctor.{0} n, Σ Q : Fin2 n → MvPFunctor.{0} m, MvPFunctor.comp P Q (fun _ => ℕ)
noncomputable abbrev JBMultiPolyCompositeProperty (x : JBMultiPolyComposite) : Prop := by
  rcases x with ⟨n,m,P,Q,x⟩
  exact MvPFunctor.comp.mk (MvPFunctor.comp.get x) = x
/-- an input and a recursion rule on strictly smaller collections -/
abbrev JBFinsetRec : Type _ := Finset ℕ × (∀ s : Finset ℕ, (∀ t : Finset ℕ, t ⊂ s → ℕ) → ℕ)
noncomputable abbrev JBFinsetRecProperty (x : JBFinsetRec) : Prop := by
  rcases x with ⟨s,h⟩
  exact Finset.strongInductionOn (p := fun _ => ℕ) s h = h s (fun t _ => Finset.strongInduction (p := fun _ => ℕ) h t)
/-- a size bound, an input and a rule using strictly larger collections within the bound -/
abbrev JBFinsetReverseRec : Type _ := Σ n : ℕ, Finset ℕ × (∀ s : Finset ℕ, (∀ {t : Finset ℕ}, t.card ≤ n → s ⊂ t → ℕ) → s.card ≤ n → ℕ)
noncomputable abbrev JBFinsetReverseRecProperty (x : JBFinsetReverseRec) : Prop := by
  rcases x with ⟨n,s,h⟩
  exact Finset.strongDownwardInductionOn (p := fun _ => ℕ) (n := n) s h = h s (fun {t} ht _ => Finset.strongDownwardInduction (p := fun _ => ℕ) (n := n) h t ht)
/-- an input and a recursion rule on strictly smaller collections -/
abbrev JBMultisetRec : Type _ := Multiset ℕ × (∀ s : Multiset ℕ, (∀ t : Multiset ℕ, t < s → ℕ) → ℕ)
noncomputable abbrev JBMultisetRecProperty (x : JBMultisetRec) : Prop := by
  rcases x with ⟨s,h⟩
  exact Multiset.strongInductionOn (p := fun _ => ℕ) s h = h s (fun t _ => Multiset.strongInductionOn (p := fun _ => ℕ) t h)
/-- a size bound, an input and a rule using strictly larger collections within the bound -/
abbrev JBMultisetReverseRec : Type _ := Σ n : ℕ, Multiset ℕ × (∀ s : Multiset ℕ, (∀ {t : Multiset ℕ}, t.card ≤ n → s < t → ℕ) → s.card ≤ n → ℕ)
noncomputable abbrev JBMultisetReverseRecProperty (x : JBMultisetReverseRec) : Prop := by
  rcases x with ⟨n,s,h⟩
  exact Multiset.strongDownwardInductionOn (p := fun _ => ℕ) (n := n) s h = h s (fun {t} ht _ => Multiset.strongDownwardInduction (p := fun _ => ℕ) (n := n) h t ht)
/-- two indices and a rule using strictly smaller pairs -/
abbrev JBStrongSubRecursion : Type _ := ℕ × ℕ × (∀ m n : ℕ, (∀ x y : ℕ, x < m → y < n → ℕ) → ℕ)
noncomputable abbrev JBStrongSubRecursionProperty (x : JBStrongSubRecursion) : Prop := by
  rcases x with ⟨m,n,f⟩
  exact Nat.strongSubRecursion (P := fun _ _ => ℕ) f m n = f m n (fun x y _ _ => Nat.strongSubRecursion (P := fun _ _ => ℕ) f x y)
/-- a positive integer and recursion rule -/
abbrev JBPositiveStrong : Type _ := PNat × (∀ n : PNat, (∀ k : PNat, k < n → ℕ) → ℕ)
noncomputable abbrev JBPositiveStrongProperty (x : JBPositiveStrong) : Prop := by
  rcases x with ⟨n,f⟩
  exact PNat.strongInductionOn (p := fun _ => ℕ) n f = f n (fun k _ => PNat.strongInductionOn (p := fun _ => ℕ) k f)
/-- an index in the initial window of a recurrence -/
abbrev JBWindowSeed : Type _ := Σ k : ℕ, Fin k
noncomputable abbrev JBWindowSeedProperty (x : JBWindowSeed) : Prop := by
  rcases x with ⟨k,i,h⟩
  exact Nat.stepInduction (motive := fun _ => ℕ) k (fun j _ => j) (fun n _ => n+k) i = i
/-- two representatives modulo equality -/
abbrev JBBinaryQuotient : Type _ := ℕ × ℕ
noncomputable abbrev JBBinaryQuotientProperty (x : JBBinaryQuotient) : Prop := by
  rcases x with ⟨a,b⟩
  exact let x := Quot.mk Eq a; let y := Quot.mk Eq b; Quot.lift₂ (r := Eq) (s := Eq) Nat.add (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl) x y = a+b ∧ Quot.liftOn₂ x y Nat.add (fun _ _ _ h => by cases h; rfl) (fun _ _ _ h => by cases h; rfl) = a+b
/-- an invariant finitely supported integer function and a representative -/
abbrev JBSparseQuotient : Type _ := Σ r : ℕ → ℕ → Prop, {f : Finsupp ℕ ℤ // ∀ a b, r a b → f a = f b} × ℕ
noncomputable abbrev JBSparseQuotientProperty (x : JBSparseQuotient) : Prop := by
  rcases x with ⟨r,⟨f,h⟩,a⟩
  exact Quot.liftFinsupp f h (Quot.mk r a) = f a
/-- a finite index list, equivalence relations and chosen representatives -/
abbrev JBListQuotient : Type _ := Σ l : List ℕ, (ℕ → Setoid ℕ) × (∀ i ∈ l, ℕ)
noncomputable abbrev JBListQuotientProperty (x : JBListQuotient) : Prop := by
  rcases x with ⟨l,s,f⟩
  exact Quotient.listChoice (S := s) (l := l) (fun i h => Quotient.mk (s i) (f i h)) = Quotient.mk _ f
/-- two natural representatives modulo equality -/
abbrev JBHeterogeneousQuotient : Type _ := ℕ × ℕ
noncomputable abbrev JBHeterogeneousQuotientProperty (x : JBHeterogeneousQuotient) : Prop := by
  rcases x with ⟨a,b⟩
  exact Quot.hrecOn₂ (φ := fun _ _ => ℕ) (Quot.mk Eq a) (Quot.mk Eq b) Nat.add (fun h => by cases h; rfl) (fun h => by cases h; rfl) = a + b
/-- two quotient classes and a singleton valued operation -/
abbrev JBSubsingletonQuotient : Type _ := Σ r : ℕ → ℕ → Prop, Quot r × Quot r × (ℕ → ℕ → PUnit.{1})
noncomputable abbrev JBSubsingletonQuotientProperty (x : JBSubsingletonQuotient) : Prop := by
  rcases x with ⟨r,x,y,f⟩
  exact Quot.recOnSubsingleton₂ (φ := fun _ _ => PUnit.{1}) x y f = PUnit.unit
/-- a value at the first positive integer -/
abbrev JBPositiveBaseValue : Type _ := ℕ
noncomputable abbrev JBPositiveBaseValueProperty (x : JBPositiveBaseValue) : Prop := by
  let a := x
  exact PNat.caseStrongInductionOn (p := fun _ => ℕ) 1 a (fun n _ => n.val+1) = a
/-- an upper index and initial value -/
abbrev JBDescendingBound : Type _ := ℕ × ℕ
noncomputable abbrev JBDescendingBoundProperty (x : JBDescendingBound) : Prop := by
  rcases x with ⟨n,a⟩
  exact Nat.decreasingInduction' (P := fun _ => ℕ) (fun _ _ _ x => x+1) (Nat.le_refl n) a = a
/-- a reindexing map and a point of the pulled back trivial bundle -/
abbrev JBTrivialBundlePoint : Type _ := Σ f : ℕ → ℤ, Bundle.TotalSpace ℚ (Bundle.Pullback f (Bundle.Trivial ℤ ℚ))
noncomputable abbrev JBTrivialBundlePointProperty (x : JBTrivialBundlePoint) : Prop := by
  rcases x with ⟨f,x⟩
  exact let p := Bundle.pullbackTotalSpaceEmbedding (F := ℚ) (E := Bundle.Trivial ℤ ℚ) f x; p.1 = x.proj ∧ p.2.proj = f x.proj ∧ Bundle.TotalSpace.trivialSnd ℤ ℚ p.2 = x.2
/-- an additive transformation and two integer matrices -/
abbrev JBDMatrixAddition : Type _ := (ℤ →+ ℤ) × DMatrix ℕ ℕ (fun _ _ => ℤ) × DMatrix ℕ ℕ (fun _ _ => ℤ)
noncomputable abbrev JBDMatrixAdditionProperty (x : JBDMatrixAddition) : Prop := by
  rcases x with ⟨f,a,b⟩
  exact let m := AddMonoidHom.mapDMatrix (α := fun (_ _ : ℕ) => ℤ) (β := fun _ _ => ℤ) (fun {_ _} => f); m (a+b) = m a + m b
/-- a vector tail, head and partial map -/
abbrev JBVectorFailure : Type _ := Σ n : ℕ, List.Vector ℕ n × ℕ × (ℕ → Option ℕ)
noncomputable abbrev JBVectorFailureProperty (x : JBVectorFailure) : Prop := by
  rcases x with ⟨n,t,a,f⟩
  exact f a = none → List.Vector.mmap f (List.Vector.cons a t) = none
/-- an optional argument and a partial function -/
abbrev JBOptionalArgument : Type _ := Option ℕ × (ℕ → Option ℕ)
noncomputable abbrev JBOptionalArgumentProperty (x : JBOptionalArgument) : Prop := by
  rcases x with ⟨a,f⟩
  exact Option.traverse f a = none ↔ ∃ x, a = some x ∧ f x = none
/-- a nonnegative extended real -/
abbrev JBNonnegExtendedCase : Type _ := ENNReal
noncomputable abbrev JBNonnegExtendedCaseProperty (x : JBNonnegExtendedCase) : Prop := by
  let a := x
  exact EReal.recENNReal (motive := fun _ => ENNReal) id (fun x _ => x) a = a
/-- two dimension lists and a valid index for their concatenation -/
abbrev JBHolorSplit : Type _ := Σ a b : List ℕ, HolorIndex (a ++ b)
noncomputable abbrev JBHolorSplitProperty (x : JBHolorSplit) : Prop := by
  rcases x with ⟨a,b,t⟩
  exact (HolorIndex.take (ds₁ := a) (ds₂ := b) t).val ++ (HolorIndex.drop (ds₁ := a) (ds₂ := b) t).val = t.val
/-- two natural numbers in separate summands -/
abbrev JBOrdinalSumPair : Type _ := ℕ × ℕ
noncomputable abbrev JBOrdinalSumPairProperty (x : JBOrdinalSumPair) : Prop := by
  rcases x with ⟨m,n⟩
  exact Sum.Lex.inlLatticeHom (β := ℕ) m < Sum.Lex.inrLatticeHom (α := ℕ) n
/-- a root value, two subtrees and a fallback -/
abbrev JBBinaryRoot : Type _ := ℕ × BinaryTree ℕ × BinaryTree ℕ × ℕ
noncomputable abbrev JBBinaryRootProperty (x : JBBinaryRoot) : Prop := by
  rcases x with ⟨a,l,r,d⟩
  exact BinaryTree.indexOf (· < ·) a (.node a l r) = some PosNum.one ∧ BinaryTree.getOrElse PosNum.one (.node a l r) d = a
section CovariantRepresentableColimits
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCvRepQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X : Cᵒᵖ, Cocone (coyoneda.obj X)
open Classical in
noncomputable abbrev JFCvRepQCanonicalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvRepQInputOf C) : Prop := S.2 = Coyoneda.colimitCocone S.1
open Classical in
noncomputable abbrev JFCvRepQUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvRepQInputOf C) : Prop := Nonempty (IsColimit S.2)
end CovariantRepresentableColimits
end Leanify.Types
