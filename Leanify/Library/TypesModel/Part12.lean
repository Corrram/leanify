import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section MonObjectIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonObIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : C
  [x : MonObj X]
  [y : MonObj Y]
  e : X ≅ Y
  [h : IsMonHom e.hom]
abbrev JFMonObIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonObIsoCpQData C
open Classical in
noncomputable abbrev JFMonObIsoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonObIsoCpQInputOf C) : S.X ⟶ S.Y := letI := S.m; letI := S.x; letI := S.y; letI := S.h; (Mon.mkIso' S.e).hom.hom
open Classical in
noncomputable abbrev JFMonObIsoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonObIsoCpQInputOf C) : S.X ⟶ S.Y := S.e.hom
end MonObjectIsoComponents
section AddMonObjectIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAddMonObIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : C
  [x : AddMonObj X]
  [y : AddMonObj Y]
  e : X ≅ Y
  [h : IsAddMonHom e.hom]
abbrev JFAddMonObIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAddMonObIsoCpQData C
open Classical in
noncomputable abbrev JFAddMonObIsoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAddMonObIsoCpQInputOf C) : S.X ⟶ S.Y := letI := S.m; letI := S.x; letI := S.y; letI := S.h; (AddMon.mkIso' S.e).hom.hom
open Classical in
noncomputable abbrev JFAddMonObIsoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAddMonObIsoCpQInputOf C) : S.X ⟶ S.Y := S.e.hom
end AddMonObjectIsoComponents
section OrthogonalMatrixRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrtMatRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  [h : HasFiniteBiproducts C]
  I : Type
  s : I → C
  o : HomOrthogonal s
  A : Type
  B : Type
  [a : Finite A]
  [b : Finite B]
  f : A → I
  g : B → I
  x : (⨁ fun i => s (f i)) ⟶ ⨁ fun j => s (g j)
abbrev JFOrtMatRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrtMatRecQData C
open Classical in
noncomputable abbrev JFOrtMatRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrtMatRecQInputOf C) : Prop := letI := S.z; letI := S.h; letI := S.a; letI := S.b; let e := S.o.matrixDecomposition (f := S.f) (g := S.g); e.symm (e S.x) = S.x
end OrthogonalMatrixRecovery
section WeightedLiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWtLiCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : Category.{0} J]
  W : J ⥤ Type
  F : J ⥤ C
  t : WeightedCone W F
  H : t.IsLimit
  Z : C
  p : ∀ ⦃j : J⦄ (_ : W.obj j), Z ⟶ F.obj j
  w : ∀ ⦃i j : J⦄ (x : W.obj i) (f : i ⟶ j), p x ≫ F.map f = p (W.map f x)
  i : J
  x : W.obj i
abbrev JFWtLiCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWtLiCpQData C
open Classical in
noncomputable abbrev JFWtLiCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWtLiCpQInputOf C) : letI := S.h; S.Z ⟶ S.F.obj S.i := letI := S.h; WeightedCone.IsLimit.lift S.H S.p S.w ≫ S.t.π S.x
open Classical in
noncomputable abbrev JFWtLiCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWtLiCpQInputOf C) : letI := S.h; S.Z ⟶ S.F.obj S.i := letI := S.h; S.p S.x
end WeightedLiftComponents
section MonoidalLimitCarrierValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoLiCarQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  J : Type
  [h : Category.{0} J]
  F : J ⥤ Mon C
  t : Cone (F ⋙ Mon.forget C)
  l : IsLimit t
abbrev JFMoLiCarQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoLiCarQData C
open Classical in
noncomputable abbrev JFMoLiCarQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoLiCarQInputOf C) : Prop := letI := S.h; letI := S.m; (Mon.limit S.F S.t S.l).X = S.t.pt
end MonoidalLimitCarrierValues
section LeftExtensionPostcompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftExPoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⥤ B
  G : B ⥤ A
  u : F ⊣ G
  L : C ⥤ D
  P : C ⥤ A
  E : L.LeftExtension (P ⋙ F)
  X : D
abbrev JFLeftExPoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftExPoVlQData C
open Classical in
noncomputable abbrev JFLeftExPoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftExPoVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; ((Adjunction.leftExtensionPostCompose₂RightAdjoint S.u S.P S.L).obj S.E).right.obj S.X = S.G.obj (S.E.right.obj S.X)
end LeftExtensionPostcompositionValues
section RightExtensionPostcompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightExPoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⥤ B
  G : B ⥤ A
  u : F ⊣ G
  L : C ⥤ D
  P : C ⥤ B
  E : L.RightExtension (P ⋙ G)
  X : D
abbrev JFRightExPoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightExPoVlQData C
open Classical in
noncomputable abbrev JFRightExPoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightExPoVlQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; ((Adjunction.rightExtensionPostCompose₂LeftAdjoint S.u S.P S.L).obj S.E).left.obj S.X = S.F.obj (S.E.left.obj S.X)
end RightExtensionPostcompositionValues
section MonadComparisonAdjointObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonadCompAdjQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  F : C ⥤ D
  G : D ⥤ C
  u : F ⊣ G
  [h : ∀ A : u.toMonad.Algebra, HasCoequalizer (F.map A.a) (u.counit.app (F.obj A.A))]
  X : u.toMonad.Algebra
abbrev JFMonadCompAdjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonadCompAdjQData C
open Classical in
noncomputable abbrev JFMonadCompAdjQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonadCompAdjQInputOf C) : Prop := letI := S.d; letI := S.h; (Monad.MonadicityInternal.leftAdjointComparison S.u).obj S.X = Monad.MonadicityInternal.comparisonLeftAdjointObj S.u S.X
end MonadComparisonAdjointObjects
section ComonadComparisonAdjointObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComonadCompAdjQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  F : C ⥤ D
  G : D ⥤ C
  u : F ⊣ G
  [h : ∀ A : u.toComonad.Coalgebra, HasEqualizer (G.map A.a) (u.unit.app (G.obj A.A))]
  X : u.toComonad.Coalgebra
abbrev JFComonadCompAdjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComonadCompAdjQData C
open Classical in
noncomputable abbrev JFComonadCompAdjQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonadCompAdjQInputOf C) : Prop := letI := S.d; letI := S.h; (Comonad.ComonadicityInternal.rightAdjointComparison S.u).obj S.X = Comonad.ComonadicityInternal.comparisonRightAdjointObj S.u S.X
end ComonadComparisonAdjointObjects
section GaloisAutomorphismComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaAutCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ FintypeCat.{0}
  e : Aut F
  X : C
abbrev JFGaAutCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaAutCpQData C
open Classical in
noncomputable abbrev JFGaAutCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaAutCpQInputOf C) : Prop := PreGaloisCategory.autEmbedding S.F S.e S.X = S.e.app S.X
end GaloisAutomorphismComponents
section TwistedShiftComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwShCpArQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [m : AddMonoid A]
  [h : HasShift C A]
  t : TwistShiftData C A
  X : t.Category
  Y : t.Category
  f : X ⟶ Y
  i : A
abbrev JFTwShCpArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwShCpArQData C
open Classical in
noncomputable abbrev JFTwShCpArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwShCpArQInputOf C) : letI := S.m; letI := S.h; (shiftFunctor S.t.Category S.i).obj S.X ⟶ (shiftFunctor S.t.Category S.i).obj S.Y := letI := S.m; letI := S.h; (shiftFunctor S.t.Category S.i).map S.f
open Classical in
noncomputable abbrev JFTwShCpArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwShCpArQInputOf C) : letI := S.m; letI := S.h; (shiftFunctor S.t.Category S.i).obj S.X ⟶ (shiftFunctor S.t.Category S.i).obj S.Y := letI := S.m; letI := S.h; (S.t.shiftIso S.i).hom.app S.X ≫ (shiftFunctor C S.i).map S.f ≫ (S.t.shiftIso S.i).inv.app S.Y
end TwistedShiftComparisons
section FiniteCompositionPresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiCoPreQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  n : ℕ
  F : ComposableArrows C n
  h : ∀ i : Fin n, W (F.map (homOfLE i.castSucc_le_succ))
abbrev JFFiCoPreQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiCoPreQData C
open Classical in
noncomputable abbrev JFFiCoPreQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiCoPreQInputOf C) : Prop := (MorphismProperty.TransfiniteCompositionOfShape.ofComposableArrows S.W S.F S.h).F = S.F
end FiniteCompositionPresentations
section SingletonRefinementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiRefValQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  F : PreZeroHypercover.{0} X
  f : X ⟶ Y
  i : F.I₀
abbrev JFSiRefValQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiRefValQData C
open Classical in
noncomputable abbrev JFSiRefValQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiRefValQInputOf C) : Prop := (PreZeroHypercover.pushforwardIsoBind S.f S.F).hom.h₀ S.i = 𝟙 (S.F.X S.i)
end SingletonRefinementValues
section PlusConstructionCompatibilityLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlCoCpLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  D : Type
  [d : Category.{0} D]
  E : Type
  [e : Category.{0} E]
  F : D ⥤ E
  [u : ∀ S : MulticospanShape.{0,0}, HasLimitsOfShape (WalkingMulticospan S) D]
  [v : ∀ S : MulticospanShape.{0,0}, HasLimitsOfShape (WalkingMulticospan S) E]
  [h : ∀ (X : C) (W : J.Cover X) (P : Cᵒᵖ ⥤ D), PreservesLimit (W.index P).multicospan F]
  P : Cᵒᵖ ⥤ D
  X : C
  W : J.Cover X
  i : W.Arrow
abbrev JFPlCoCpLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlCoCpLgQData C
open Classical in
noncomputable abbrev JFPlCoCpLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlCoCpLgQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.u; letI := S.v; letI := S.h; (S.J.diagramCompIso S.F S.P S.X).hom.app (op S.W) ≫ Multiequalizer.ι (S.W.index (S.P ⋙ S.F)) S.i = S.F.map (Multiequalizer.ι (S.W.index S.P) S.i)
end PlusConstructionCompatibilityLegs
section MayerVietorisConnectingComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMVConnCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [w : HasWeakSheafify J (Type)]
  [h : HasSheafify J AddCommGrpCat.{0}]
  [e : HasExt.{1} (Sheaf J AddCommGrpCat.{0})]
  M : J.MayerVietorisSquare
  F : Sheaf J AddCommGrpCat.{0}
  n : ℕ
abbrev JFMVConnCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMVConnCoQData C
open Classical in
noncomputable abbrev JFMVConnCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMVConnCoQInputOf C) : Prop := letI := S.w; letI := S.h; letI := S.e; let d := S.M.δ S.F S.n (S.n + 1) rfl; S.M.fromBiprod S.F S.n ≫ d = 0 ∧ d ≫ S.M.toBiprod S.F (S.n + 1) = 0
end MayerVietorisConnectingComposites
section LeibnizTranspositionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeibTrRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  [p : HasPullbacks A]
  [q : HasPushouts B]
  F : C ⥤ A ⥤ B
  G : Cᵒᵖ ⥤ B ⥤ A
  u : ParametrizedAdjunction F G
  X : Arrow C
  Y : Arrow A
  Z : Arrow B
  f : (F.leibnizPushout.obj X).obj Y ⟶ Z
abbrev JFLeibTrRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeibTrRecQData C
open Classical in
noncomputable abbrev JFLeibTrRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeibTrRecQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.p; letI := S.q; let e := (Functor.LeibnizAdjunction.adj S.F S.G S.u S.X).homEquiv S.Y S.Z; e.symm (e S.f) = S.f
end LeibnizTranspositionRecovery
section FreeTensorUnitNormalization
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFFrTenUnNoQData (C : Type) where
  X : FreeMonoidalCategory.NormalMonoidalObject C
abbrev JFFrTenUnNoQInputOf (C : Type) := JFFrTenUnNoQData C
open Classical in
noncomputable abbrev JFFrTenUnNoQLawOf {C : Type} (S : JFFrTenUnNoQInputOf C) : Prop := FreeMonoidalCategory.normalizeIsoApp' C (𝟙_ (FreeMonoidalCategory C)) S.X = ρ_ (FreeMonoidalCategory.inclusionObj S.X)
end FreeTensorUnitNormalization
section MonoidalEndArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoEndArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFMoEndArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoEndArVlQData C
open Classical in
noncomputable abbrev JFMoEndArVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoEndArVlQInputOf C) : S.X ⟶ S.Y := letI := S.m; let e := MonoidalSingleObj.endMonoidalStarFunctorEquivalence C; e.functor.map (e.inverse.map S.f)
open Classical in
noncomputable abbrev JFMoEndArVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoEndArVlQInputOf C) : S.X ⟶ S.Y := S.f
end MonoidalEndArrowValues
section ExactSerreRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExSeReVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  P : ObjectProperty C
  [p : P.IsSerreClass]
  D : Type
  [d : Category.{0} D]
  [h : Preadditive D]
  L : C ⥤ D
  [l : L.IsLocalization P.isoModSerre]
  [m : L.Additive]
  E : Type
  [e : Category.{0} E]
  [b : Abelian E]
  G : D ⥤ₑ E
abbrev JFExSeReVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExSeReVlQData C
open Classical in
noncomputable abbrev JFExSeReVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExSeReVlQInputOf C) : Prop := letI := S.a; letI := S.p; letI := S.d; letI := S.h; letI := S.l; letI := S.m; letI := S.e; letI := S.b; ((ObjectProperty.SerreClassLocalization.whiskeringLeft S.L S.P S.E).obj S.G).obj = S.L ⋙ S.G.obj
end ExactSerreRestrictionValues
section MonoidalLocalizationUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoLoUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Category.{0} D]
  [n : MonoidalCategory D]
  E : Type
  [e : Category.{0} E]
  [p : MonoidalCategory E]
  L : C ⥤ D
  W : MorphismProperty C
  [l : L.IsLocalization W]
  [u : L.Monoidal]
  F : D ⥤ E
  G : C ⥤ E
  [g : G.Monoidal]
  [w : W.ContainsIdentities]
  [h : Localization.Lifting L W G F]
abbrev JFMoLoUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoLoUnVlQData C
open Classical in
noncomputable abbrev JFMoLoUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoLoUnVlQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.n; letI := S.e; letI := S.p; letI := S.l; letI := S.u; letI := S.g; letI := S.w; letI := S.h; (Localization.Monoidal.functorCoreMonoidalOfComp S.L S.W S.F S.G).εIso = Functor.Monoidal.εIso S.G ≪≫ (Localization.Lifting.iso S.L S.W S.G S.F).symm.app _ ≪≫ S.F.mapIso (Functor.Monoidal.εIso S.L).symm
end MonoidalLocalizationUnitValues
section JoinEdgeInductionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJnEdIndQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  A : Type
  l : ∀ X Y : C, (X ⟶ Y) → A
  r : ∀ X Y : D, (X ⟶ Y) → A
  e : C → D → A
  X : C
  Y : D
abbrev JFJnEdIndQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJnEdIndQData C
open Classical in
noncomputable abbrev JFJnEdIndQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnEdIndQInputOf C) : Prop := letI := S.h; Join.homInduction (C := C) (D := S.D) (P := fun {_ _} _ => S.A) S.l S.r S.e (Join.edge S.X S.Y) = S.e S.X S.Y
end JoinEdgeInductionValues
section FreydMitchellMapFaithfulness
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrMiMapQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
abbrev JFFrMiMapQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrMiMapQData C
open Classical in
noncomputable abbrev JFFrMiMapQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrMiMapQInputOf C) : Prop := letI := S.a; S.f = S.g ↔ (Abelian.FreydMitchell.functor C).map S.f = (Abelian.FreydMitchell.functor C).map S.g
end FreydMitchellMapFaithfulness
section AbelianPointwiseComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbPtCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  [a : Abelian D]
  F : C ⥤ D
  G : C ⥤ D
  f : F ⟶ G
  X : C
abbrev JFAbPtCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbPtCmpQData C
open Classical in
noncomputable abbrev JFAbPtCmpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbPtCmpQInputOf C) : Prop := letI := S.d; letI := S.a; (Abelian.coimageImageComparison S.f).app S.X = (Abelian.FunctorCategory.coimageObjIso S.f S.X).hom ≫ Abelian.coimageImageComparison (S.f.app S.X) ≫ (Abelian.FunctorCategory.imageObjIso S.f S.X).inv
end AbelianPointwiseComparison
section ActionArrowLabels
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcArLblQData (C : Type) where
  G : Type
  [g : Group G]
  [a : MulAction G C]
  X : C
  y : G
abbrev JFAcArLblQInputOf (C : Type) := JFAcArLblQData C
open Classical in
noncomputable abbrev JFAcArLblQLawOf {C : Type} (S : JFAcArLblQInputOf C) : Prop := letI := S.g; letI := S.a; (ActionCategory.homOfPair S.X S.y).hom = S.y
end ActionArrowLabels
section AdditiveForgetfulTransformations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAddFtTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  D : Type
  [d : Category.{0} D]
  [q : Preadditive D]
  F : AdditiveFunctor C D
  G : AdditiveFunctor C D
  x : F ⟶ G
abbrev JFAddFtTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAddFtTrQData C
open Classical in
noncomputable abbrev JFAddFtTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAddFtTrQInputOf C) : Prop := letI := S.p; letI := S.d; letI := S.q; (AdditiveFunctor.forget C S.D).map S.x = S.x.hom
end AdditiveForgetfulTransformations
section AdjunctionLeftTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdjLeftTraQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  G : D ⥤ C
  H : C ⥤ D
  a : F ⊣ G
  e : F ≅ H
  X : C
  Y : D
  f : H.obj X ⟶ Y
abbrev JFAdjLeftTraQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdjLeftTraQData C
open Classical in
noncomputable abbrev JFAdjLeftTraQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdjLeftTraQInputOf C) : letI := S.h; S.X ⟶ S.G.obj S.Y := letI := S.h; (S.a.ofNatIsoLeft S.e).homEquiv S.X S.Y S.f
open Classical in
noncomputable abbrev JFAdjLeftTraQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdjLeftTraQInputOf C) : letI := S.h; S.X ⟶ S.G.obj S.Y := letI := S.h; S.a.homEquiv S.X S.Y (S.e.hom.app S.X ≫ S.f)
end AdjunctionLeftTransportValues
section AdjunctionRightTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdjRightTraQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  G : D ⥤ C
  H : D ⥤ C
  a : F ⊣ G
  e : G ≅ H
  X : C
  Y : D
  f : F.obj X ⟶ Y
abbrev JFAdjRightTraQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdjRightTraQData C
open Classical in
noncomputable abbrev JFAdjRightTraQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdjRightTraQInputOf C) : letI := S.h; S.X ⟶ S.H.obj S.Y := letI := S.h; (S.a.ofNatIsoRight S.e).homEquiv S.X S.Y S.f
open Classical in
noncomputable abbrev JFAdjRightTraQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdjRightTraQInputOf C) : letI := S.h; S.X ⟶ S.H.obj S.Y := letI := S.h; S.a.homEquiv S.X S.Y S.f ≫ S.e.hom.app S.Y
end AdjunctionRightTransportValues
section SmallCategoryLiftRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmCaLiRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSmCaLiRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmCaLiRecQData C
open Classical in
noncomputable abbrev JFSmCaLiRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmCaLiRecQInputOf C) : S.X ⟶ S.Y := let e : C ≌ AsSmall.{0} C := AsSmall.equiv (C := C); e.inverse.map (e.functor.map S.f)
open Classical in
noncomputable abbrev JFSmCaLiRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmCaLiRecQInputOf C) : S.X ⟶ S.Y := S.f
end SmallCategoryLiftRecovery
section BasedIdentityArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaIdArQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : BasedCategory.{0,0} C
  X : D.obj
  Y : D.obj
  f : X ⟶ Y
abbrev JFBaIdArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaIdArQData C
open Classical in
noncomputable abbrev JFBaIdArQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaIdArQInputOf C) : Prop := (BasedFunctor.id S.D).toFunctor.map S.f = S.f
end BasedIdentityArrowValues
section BicategoricalConjugateRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCoRecQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  u : X ⟶ Y
  v : Y ⟶ X
  a : Bicategory.Adjunction f g
  b : Bicategory.Adjunction u v
  e : u ≅ f
abbrev JFBiCoRecQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiCoRecQData C
open Classical in
noncomputable abbrev JFBiCoRecQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiCoRecQInputOf C) : Prop := let x := Bicategory.conjugateIsoEquiv S.a S.b; x.symm (x S.e) = S.e
end BicategoricalConjugateRecovery
section InducedBicategoryArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInBiArRecQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  F : D → C
  X : Bicategory.InducedBicategory C F
  Y : Bicategory.InducedBicategory C F
  f : F X ⟶ F Y
abbrev JFInBiArRecQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFInBiArRecQData C
open Classical in
noncomputable abbrev JFInBiArRecQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFInBiArRecQInputOf C) : Prop := (Bicategory.InducedBicategory.mkHom (X := S.X) (Y := S.Y) S.f).hom = S.f
end InducedBicategoryArrowRecovery
section CategoryArrowFunctorRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaArFnReQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
abbrev JFCaArFnReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaArFnReQData C
open Classical in
noncomputable abbrev JFCaArFnReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaArFnReQInputOf C) : Prop := letI := S.h; let e := Cat.Hom.equivFunctor (Cat.of C) (Cat.of S.D); e (e.symm S.F) = S.F
end CategoryArrowFunctorRecovery
section AlgebraCompositeTransportComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlgebraCoTrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  H : C ⥤ C
  a : F ⟶ G
  b : G ⟶ H
  X : Endofunctor.Algebra H
abbrev JFAlgebraCoTrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlgebraCoTrCpQData C
open Classical in
noncomputable abbrev JFAlgebraCoTrCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraCoTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := ((Endofunctor.Algebra.functorOfNatTransComp S.a S.b).hom.app S.X).f
open Classical in
noncomputable abbrev JFAlgebraCoTrCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraCoTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := 𝟙 S.X.1
end AlgebraCompositeTransportComponents
section CoalgebraCompositeTransportComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoalgebraCoTrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  H : C ⥤ C
  a : F ⟶ G
  b : G ⟶ H
  X : Endofunctor.Coalgebra F
abbrev JFCoalgebraCoTrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoalgebraCoTrCpQData C
open Classical in
noncomputable abbrev JFCoalgebraCoTrCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraCoTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := ((Endofunctor.Coalgebra.functorOfNatTransComp S.a S.b).hom.app S.X).f
open Classical in
noncomputable abbrev JFCoalgebraCoTrCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraCoTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := 𝟙 S.X.1
end CoalgebraCompositeTransportComponents
section AlgebraIdentityTransportComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlgebraIdTrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  X : Endofunctor.Algebra F
abbrev JFAlgebraIdTrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlgebraIdTrCpQData C
open Classical in
noncomputable abbrev JFAlgebraIdTrCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraIdTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := ((Endofunctor.Algebra.functorOfNatTransId (F := S.F)).hom.app S.X).f
open Classical in
noncomputable abbrev JFAlgebraIdTrCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraIdTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := 𝟙 S.X.1
end AlgebraIdentityTransportComponents
section CoalgebraIdentityTransportComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoalgebraIdTrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  X : Endofunctor.Coalgebra F
abbrev JFCoalgebraIdTrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoalgebraIdTrCpQData C
open Classical in
noncomputable abbrev JFCoalgebraIdTrCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraIdTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := ((Endofunctor.Coalgebra.functorOfNatTransId (F := S.F)).hom.app S.X).f
open Classical in
noncomputable abbrev JFCoalgebraIdTrCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraIdTrCpQInputOf C) : S.X.1 ⟶ S.X.1 := 𝟙 S.X.1
end CoalgebraIdentityTransportComponents
section AlgebraEquivalenceMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlgebraEqMapQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  e : F ≅ G
  X : Endofunctor.Algebra F
  Y : Endofunctor.Algebra F
  f : X ⟶ Y
abbrev JFAlgebraEqMapQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlgebraEqMapQData C
open Classical in
noncomputable abbrev JFAlgebraEqMapQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraEqMapQInputOf C) : S.X.1 ⟶ S.Y.1 := ((Endofunctor.Algebra.equivOfNatIso S.e).functor.map S.f).f
open Classical in
noncomputable abbrev JFAlgebraEqMapQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlgebraEqMapQInputOf C) : S.X.1 ⟶ S.Y.1 := S.f.f
end AlgebraEquivalenceMapValues
section CoalgebraEquivalenceMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoalgebraEqMapQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  e : F ≅ G
  X : Endofunctor.Coalgebra F
  Y : Endofunctor.Coalgebra F
  f : X ⟶ Y
abbrev JFCoalgebraEqMapQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoalgebraEqMapQData C
open Classical in
noncomputable abbrev JFCoalgebraEqMapQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraEqMapQInputOf C) : S.X.1 ⟶ S.Y.1 := ((Endofunctor.Coalgebra.equivOfNatIso S.e).functor.map S.f).f
open Classical in
noncomputable abbrev JFCoalgebraEqMapQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoalgebraEqMapQInputOf C) : S.X.1 ⟶ S.Y.1 := S.f.f
end CoalgebraEquivalenceMapValues
section EffectiveEpimorphismFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEffEpFactQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  [h : EffectiveEpi f]
  g : X ⟶ Z
  w : ∀ {A : C} (u v : A ⟶ X), u ≫ f = v ≫ f → u ≫ g = v ≫ g
abbrev JFEffEpFactQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEffEpFactQData C
open Classical in
noncomputable abbrev JFEffEpFactQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEffEpFactQInputOf C) : S.X ⟶ S.Z := letI := S.h; S.f ≫ EffectiveEpi.desc S.f S.g S.w
open Classical in
noncomputable abbrev JFEffEpFactQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEffEpFactQInputOf C) : S.X ⟶ S.Z := S.g
end EffectiveEpimorphismFactors
section EffectiveFamilyFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEffFaFactQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → C
  Y : C
  Z : C
  f : ∀ i, X i ⟶ Y
  [h : EffectiveEpiFamily X f]
  g : ∀ i, X i ⟶ Z
  w : ∀ {A : C} (i j : I) (u : A ⟶ X i) (v : A ⟶ X j), u ≫ f i = v ≫ f j → u ≫ g i = v ≫ g j
  i : I
abbrev JFEffFaFactQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEffFaFactQData C
open Classical in
noncomputable abbrev JFEffFaFactQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEffFaFactQInputOf C) : S.X S.i ⟶ S.Z := letI := S.h; S.f S.i ≫ EffectiveEpiFamily.desc S.X S.f S.g S.w
open Classical in
noncomputable abbrev JFEffFaFactQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEffFaFactQInputOf C) : S.X S.i ⟶ S.Z := S.g S.i
end EffectiveFamilyFactors
section DayInternalMappingComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonoidalCategory.DayConvolution
structure JFDaInMaCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Category.{0} V]
  [n : MonoidalCategory V]
  [w : MonoidalClosed V]
  F : C ⥤ V
  G : C ⥤ V
  H : C ⥤ V
  X : C
  Y : C
  U : C ⥤ V
  T : C ⥤ V
  f : G ⟶ U
  a : DayConvolutionInternalHom F G H
  b : DayConvolutionInternalHom F U T
abbrev JFDaInMaCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDaInMaCpQData C
open Classical in
noncomputable abbrev JFDaInMaCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDaInMaCpQInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; letI := S.w; (S.a.map S.f S.b).app S.X ≫ S.b.π S.X S.Y = S.a.π S.X S.Y ≫ (ihom (S.F.obj S.Y)).map (S.f.app (S.Y ⊗ S.X))
end DayInternalMappingComponents
section DayInternalEvaluationComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonoidalCategory.DayConvolution
structure JFDaInEvCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Category.{0} V]
  [n : MonoidalCategory V]
  [w : MonoidalClosed V]
  F : C ⥤ V
  G : C ⥤ V
  H : C ⥤ V
  X : C
  Y : C
  [d : DayConvolution F H]
  a : DayConvolutionInternalHom F G H
abbrev JFDaInEvCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDaInEvCpQData C
open Classical in
noncomputable abbrev JFDaInEvCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDaInEvCpQInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; letI := S.w; letI := S.d; (DayConvolution.unit S.F S.H).app (S.X, S.Y) ≫ S.a.ev_app.app (S.X ⊗ S.Y) = MonoidalClosed.uncurry (S.a.π S.Y S.X)
end DayInternalEvaluationComponents
section DayInternalCoevaluationComponents
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonoidalCategory.DayConvolution
structure JFDaInCoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Category.{0} V]
  [n : MonoidalCategory V]
  [w : MonoidalClosed V]
  F : C ⥤ V
  G : C ⥤ V
  H : C ⥤ V
  X : C
  Y : C
  [d : DayConvolution F G]
  a : DayConvolutionInternalHom F (F ⊛ G) H
abbrev JFDaInCoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDaInCoCpQData C
open Classical in
noncomputable abbrev JFDaInCoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDaInCoCpQInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; letI := S.w; letI := S.d; S.a.coev_app.app S.X ≫ S.a.π S.X S.Y = MonoidalClosed.curry ((DayConvolution.unit S.F S.G).app (S.Y, S.X))
end DayInternalCoevaluationComponents
section CokleisliRoundTripMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCokleisliRtMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Comonad C
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFCokleisliRtMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCokleisliRtMaQData C
open Classical in
noncomputable abbrev JFCokleisliRtMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCokleisliRtMaQInputOf C) : S.T.obj S.X ⟶ S.T.obj S.Y := (Cokleisli.Adjunction.fromCokleisli S.T).map ((Cokleisli.Adjunction.toCokleisli S.T).map S.f)
open Classical in
noncomputable abbrev JFCokleisliRtMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCokleisliRtMaQInputOf C) : S.T.obj S.X ⟶ S.T.obj S.Y := S.T.map S.f
end CokleisliRoundTripMaps
section KleisliRoundTripMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKleisliRtMaQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Monad C
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFKleisliRtMaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKleisliRtMaQData C
open Classical in
noncomputable abbrev JFKleisliRtMaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKleisliRtMaQInputOf C) : S.T.obj S.X ⟶ S.T.obj S.Y := (Kleisli.Adjunction.fromKleisli S.T).map ((Kleisli.Adjunction.toKleisli S.T).map S.f)
open Classical in
noncomputable abbrev JFKleisliRtMaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKleisliRtMaQInputOf C) : S.T.obj S.X ⟶ S.T.obj S.Y := S.T.map S.f
end KleisliRoundTripMaps
section ComonadCoalgebraIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComCoIsoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : CategoryTheory.Comonad C
  X : T.Coalgebra
  Y : T.Coalgebra
  e : X.A ≅ Y.A
  h : X.a ≫ T.map e.hom = e.hom ≫ Y.a
abbrev JFComCoIsoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComCoIsoVlQData C
open Classical in
noncomputable abbrev JFComCoIsoVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComCoIsoVlQInputOf C) : S.X.A ⟶ S.Y.A := (CategoryTheory.Comonad.Coalgebra.isoMk (A := S.X) (B := S.Y) S.e S.h).hom.f
open Classical in
noncomputable abbrev JFComCoIsoVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComCoIsoVlQInputOf C) : S.X.A ⟶ S.Y.A := S.e.hom
end ComonadCoalgebraIsoValues
section SingleChainMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSgChMapVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSgChMapVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSgChMapVlQData C
open Classical in
noncomputable abbrev JFSgChMapVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSgChMapVlQInputOf C) : S.X ⟶ S.Y := ComposableArrows.Mk₁.map S.f 0 1 (by decide)
open Classical in
noncomputable abbrev JFSgChMapVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSgChMapVlQInputOf C) : S.X ⟶ S.Y := S.f
end SingleChainMapValues
section ChainTransformationAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChTrAsQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : ComposableArrows C n
  G : ComposableArrows C n
  a : ∀ i, F.obj i ⟶ G.obj i
  h : ∀ (i : ℕ) (hi : i < n), F.map' i (i + 1) ≫ a _ = a _ ≫ G.map' i (i + 1)
  i : Fin (n + 1)
abbrev JFChTrAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChTrAsQData C
open Classical in
noncomputable abbrev JFChTrAsQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChTrAsQInputOf C) : S.F.obj S.i ⟶ S.G.obj S.i := (ComposableArrows.homMk (F := S.F) (G := S.G) S.a S.h).app S.i
open Classical in
noncomputable abbrev JFChTrAsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChTrAsQInputOf C) : S.F.obj S.i ⟶ S.G.obj S.i := S.a S.i
end ChainTransformationAssembly
section ChainTailTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChTaTrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : ComposableArrows C (n + 1)
  G : ComposableArrows C (n + 1)
  a : F ⟶ G
  i : Fin (n + 1)
abbrev JFChTaTrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChTaTrVlQData C
open Classical in
noncomputable abbrev JFChTaTrVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChTaTrVlQInputOf C) : S.F.obj S.i.succ ⟶ S.G.obj S.i.succ := (ComposableArrows.δ₀Functor.map S.a).app S.i
open Classical in
noncomputable abbrev JFChTaTrVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChTaTrVlQInputOf C) : S.F.obj S.i.succ ⟶ S.G.obj S.i.succ := S.a.app S.i.succ
end ChainTailTransformationValues
section ComonadLimitLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComonadLimitLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : Category.{0} J]
  T : CategoryTheory.Comonad C
  D : J ⥤ T.Coalgebra
  s : Cone (D ⋙ T.forget)
  t : IsLimit s
  i : J
  [p : PreservesLimit (D ⋙ T.forget) T.toFunctor]
  [q : PreservesLimit ((D ⋙ T.forget) ⋙ T.toFunctor) T.toFunctor]
abbrev JFComonadLimitLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComonadLimitLfQData C
open Classical in
noncomputable abbrev JFComonadLimitLfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonadLimitLfQInputOf C) : Prop := letI := S.h; letI := S.p; letI := S.q; let r := CategoryTheory.Comonad.ForgetCreatesLimits'.liftedCone (D := S.D) S.s S.t; r.pt = CategoryTheory.Comonad.ForgetCreatesLimits'.conePoint (D := S.D) S.s S.t ∧ (r.π.app S.i).f = S.s.π.app S.i
end ComonadLimitLiftValues
section ComonadColimitLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComonadColimitLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : Category.{0} J]
  T : CategoryTheory.Comonad C
  D : J ⥤ T.Coalgebra
  s : Cocone (D ⋙ T.forget)
  t : IsColimit s
  i : J
abbrev JFComonadColimitLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComonadColimitLfQData C
open Classical in
noncomputable abbrev JFComonadColimitLfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonadColimitLfQInputOf C) : Prop := letI := S.h; let r := CategoryTheory.Comonad.ForgetCreatesColimits'.liftedCocone S.D S.s S.t; r.pt = CategoryTheory.Comonad.ForgetCreatesColimits'.coconePoint S.D S.s S.t ∧ (r.ι.app S.i).f = S.s.ι.app S.i
end ComonadColimitLiftValues
section MonadLimitLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonadLimitLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : Category.{0} J]
  T : CategoryTheory.Monad C
  D : J ⥤ T.Algebra
  s : Cone (D ⋙ T.forget)
  t : IsLimit s
  i : J
abbrev JFMonadLimitLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonadLimitLfQData C
open Classical in
noncomputable abbrev JFMonadLimitLfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonadLimitLfQInputOf C) : Prop := letI := S.h; let r := CategoryTheory.Monad.ForgetCreatesLimits.liftedCone S.D S.s S.t; r.pt = CategoryTheory.Monad.ForgetCreatesLimits.conePoint S.D S.s S.t ∧ (r.π.app S.i).f = S.s.π.app S.i
end MonadLimitLiftValues
section MonadColimitLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonadColimitLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [h : Category.{0} J]
  T : CategoryTheory.Monad C
  D : J ⥤ T.Algebra
  s : Cocone (D ⋙ T.forget)
  t : IsColimit s
  i : J
  [p : PreservesColimit (D ⋙ T.forget) T.toFunctor]
  [q : PreservesColimit ((D ⋙ T.forget) ⋙ T.toFunctor) T.toFunctor]
abbrev JFMonadColimitLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonadColimitLfQData C
open Classical in
noncomputable abbrev JFMonadColimitLfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonadColimitLfQInputOf C) : Prop := letI := S.h; letI := S.p; letI := S.q; let r := CategoryTheory.Monad.ForgetCreatesColimits.liftedCocone (D := S.D) S.s S.t; r.pt = CategoryTheory.Monad.ForgetCreatesColimits.coconePoint (D := S.D) S.s S.t ∧ (r.ι.app S.i).f = S.s.ι.app S.i
end MonadColimitLiftValues
section CommutativeMonoidArrowAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComMoArAsQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : CommMon C
  Y : CommMon C
  f : X.toMon ⟶ Y.toMon
abbrev JFComMoArAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComMoArAsQData C
open Classical in
noncomputable abbrev JFComMoArAsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComMoArAsQInputOf C) : Prop := letI := S.m; letI := S.b; (CommMon.homMk (A := S.X) (B := S.Y) S.f).hom = S.f
end CommutativeMonoidArrowAssembly
section CommutativeMonoidBraidedEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoMoBrEvalQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : CommMon C
abbrev JFCoMoBrEvalQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoMoBrEvalQData C
open Classical in
noncomputable abbrev JFCoMoBrEvalQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoMoBrEvalQInputOf C) : Prop := letI := S.m; letI := S.b; let e := CommMon.equivLaxBraidedFunctorPUnit.{0,0,0} (C := C); (e.functor.obj (e.inverse.obj S.X)).X = S.X.X
end CommutativeMonoidBraidedEvaluation
section ComonadComparisonTransposeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComonadCpTrRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  F : C ⥤ D
  G : D ⥤ C
  u : F ⊣ G
  [h : ∀ A : u.toComonad.Coalgebra, HasEqualizer (G.map A.a) (u.unit.app (G.obj A.A))]
  X : u.toComonad.Coalgebra
  Y : C
  f : (CategoryTheory.Comonad.comparison u).obj Y ⟶ X
abbrev JFComonadCpTrRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComonadCpTrRecQData C
open Classical in
noncomputable abbrev JFComonadCpTrRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonadCpTrRecQInputOf C) : Prop := letI := S.d; letI := S.h; let e := (CategoryTheory.Comonad.ComonadicityInternal.comparisonAdjunction S.u).homEquiv S.Y S.X; e.symm (e S.f) = S.f
end ComonadComparisonTransposeRecovery
section MonadComparisonTransposeRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonadCpTrRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  F : C ⥤ D
  G : D ⥤ C
  u : F ⊣ G
  [h : ∀ A : u.toMonad.Algebra, HasCoequalizer (F.map A.a) (u.counit.app (F.obj A.A))]
  X : u.toMonad.Algebra
  Y : D
  f : (CategoryTheory.Monad.MonadicityInternal.leftAdjointComparison u).obj X ⟶ Y
abbrev JFMonadCpTrRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonadCpTrRecQData C
open Classical in
noncomputable abbrev JFMonadCpTrRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonadCpTrRecQInputOf C) : Prop := letI := S.d; letI := S.h; let e := (CategoryTheory.Monad.MonadicityInternal.comparisonAdjunction S.u).homEquiv S.X S.Y; e.symm (e S.f) = S.f
end MonadComparisonTransposeRecovery
section ComonadCounitForkValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCoFkVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  F : C ⥤ D
  G : D ⥤ C
  u : F ⊣ G
  X : u.toComonad.Coalgebra
  [h : HasEqualizer (G.map X.a) (u.unit.app (G.obj X.A))]
abbrev JFCoCoFkVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCoFkVlQData C
open Classical in
noncomputable abbrev JFCoCoFkVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCoFkVlQInputOf C) : Prop := letI := S.d; letI := S.h; (Comonad.ComonadicityInternal.counitFork (adj := S.u) S.X).ι = S.F.map (equalizer.ι (S.G.map S.X.a) (S.u.unit.app (S.G.obj S.X.A)))
end ComonadCounitForkValues
section CostructuredProductMorphismRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCosPrRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  G : A ⥤ B
  X : D
  Y : B
  p : CostructuredArrow F X
  q : CostructuredArrow G Y
  r : CostructuredArrow F X
  s : CostructuredArrow G Y
  u : p ⟶ r
  v : q ⟶ s
abbrev JFCosPrRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCosPrRecQData C
open Classical in
noncomputable abbrev JFCosPrRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCosPrRecQInputOf C) : Prop := letI := S.h; letI := S.a; letI := S.b; let e := CostructuredArrow.prodEquivalence S.F S.G S.X S.Y; e.functor.map (e.inverse.map (X := (S.p, S.q)) (Y := (S.r, S.s)) (S.u, S.v)) = (S.u, S.v)
end CostructuredProductMorphismRecovery
section CostructuredCommaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCosComVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : C ⥤ B
  G : A ⥤ B
  X : C
  f : CostructuredArrow (Comma.fst F G) X
abbrev JFCosComVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCosComVlQData C
open Classical in
noncomputable abbrev JFCosComVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCosComVlQInputOf C) : Prop := letI := S.a; letI := S.b; ((CostructuredArrow.ofCommaFstEquivalence S.F S.G S.X).functor.obj S.f).left.hom = S.f.hom
end CostructuredCommaValues
section CostructuredArrowDiagonalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCostructuredArrowDiaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : CostructuredArrow (Over.forget X) Y
abbrev JFCostructuredArrowDiaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCostructuredArrowDiaVlQData C
open Classical in
noncomputable abbrev JFCostructuredArrowDiaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCostructuredArrowDiaVlQInputOf C) : Prop := let r := (CostructuredArrow.ofDiagEquivalence.inverse (S.X, S.Y)).obj S.f; r.hom.1 = S.f.left.hom ∧ r.hom.2 = S.f.hom
end CostructuredArrowDiagonalValues
section StructuredArrowDiagonalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStructuredArrowDiaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : StructuredArrow Y (Under.forget X)
abbrev JFStructuredArrowDiaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStructuredArrowDiaVlQData C
open Classical in
noncomputable abbrev JFStructuredArrowDiaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStructuredArrowDiaVlQInputOf C) : Prop := let r := (StructuredArrow.ofDiagEquivalence.inverse (S.X, S.Y)).obj S.f; r.hom.1 = S.f.right.hom ∧ r.hom.2 = S.f.hom
end StructuredArrowDiagonalValues
section DialecticaIsoForwardMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiaIsoFwdQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasFiniteProducts C]
  [q : HasPullbacks C]
  X : Dial C
  Y : Dial C
  e : X.src ≅ Y.src
  d : X.tgt ≅ Y.tgt
  h : X.rel = (Subobject.pullback (Limits.prod.map e.hom d.hom)).obj Y.rel
abbrev JFDiaIsoFwdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiaIsoFwdQData C
open Classical in
noncomputable abbrev JFDiaIsoFwdQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiaIsoFwdQInputOf C) : letI := S.p; letI := S.q; S.X.src ⟶ S.Y.src := letI := S.p; letI := S.q; (Dial.isoMk (X := S.X) (Y := S.Y) S.e S.d S.h).hom.f
open Classical in
noncomputable abbrev JFDiaIsoFwdQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiaIsoFwdQInputOf C) : letI := S.p; letI := S.q; S.X.src ⟶ S.Y.src := letI := S.p; letI := S.q; S.e.hom
end DialecticaIsoForwardMaps
section CostructuredDoubleComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDbCompQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  S : C ⥤ D
  U : A ⥤ B
  T : D
  V : B
  F : C ⥤ A
  G : D ⥤ B
  u : F ⋙ U ⟶ S ⋙ G
  v : G.obj T ⟶ V
  M : Type
  [m : Category.{0} M]
  N : Type
  [n : Category.{0} N]
  R : M ⥤ N
  P : M ⥤ C
  Q : N ⥤ D
  X : N
  f : P ⋙ S ⟶ R ⋙ Q
  g : Q.obj X ⟶ T
  Y : CostructuredArrow R X
abbrev JFCoDbCompQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDbCompQData C
open Classical in
noncomputable abbrev JFCoDbCompQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDbCompQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.m; letI := S.n; ((CostructuredArrow.map₂CompMap₂Iso S.u S.v S.f S.g).hom.app S.Y).left = 𝟙 (S.F.obj (S.P.obj S.Y.left))
end CostructuredDoubleComposition
section CostructuredChangeCongruence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoChCongQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  S : C ⥤ D
  U : A ⥤ B
  T : D
  V : B
  F : C ⥤ A
  G : D ⥤ B
  u : F ⋙ U ⟶ S ⋙ G
  v : G.obj T ⟶ V
  P : C ⥤ A
  Q : D ⥤ B
  e : F ≅ P
  t : G ≅ Q
  f : P ⋙ U ⟶ S ⋙ Q
  g : Q.obj T ⟶ V
  j : u ≫ Functor.whiskerLeft S t.hom = Functor.whiskerRight e.hom U ≫ f
  l : v = t.hom.app T ≫ g
  Y : CostructuredArrow S T
abbrev JFCoChCongQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoChCongQData C
open Classical in
noncomputable abbrev JFCoChCongQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoChCongQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; ((CostructuredArrow.map₂Congr S.u S.v S.e S.t S.f S.g S.j S.l).hom.app S.Y).left = S.e.hom.app S.Y.left
end CostructuredChangeCongruence
section CostructuredChangeEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoChEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  D : Type
  [d : Category.{0} D]
  S : C ⥤ D
  U : A ⥤ B
  T : D
  V : B
  F : C ≌ A
  G : D ≌ B
  u : F.functor ⋙ U ⟶ S ⋙ G.functor
  v : F.inverse ⋙ S ⟶ U ⋙ G.inverse
  l : (Functor.leftUnitor S).hom ≫ (Functor.rightUnitor S).inv ≫ Functor.whiskerLeft S G.unitIso.hom ≫ (Functor.associator ..).inv = Functor.whiskerRight F.unitIso.hom S ≫ (Functor.associator ..).hom ≫ Functor.whiskerLeft F.functor v ≫ (Functor.associator ..).inv ≫ Functor.whiskerRight u _
  r : Functor.whiskerLeft F.inverse u ≫ (Functor.associator ..).inv ≫ Functor.whiskerRight v _ ≫ (Functor.associator ..).hom ≫ Functor.whiskerLeft _ G.counitIso.hom = (Functor.associator ..).inv ≫ Functor.whiskerRight F.counitIso.hom U ≫ (Functor.leftUnitor U).hom ≫ (Functor.rightUnitor U).inv
  f : G.functor.obj T ⟶ V
  g : G.inverse.obj V ⟶ T
  i : G.inverse.map f ≫ g = G.unitIso.inv.app T
  j : G.functor.map g ≫ f = G.counitIso.hom.app V
  Y : CostructuredArrow S T
abbrev JFCoChEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoChEqQData C
open Classical in
noncomputable abbrev JFCoChEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoChEqQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; ((CostructuredArrow.map₂Iso (F := S.F) (G := S.G) S.u S.v S.l S.r S.f S.g S.i S.j).functor.obj S.Y).left = S.F.functor.obj S.Y.left
end CostructuredChangeEquivalence
section MonLiftedTransComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonLfTransCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Category.{0} D]
  [k : MonoidalCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.LaxMonoidal]
  [g : G.LaxMonoidal]
  e : F ⟶ G
  [h : NatTrans.IsMonoidal e]
  X : Mon C
abbrev JFMonLfTransCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonLfTransCpQData C
open Classical in
noncomputable abbrev JFMonLfTransCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonLfTransCpQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.k; letI := S.f; letI := S.g; letI := S.h; ((Functor.mapMonNatTrans S.e).app S.X).hom = S.e.app S.X.X
end MonLiftedTransComponents
section CommMonLiftedTransComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCommMonLfTransCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : Category.{0} D]
  [k : MonoidalCategory D]
  [q : BraidedCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.LaxBraided]
  [g : G.LaxBraided]
  e : F ⟶ G
  [h : NatTrans.IsMonoidal e]
  X : CommMon C
abbrev JFCommMonLfTransCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCommMonLfTransCpQData C
open Classical in
noncomputable abbrev JFCommMonLfTransCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCommMonLfTransCpQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; letI := S.k; letI := S.q; letI := S.f; letI := S.g; letI := S.h; ((Functor.mapCommMonNatTrans S.e).app S.X).hom.hom = S.e.app S.X.X
end CommMonLiftedTransComponents
section AddMonLiftedIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAddMonLfIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Category.{0} D]
  [k : MonoidalCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.LaxMonoidal]
  [g : G.LaxMonoidal]
  e : F ≅ G
  [h : NatTrans.IsMonoidal e.hom]
  X : AddMon C
abbrev JFAddMonLfIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAddMonLfIsoCpQData C
open Classical in
noncomputable abbrev JFAddMonLfIsoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAddMonLfIsoCpQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.k; letI := S.f; letI := S.g; letI := S.h; ((Functor.mapAddMonNatIso S.e).hom.app S.X).hom = S.e.hom.app S.X.X
end AddMonLiftedIsoComponents
section GrpLiftedIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrpLfIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  D : Type
  [d : Category.{0} D]
  [k : CartesianMonoidalCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.Monoidal]
  [g : G.Monoidal]
  e : F ≅ G
  X : Grp C
abbrev JFGrpLfIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrpLfIsoCpQData C
open Classical in
noncomputable abbrev JFGrpLfIsoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrpLfIsoCpQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.k; letI := S.f; letI := S.g; ((Functor.mapGrpNatIso S.e).hom.app S.X).hom.hom = S.e.hom.app S.X.X
end GrpLiftedIsoComponents
section AddGrpLiftedIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAddGrpLfIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  D : Type
  [d : Category.{0} D]
  [k : CartesianMonoidalCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.Monoidal]
  [g : G.Monoidal]
  e : F ≅ G
  X : AddGrp C
abbrev JFAddGrpLfIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAddGrpLfIsoCpQData C
open Classical in
noncomputable abbrev JFAddGrpLfIsoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAddGrpLfIsoCpQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.k; letI := S.f; letI := S.g; ((Functor.mapAddGrpNatIso S.e).hom.app S.X).hom.hom = S.e.hom.app S.X.X
end AddGrpLiftedIsoComponents
section CommGrpLiftedIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCommGrpLfIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : Category.{0} D]
  [k : CartesianMonoidalCategory D]
  [q : BraidedCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.Braided]
  [g : G.Braided]
  e : F ≅ G
  X : CommGrp C
abbrev JFCommGrpLfIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCommGrpLfIsoCpQData C
open Classical in
noncomputable abbrev JFCommGrpLfIsoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCommGrpLfIsoCpQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; letI := S.k; letI := S.q; letI := S.f; letI := S.g; ((Functor.mapCommGrpNatIso S.e).hom.app S.X).hom.hom.hom = S.e.hom.app S.X.X
end CommGrpLiftedIsoComponents
section CommGrpLiftedTransComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCommGrpLfTransCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : Category.{0} D]
  [k : CartesianMonoidalCategory D]
  [q : BraidedCategory D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.Braided]
  [g : G.Braided]
  e : F ⟶ G
  X : CommGrp C
abbrev JFCommGrpLfTransCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCommGrpLfTransCpQData C
open Classical in
noncomputable abbrev JFCommGrpLfTransCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCommGrpLfTransCpQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; letI := S.k; letI := S.q; letI := S.f; letI := S.g; ((Functor.mapCommGrpNatTrans S.e).app S.X).hom.hom.hom = S.e.app S.X.X
end CommGrpLiftedTransComponents
section MonFunctorArrowEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonFnArEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Category.{0} D]
  [k : MonoidalCategory D]
  F : LaxMonoidalFunctor C D
  G : LaxMonoidalFunctor C D
  f : F ⟶ G
  X : Mon C
abbrev JFMonFnArEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonFnArEvQData C
open Classical in
noncomputable abbrev JFMonFnArEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonFnArEvQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.k; ((Functor.mapMonFunctor (C := C) (D := S.D)).map S.f |>.app S.X).hom = S.f.hom.app S.X.X
end MonFunctorArrowEvaluation
section AddMonFunctorArrowEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAddMonFnArEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Category.{0} D]
  [k : MonoidalCategory D]
  F : LaxMonoidalFunctor C D
  G : LaxMonoidalFunctor C D
  f : F ⟶ G
  X : AddMon C
abbrev JFAddMonFnArEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAddMonFnArEvQData C
open Classical in
noncomputable abbrev JFAddMonFnArEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAddMonFnArEvQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.k; ((Functor.mapAddMonFunctor (C := C) (D := S.D)).map S.f |>.app S.X).hom = S.f.hom.app S.X.X
end AddMonFunctorArrowEvaluation
section PairedFunctorProjectionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaFnPrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : C ⥤ A
  G : C ⥤ B
  X : C
abbrev JFPaFnPrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaFnPrCpQData C
open Classical in
noncomputable abbrev JFPaFnPrCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaFnPrCpQInputOf C) : Prop := letI := S.a; letI := S.b; (Functor.prod'CompFst S.F S.G).hom.app S.X = 𝟙 (S.F.obj S.X) ∧ (Functor.prod'CompSnd S.F S.G).hom.app S.X = 𝟙 (S.G.obj S.X)
end PairedFunctorProjectionComponents
section FunctorFamilyProjectionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnFaPrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  A : I → Type
  [a : ∀ i, Category.{0} (A i)]
  F : ∀ i, C ⥤ A i
  X : C
  i : I
abbrev JFFnFaPrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnFaPrCpQData C
open Classical in
noncomputable abbrev JFFnFaPrCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnFaPrCpQInputOf C) : Prop := letI := S.a; (Functor.pi'CompEval S.F S.i).hom.app S.X = 𝟙 ((S.F S.i).obj S.X)
end FunctorFamilyProjectionComponents
section TransportedFunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTraFnArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  F : D ⥤ C
  A : D → C
  e : ∀ X, F.obj X ≅ A X
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFTraFnArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTraFnArVlQData C
open Classical in
noncomputable abbrev JFTraFnArVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTraFnArVlQInputOf C) : S.A S.X ⟶ S.A S.Y := letI := S.d; (S.F.copyObj S.A S.e).map S.f
open Classical in
noncomputable abbrev JFTraFnArVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTraFnArVlQInputOf C) : S.A S.X ⟶ S.A S.Y := letI := S.d; (S.e S.X).inv ≫ S.F.map S.f ≫ (S.e S.Y).hom
end TransportedFunctorArrowValues
section CurriedSecondArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCurSeArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A × B ⥤ C
  X : A
  Y : B
  Z : B
  f : Y ⟶ Z
abbrev JFCurSeArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCurSeArVlQData C
open Classical in
noncomputable abbrev JFCurSeArVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCurSeArVlQInputOf C) : letI := S.a; letI := S.b; S.F.obj (S.X, S.Y) ⟶ S.F.obj (S.X, S.Z) := letI := S.a; letI := S.b; ((Functor.curryObj S.F).obj S.X).map S.f
open Classical in
noncomputable abbrev JFCurSeArVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCurSeArVlQInputOf C) : letI := S.a; letI := S.b; S.F.obj (S.X, S.Y) ⟶ S.F.obj (S.X, S.Z) := letI := S.a; letI := S.b; S.F.map (CategoryTheory.Prod.mkHom (𝟙 S.X) S.f)
end CurriedSecondArrowValues
section RightOppositeCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightOpCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : Cᵒᵖ ⥤ A
  G : A ⥤ B
  X : C
abbrev JFRightOpCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightOpCoVlQData C
open Classical in
noncomputable abbrev JFRightOpCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightOpCoVlQInputOf C) : Prop := letI := S.a; letI := S.b; (Functor.rightOpComp S.F S.G).hom.app S.X = 𝟙 _
end RightOppositeCompositionValues
section LeftOppositeCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftOpCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : C ⥤ A
  G : A ⥤ Bᵒᵖ
  X : C
abbrev JFLeftOpCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftOpCoVlQData C
open Classical in
noncomputable abbrev JFLeftOpCoVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftOpCoVlQInputOf C) : Prop := letI := S.a; letI := S.b; (Functor.leftOpComp S.F S.G).hom.app (op S.X) = 𝟙 _
end LeftOppositeCompositionValues
section OppositeFunctorEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFnEqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  X : C
abbrev JFOpFnEqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpFnEqVlQData C
open Classical in
noncomputable abbrev JFOpFnEqVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpFnEqVlQInputOf C) : Prop := letI := S.h; (((Functor.opUnopEquiv C S.D).functor.obj (op S.F)).obj (op S.X)).unop = S.F.obj S.X
end OppositeFunctorEquivalenceValues
section SetCoconeDescentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSetCcDeQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  s : Functor.CoconeTypes.{0} F
  t : Functor.CoconeTypes.{0} F
  h : s.IsColimit
  i : C
  x : F.obj i
abbrev JFSetCcDeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSetCcDeQData C
open Classical in
noncomputable abbrev JFSetCcDeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSetCcDeQInputOf C) : Prop := S.h.desc S.t (S.s.ι S.i S.x) = S.t.ι S.i S.x
end SetCoconeDescentValues
section ElementStructuredArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFElStrArVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : F.Elements
abbrev JFElStrArVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFElStrArVlQData C
open Classical in
noncomputable abbrev JFElStrArVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElStrArVlQInputOf C) : Prop := ((Functor.Elements.structuredArrowEquivalence S.F).functor.obj S.X).hom PUnit.unit = S.X.val
end ElementStructuredArrowValues
section FullyFaithfulAutEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuFaAuEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  a : F.FullyFaithful
  X : C
  e : Aut X
abbrev JFFuFaAuEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuFaAuEvQData C
open Classical in
noncomputable abbrev JFFuFaAuEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuFaAuEvQInputOf C) : Prop := letI := S.h; S.a.autMulEquivOfFullyFaithful S.X S.e = S.F.mapIso S.e
end FullyFaithfulAutEvaluation
section HomObjectConstantValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHoObCtVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : D ⥤ C
  G : D ⥤ C
  A : D ⥤ Type
  f : F ⟶ G
  X : D
  a : A.obj X
abbrev JFHoObCtVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHoObCtVlQData C
open Classical in
noncomputable abbrev JFHoObCtVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHoObCtVlQInputOf C) : letI := S.h; S.F.obj S.X ⟶ S.G.obj S.X := letI := S.h; (Functor.HomObj.ofNatTrans (A := S.A) S.f).app S.X S.a
open Classical in
noncomputable abbrev JFHoObCtVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHoObCtVlQInputOf C) : letI := S.h; S.F.obj S.X ⟶ S.G.obj S.X := letI := S.h; S.f.app S.X
end HomObjectConstantValues
section DenseExtensionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeExUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  [d : F.IsDense]
  X : C
abbrev JFDeExUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeExUnVlQData C
open Classical in
noncomputable abbrev JFDeExUnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeExUnVlQInputOf C) : Prop := letI := S.h; letI := S.d; (S.F.leftKanExtensionUnit S.F).app S.X ≫ (Functor.IsDense.leftKanExtensionIso S.F).hom.app (S.F.obj S.X) = S.F.rightUnitor.inv.app S.X
end DenseExtensionUnitValues
section PrefiberedBaseProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPfBaPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  [p : F.IsPreFibered]
  X : C
  Y : D
  Z : D
  e : F.obj X = Y
  f : Z ⟶ Y
abbrev JFPfBaPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPfBaPrQData C
open Classical in
noncomputable abbrev JFPfBaPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPfBaPrQInputOf C) : Prop := letI := S.h; letI := S.p; S.F.obj (Functor.IsPreFibered.pullbackObj (p := S.F) S.e S.f) = S.Z
end PrefiberedBaseProjection
section LeftKanLimitLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftKanLiLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  L : A ⥤ B
  F : A ⥤ C
  E : L.LeftExtension F
  Y : B
  h : E.IsPointwiseLeftKanExtensionAt Y
  [t : HasColimit (CostructuredArrow.proj L Y ⋙ F)]
  g : CostructuredArrow L Y
abbrev JFLeftKanLiLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftKanLiLgQData C
open Classical in
noncomputable abbrev JFLeftKanLiLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftKanLiLgQInputOf C) : letI := S.a; letI := S.b; letI := S.t; S.F.obj S.g.left ⟶ S.E.right.obj S.Y := letI := S.a; letI := S.b; letI := S.t; colimit.ι (CostructuredArrow.proj S.L S.Y ⋙ S.F) S.g ≫ S.h.isoColimit.inv
open Classical in
noncomputable abbrev JFLeftKanLiLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftKanLiLgQInputOf C) : letI := S.a; letI := S.b; letI := S.t; S.F.obj S.g.left ⟶ S.E.right.obj S.Y := letI := S.a; letI := S.b; letI := S.t; S.E.hom.app S.g.left ≫ S.E.right.map S.g.hom
end LeftKanLimitLegs
section RightKanLimitLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightKanLiLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  L : A ⥤ B
  F : A ⥤ C
  E : L.RightExtension F
  Y : B
  h : E.IsPointwiseRightKanExtensionAt Y
  [t : HasLimit (StructuredArrow.proj Y L ⋙ F)]
  g : StructuredArrow Y L
abbrev JFRightKanLiLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightKanLiLgQData C
open Classical in
noncomputable abbrev JFRightKanLiLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightKanLiLgQInputOf C) : letI := S.a; letI := S.b; letI := S.t; S.E.left.obj S.Y ⟶ S.F.obj S.g.right := letI := S.a; letI := S.b; letI := S.t; S.h.isoLimit.hom ≫ limit.π _ S.g
open Classical in
noncomputable abbrev JFRightKanLiLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightKanLiLgQInputOf C) : letI := S.a; letI := S.b; letI := S.t; S.E.left.obj S.Y ⟶ S.F.obj S.g.right := letI := S.a; letI := S.b; letI := S.t; S.E.left.map S.g.hom ≫ S.E.hom.app S.g.right
end RightKanLimitLegs
section FullyFaithfulCancellationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuFaCaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Category.{0} D]
  E : Type
  [e : Category.{0} E]
  F : C ⥤ D
  G : C ⥤ D
  H : D ⥤ E
  [h : H.Full]
  [k : H.Faithful]
  a : F ⋙ H ≅ G ⋙ H
  X : C
abbrev JFFuFaCaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuFaCaVlQData C
open Classical in
noncomputable abbrev JFFuFaCaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuFaCaVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.k; (Functor.fullyFaithfulCancelRight S.H S.a).app S.X = S.H.preimageIso (S.a.app S.X)
end FullyFaithfulCancellationValues
section PushoutLeftBoundaryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPushoutLeftBdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⥤ B ⥤ C
  X : A
  Y : A
  U : B
  V : B
  f : X ⟶ Y
  g : U ⟶ V
  [p : PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.flip.obj U)]
  [q : PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.flip.obj V)]
  h : IsInitial X
abbrev JFPushoutLeftBdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPushoutLeftBdQData C
open Classical in
noncomputable abbrev JFPushoutLeftBdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutLeftBdQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.p; letI := S.q; (Functor.PushoutObjObj.ofIsInitialLeft S.F S.f S.g S.h).inl = 𝟙 _
end PushoutLeftBoundaryValues
section PushoutRightBoundaryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPushoutRightBdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⥤ B ⥤ C
  X : A
  Y : A
  U : B
  V : B
  f : X ⟶ Y
  g : U ⟶ V
  [p : PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.obj X)]
  [q : PreservesColimitsOfShape (Discrete PEmpty.{1}) (F.obj Y)]
  h : IsInitial U
abbrev JFPushoutRightBdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPushoutRightBdQData C
open Classical in
noncomputable abbrev JFPushoutRightBdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutRightBdQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.p; letI := S.q; (Functor.PushoutObjObj.ofIsInitialRight S.F S.f S.g S.h).inr = 𝟙 _
end PushoutRightBoundaryValues
section PullbackLeftBoundaryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPullbackLeftBdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : Aᵒᵖ ⥤ B ⥤ C
  X : A
  Y : A
  U : B
  V : B
  f : X ⟶ Y
  g : U ⟶ V
  [p : PreservesLimitsOfShape (Discrete PEmpty.{1}) (F.flip.obj U)]
  [q : PreservesLimitsOfShape (Discrete PEmpty.{1}) (F.flip.obj V)]
  h : IsInitial X
abbrev JFPullbackLeftBdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullbackLeftBdQData C
open Classical in
noncomputable abbrev JFPullbackLeftBdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackLeftBdQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.p; letI := S.q; (Functor.PullbackObjObj.ofIsInitial S.F S.f S.g S.h).snd = 𝟙 _
end PullbackLeftBoundaryValues
section PullbackRightBoundaryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPullbackRightBdQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : Aᵒᵖ ⥤ B ⥤ C
  X : A
  Y : A
  U : B
  V : B
  f : X ⟶ Y
  g : U ⟶ V
  [p : PreservesLimitsOfShape (Discrete PEmpty.{1}) (F.obj (op X))]
  [q : PreservesLimitsOfShape (Discrete PEmpty.{1}) (F.obj (op Y))]
  h : IsTerminal V
abbrev JFPullbackRightBdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullbackRightBdQData C
open Classical in
noncomputable abbrev JFPullbackRightBdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackRightBdQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.p; letI := S.q; (Functor.PullbackObjObj.ofIsTerminal S.F S.f S.g S.h).fst = 𝟙 _
end PullbackRightBoundaryValues
section BifunctorPushoutTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiPuTrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⥤ B ⥤ C
  G : A ⥤ B ⥤ C
  X : A
  Y : A
  U : B
  V : B
  f : X ⟶ Y
  g : U ⟶ V
  e : F ≅ G
  s : F.PushoutObjObj f g
abbrev JFBiPuTrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiPuTrVlQData C
open Classical in
noncomputable abbrev JFBiPuTrVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiPuTrVlQInputOf C) : letI := S.a; letI := S.b; (S.G.obj S.Y).obj S.U ⟶ S.s.pt := letI := S.a; letI := S.b; (S.s.ofNatIso S.e).inl
open Classical in
noncomputable abbrev JFBiPuTrVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiPuTrVlQInputOf C) : letI := S.a; letI := S.b; (S.G.obj S.Y).obj S.U ⟶ S.s.pt := letI := S.a; letI := S.b; (S.e.inv.app S.Y).app S.U ≫ S.s.inl
end BifunctorPushoutTransportValues
section BraidedFlipTensorVertices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBrFlTeVxQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : C
  Y : C
  U : C
  V : C
  f : X ⟶ Y
  g : U ⟶ V
  s : (MonoidalCategory.curriedTensor C).PushoutObjObj f g
abbrev JFBrFlTeVxQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBrFlTeVxQData C
open Classical in
noncomputable abbrev JFBrFlTeVxQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBrFlTeVxQInputOf C) : Prop := letI := S.m; letI := S.b; S.s.flipTensor.pt = S.s.pt
end BraidedFlipTensorVertices
section SumIsomorphismAssembly
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuIsAsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  F : A ⊕ B ⥤ C
  G : A ⊕ B ⥤ C
  x : CategoryTheory.Sum.inl_ A B ⋙ F ≅ CategoryTheory.Sum.inl_ A B ⋙ G
  y : CategoryTheory.Sum.inr_ A B ⋙ F ≅ CategoryTheory.Sum.inr_ A B ⋙ G
  X : A
  Y : B
abbrev JFSuIsAsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuIsAsQData C
open Classical in
noncomputable abbrev JFSuIsAsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuIsAsQInputOf C) : Prop := letI := S.a; letI := S.b; let e := Functor.sumIsoExt S.x S.y; e.hom.app (.inl S.X) = S.x.hom.app S.X ∧ e.hom.app (.inr S.Y) = S.y.hom.app S.Y
end SumIsomorphismAssembly
section RegularEpimorphismImagePairs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReEpImPaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  F : C ⥤ D
  [p : F.PreservesEffectiveEpis]
  [q : PreservesLimitsOfShape WalkingCospan F]
  X : C
  Y : C
  f : X ⟶ Y
  [e : EffectiveEpi f]
  s : PullbackCone f f
  t : IsLimit s
abbrev JFReEpImPaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReEpImPaQData C
open Classical in
noncomputable abbrev JFReEpImPaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReEpImPaQInputOf C) : Prop := letI := S.h; letI := S.p; letI := S.q; letI := S.e; let r := Functor.regularEpiOfPreserves S.f S.F S.s S.t; r.left = S.F.map S.s.fst ∧ r.right = S.F.map S.s.snd
end RegularEpimorphismImagePairs
section MappedResolutionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaReCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : HasZeroObject C]
  [b : Preadditive C]
  D : Type
  [d : Category.{0} D]
  [e : HasZeroObject D]
  [p : Preadditive D]
  [h : CategoryWithHomology D]
  F : C ⥤ D
  [u : F.Additive]
  [v : F.PreservesProjectiveObjects]
  [w : F.PreservesHomology]
  X : C
  P : ProjectiveResolution X
  n : ℕ
abbrev JFMaReCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaReCpQData C
open Classical in
noncomputable abbrev JFMaReCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaReCpQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.p; letI := S.h; letI := S.u; letI := S.v; letI := S.w; (S.F.mapProjectiveResolution S.P).complex.X S.n = S.F.obj (S.P.complex.X S.n)
end MappedResolutionComponents
section BimoduleLeftUnitorRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFBimLeftUnitorRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [h : HasCoequalizers C]
  R : Mon C
  T : Mon C
  P : Bimod R T
abbrev JFBimLeftUnitorRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBimLeftUnitorRecQData C
open Classical in
noncomputable abbrev JFBimLeftUnitorRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBimLeftUnitorRecQInputOf C) : Prop := letI := S.m; letI := S.h; Bimod.LeftUnitorBimod.hom S.P ≫ Bimod.LeftUnitorBimod.inv S.P = 𝟙 _
end BimoduleLeftUnitorRecovery
section BimoduleRightUnitorRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFBimRightUnitorRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [h : HasCoequalizers C]
  R : Mon C
  T : Mon C
  P : Bimod R T
abbrev JFBimRightUnitorRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBimRightUnitorRecQData C
open Classical in
noncomputable abbrev JFBimRightUnitorRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBimRightUnitorRecQInputOf C) : Prop := letI := S.m; letI := S.h; Bimod.RightUnitorBimod.hom S.P ≫ Bimod.RightUnitorBimod.inv S.P = 𝟙 _
end BimoduleRightUnitorRecovery
section BimoduleAssociatorRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFBimAssociatorRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [h : HasCoequalizers C]
  [a : ∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [b : ∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  R : Mon C
  T : Mon C
  P : Bimod R T
  U : Mon C
  V : Mon C
  Q : Bimod T U
  L : Bimod U V
abbrev JFBimAssociatorRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBimAssociatorRecQData C
open Classical in
noncomputable abbrev JFBimAssociatorRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBimAssociatorRecQInputOf C) : Prop := letI := S.m; letI := S.h; letI := S.a; letI := S.b; Bimod.AssociatorBimod.hom S.P S.Q S.L ≫ Bimod.AssociatorBimod.inv S.P S.Q S.L = 𝟙 _
end BimoduleAssociatorRecovery
section AdjunctionBicategoryUnitors
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
structure JFAdjBiUnQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : Bicategory.Adj C
  Y : Bicategory.Adj C
  f : X ⟶ Y
abbrev JFAdjBiUnQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFAdjBiUnQData C
open Classical in
noncomputable abbrev JFAdjBiUnQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFAdjBiUnQInputOf C) : Prop := (Bicategory.Adj.Bicategory.leftUnitor S.f).hom.τl = (λ_ S.f.l).hom ∧ (Bicategory.Adj.Bicategory.rightUnitor S.f).hom.τl = (ρ_ S.f.l).hom
end AdjunctionBicategoryUnitors
section AdjunctionBicategoryAssociativity
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
structure JFAdjBiAsQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : Bicategory.Adj C
  Y : Bicategory.Adj C
  f : X ⟶ Y
  Z : Bicategory.Adj C
  W : Bicategory.Adj C
  g : Y ⟶ Z
  h : Z ⟶ W
abbrev JFAdjBiAsQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFAdjBiAsQData C
open Classical in
noncomputable abbrev JFAdjBiAsQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFAdjBiAsQInputOf C) : Prop := (Bicategory.Adj.Bicategory.associator S.f S.g S.h).hom.τl = (α_ S.f.l S.g.l S.h.l).hom
end AdjunctionBicategoryAssociativity
section FullSubcategoryTransportObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuSuTrObQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  P : ObjectProperty C
  Q : ObjectProperty D
  [q : Q.IsClosedUnderIsomorphisms]
  e : C ≌ D
  w : Q.inverseImage e.functor = P
  X : P.FullSubcategory
abbrev JFFuSuTrObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuSuTrObQData C
open Classical in
noncomputable abbrev JFFuSuTrObQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuSuTrObQInputOf C) : Prop := letI := S.h; letI := S.q; ((S.e.congrFullSubcategory S.w).functor.obj S.X).obj = S.e.functor.obj S.X.obj
end FullSubcategoryTransportObjects
section UnderlyingEquivalenceTransformations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnEqTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  e : C ≌ D
  f : C ≌ D
  g : e ⟶ f
abbrev JFUnEqTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnEqTrQData C
open Classical in
noncomputable abbrev JFUnEqTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnEqTrQInputOf C) : Prop := letI := S.h; (Equivalence.functorFunctor C S.D).map S.g = Equivalence.asNatTrans S.g
end UnderlyingEquivalenceTransformations
section DoubleOppositeCategoryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDbOpCaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFDbOpCaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDbOpCaVlQData C
open Classical in
noncomputable abbrev JFDbOpCaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDbOpCaVlQInputOf C) : Prop := let e := Cat.opEquivalence.{0,0}; (e.unitIso.inv.app (Cat.of C)).toFunctor.obj (op (op S.X)) = S.X
end DoubleOppositeCategoryValues
section ForgottenEnrichmentRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoEnReQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [v : Category.{0} V]
  [m : MonoidalCategory V]
  [e : EnrichedOrdinaryCategory V C]
  X : C
abbrev JFFoEnReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoEnReQData C
open Classical in
noncomputable abbrev JFFoEnReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoEnReQInputOf C) : Prop := letI := S.v; letI := S.m; letI := S.e; let e := ForgetEnrichment.equiv S.V (D := C); e.functor.obj (e.inverse.obj S.X) = S.X
end ForgottenEnrichmentRecovery
section SetCategoryRepresentativeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSetCaRepVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  s : CoreSmallCategoryOfSet A C
  X : s.smallCategoryOfSet.obj
abbrev JFSetCaRepVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSetCaRepVlQData C
open Classical in
noncomputable abbrev JFSetCaRepVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSetCaRepVlQInputOf C) : Prop := S.s.functor.obj S.X = S.s.objEquiv S.X
end SetCategoryRepresentativeValues
section RetractedEquivalenceInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReEqInvQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  A : C
  B : C
  e : Bicategory.Equivalence X Y
  f : A ⟶ B
  r : Bicategory.RetractArrow₁ f e.hom
abbrev JFReEqInvQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFReEqInvQData C
open Classical in
noncomputable abbrev JFReEqInvQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFReEqInvQInputOf C) : Prop := (Bicategory.RetractArrow₁.equivalence (f := S.e) S.r).inv = S.r.i₂ ≫ S.e.inv ≫ S.r.r₁
end RetractedEquivalenceInverses
section FreeBicategoryUnitNormalization
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
structure JFFrBiUnNoQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : C
  Y : C
  p : Quiver.Path X Y
abbrev JFFrBiUnNoQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiUnNoQData C
open Classical in
noncomputable abbrev JFFrBiUnNoQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiUnNoQInputOf C) : Prop := FreeBicategory.normalizeIso S.p (FreeBicategory.Hom.id S.Y) = ρ_ ((FreeBicategory.preinclusion C).map (X := ⟨S.X⟩) (Y := ⟨S.Y⟩) ⟨S.p⟩)
end FreeBicategoryUnitNormalization
section DerivedUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeUnitCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  C₂ : Type
  [c : Category.{0} C₂]
  D₁ : Type
  [d : Category.{0} D₁]
  D₂ : Type
  [e : Category.{0} D₂]
  G : C ⥤ C₂
  F : C₂ ⥤ C
  t : G ⊣ F
  L : C ⥤ D₁
  R : C₂ ⥤ D₂
  W : MorphismProperty C
  [w : L.IsLocalization W]
  P : D₁ ⥤ D₂
  Q : D₂ ⥤ D₁
  a : L ⋙ P ⟶ G ⋙ R
  b : F ⋙ L ⟶ R ⋙ Q
  [h : (P ⋙ Q).IsLeftDerivedFunctor ((Functor.associator ..).inv ≫ Functor.whiskerRight a Q) W]
  X : C
abbrev JFDeUnitCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeUnitCpQData C
open Classical in
noncomputable abbrev JFDeUnitCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeUnitCpQInputOf C) : Prop := letI := S.c; letI := S.d; letI := S.e; letI := S.w; letI := S.h; (S.t.derivedη S.W S.a S.b).app (S.L.obj S.X) ≫ S.Q.map (S.a.app S.X) = S.L.map (S.t.unit.app S.X) ≫ S.b.app (S.G.obj S.X)
end DerivedUnitComponents
section DerivedCounitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeCounitCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  C₂ : Type
  [c : Category.{0} C₂]
  D₁ : Type
  [d : Category.{0} D₁]
  D₂ : Type
  [e : Category.{0} D₂]
  G : C ⥤ C₂
  F : C₂ ⥤ C
  t : G ⊣ F
  L : C ⥤ D₁
  R : C₂ ⥤ D₂
  W : MorphismProperty C₂
  [w : R.IsLocalization W]
  P : D₁ ⥤ D₂
  Q : D₂ ⥤ D₁
  a : L ⋙ P ⟶ G ⋙ R
  b : F ⋙ L ⟶ R ⋙ Q
  [h : (Q ⋙ P).IsRightDerivedFunctor (Functor.whiskerRight b P ≫ (Functor.associator ..).hom) W]
  X : C₂
abbrev JFDeCounitCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeCounitCpQData C
open Classical in
noncomputable abbrev JFDeCounitCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeCounitCpQInputOf C) : Prop := letI := S.c; letI := S.d; letI := S.e; letI := S.w; letI := S.h; S.P.map (S.b.app S.X) ≫ (S.t.derivedε S.W S.a S.b).app (S.R.obj S.X) = S.a.app (S.F.obj S.X) ≫ S.R.map (S.t.counit.app S.X)
end DerivedCounitComponents
section GrothendieckColimitInjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrCoInjQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  L : A ⥤ B
  G : A ⥤ C
  [h : L.HasPointwiseLeftKanExtension G]
  [p : HasColimitsOfShape A C]
  [q : HasColimitsOfShape B C]
  X : A
abbrev JFGrCoInjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrCoInjQData C
open Classical in
noncomputable abbrev JFGrCoInjQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrCoInjQInputOf C) : letI := S.a; letI := S.b; letI := S.h; letI := S.p; letI := S.q; S.G.obj S.X ⟶ colimit (CostructuredArrow.grothendieckProj S.L ⋙ S.G) := letI := S.a; letI := S.b; letI := S.h; letI := S.p; letI := S.q; colimit.ι S.G S.X ≫ (Functor.colimitIsoColimitGrothendieck S.L S.G).hom
open Classical in
noncomputable abbrev JFGrCoInjQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrCoInjQInputOf C) : letI := S.a; letI := S.b; letI := S.h; letI := S.p; letI := S.q; S.G.obj S.X ⟶ colimit (CostructuredArrow.grothendieckProj S.L ⋙ S.G) := letI := S.a; letI := S.b; letI := S.h; letI := S.q; colimit.ι (CostructuredArrow.grothendieckProj S.L ⋙ S.G) ⟨S.L.obj S.X, .mk (𝟙 _)⟩
end GrothendieckColimitInjections
section RightKanFunctorProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKanFnPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Category.{0} A]
  B : Type
  [b : Category.{0} B]
  L : A ⥤ B
  F : A ⥤ C
  [h : L.HasPointwiseRightKanExtension F]
  [p : ∀ G : A ⥤ C, L.HasRightKanExtension G]
  X : B
  g : StructuredArrow X L
abbrev JFRiKanFnPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKanFnPrQData C
open Classical in
noncomputable abbrev JFRiKanFnPrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanFnPrQInputOf C) : letI := S.a; letI := S.b; letI := S.p; (S.L.ran.obj S.F).obj S.X ⟶ S.F.obj S.g.right := letI := S.a; letI := S.b; letI := S.h; letI := S.p; (S.L.ranObjObjIsoLimit S.F S.X).hom ≫ limit.π _ S.g
open Classical in
noncomputable abbrev JFRiKanFnPrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanFnPrQInputOf C) : letI := S.a; letI := S.b; letI := S.p; (S.L.ran.obj S.F).obj S.X ⟶ S.F.obj S.g.right := letI := S.a; letI := S.b; letI := S.p; (S.L.ran.obj S.F).map S.g.hom ≫ (S.L.ranCounit.app S.F).app S.g.right
end RightKanFunctorProjections
section GrothendieckIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGroIsCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Grothendieck F
  Y : Grothendieck F
  e : X.base ≅ Y.base
  t : (F.map e.hom).toFunctor.obj X.fiber ≅ Y.fiber
abbrev JFGroIsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGroIsCpQData C
open Classical in
noncomputable abbrev JFGroIsCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroIsCpQInputOf C) : Prop := let i := Grothendieck.isoMk (X := S.X) (Y := S.Y) S.e S.t; i.hom.base = S.e.hom ∧ i.hom.fiber = S.t.hom
end GrothendieckIsoComponents
section GrothendieckInclusionMapComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGroInMpCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  G : C ⥤ Cat.{0,0}
  a : F ⟶ G
  X : C
  Y : F.obj X
abbrev JFGroInMpCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGroInMpCpQData C
open Classical in
noncomputable abbrev JFGroInMpCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroInMpCpQInputOf C) : Prop := (Grothendieck.ιCompMap (F := S.F) S.a S.X).hom.app S.Y = 𝟙 _
end GrothendieckInclusionMapComponents
section GrothendieckProjectionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGroProjCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [h : Category.{0} D]
  L : C ⥤ D
  X : D
  f : CostructuredArrow L X
abbrev JFGroProjCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGroProjCpQData C
open Classical in
noncomputable abbrev JFGroProjCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGroProjCpQInputOf C) : Prop := letI := S.h; (CostructuredArrow.ιCompGrothendieckProj S.L S.X).hom.app S.f = 𝟙 S.f.left
end GrothendieckProjectionComponents
section CompositeCoverFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCovFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  U : J.Cover X
  V : ∀ i : U.Arrow, J.Cover i.Y
  f : (U.bind V).Arrow
abbrev JFCoCovFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCovFaQData C
open Classical in
noncomputable abbrev JFCoCovFaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCovFaQInputOf C) : S.f.Y ⟶ S.X := let u : S.f.Y ⟶ S.f.middle := S.f.toMiddleHom; u ≫ S.f.fromMiddleHom
open Classical in
noncomputable abbrev JFCoCovFaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCovFaQInputOf C) : S.f.Y ⟶ S.X := S.f.f
end CompositeCoverFactorizations
section SitePointMorphismsOnFibers
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSitePtMoFiQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  A : Type
  [a : Category.{0} A]
  [h : HasColimits A]
  X : GrothendieckTopology.Point.{0} J
  Y : GrothendieckTopology.Point.{0} J
  Z : GrothendieckTopology.Point.{0} J
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFSitePtMoFiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSitePtMoFiQData C
open Classical in
noncomputable abbrev JFSitePtMoFiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSitePtMoFiQInputOf C) : Prop := letI := S.a; letI := S.h; (S.f ≫ S.g).presheafFiber (A := S.A) = S.g.presheafFiber ≫ S.f.presheafFiber
end SitePointMorphismsOnFibers

section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite TopCat.Presheaf
structure JBStalkComparisonOf where
  C : Type 1
  [hC : Category.{0} C]
  [hL : HasColimits.{0} C]
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  F : X.Presheaf C
  G : Y.Presheaf C
  x : X
  y : X
  e : Inseparable x y
  U : Opens X
  hx : x ∈ U
  V : Opens Y
  hv : f x ∈ V
  w : (F.obj (op ⊤) ⟶ F.stalk x) → ℝ
noncomputable abbrev JBStalkComparisonPointOf (z : JBStalkComparisonOf) : ℝ :=
  let _ := z.hC
  let _ := z.hL
  z.w (z.F.Γgerm z.x)
noncomputable abbrev JBStalkComparisonImageOf (z : JBStalkComparisonOf) : ℝ :=
  let _ := z.hC
  let _ := z.hL
  z.w (z.F.germ ⊤ z.x (by trivial))
noncomputable abbrev JBStalkComparisonRestrictOf (z : JBStalkComparisonOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  z.F.map (homOfLE (le_top : z.U ≤ ⊤)).op ≫ z.F.germ z.U z.x z.hx = z.F.Γgerm z.x
noncomputable abbrev JBStalkComparisonCongrOf (z : JBStalkComparisonOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  (z.F.stalkCongr z.e).hom = z.F.stalkSpecializes z.e.ge
noncomputable abbrev JBStalkComparisonPushOf (z : JBStalkComparisonOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  ((TopCat.Presheaf.pushforward z.C z.f).obj z.F).germ z.V (z.f z.x) z.hv ≫ stalkPushforward z.C z.f z.F z.x = z.F.germ ((Opens.map z.f).obj z.V) z.x z.hv
noncomputable abbrev JBStalkComparisonPullOf (z : JBStalkComparisonOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  (stalkPullbackIso z.C z.f z.G z.x).hom = stalkPullbackHom z.C z.f z.G z.x
noncomputable abbrev JBStalkComparisonInvOf (z : JBStalkComparisonOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  ((TopCat.Presheaf.pullback z.C z.f).obj z.G).germ z.U z.x z.hx ≫ stalkPullbackInv z.C z.f z.G z.x = germToPullbackStalk z.C z.f z.G z.U z.x z.hx
noncomputable abbrev JBStalkComparisonRoundOf (z : JBStalkComparisonOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  stalkPullbackHom z.C z.f z.G z.x ≫ stalkPullbackInv z.C z.f z.G z.x = 𝟙 (z.G.stalk (z.f z.x))

end
section
open TopCat.GlueData TopologicalSpace
structure JBOpenGluePairOf (E : Type) [TopologicalSpace E] where
  J : Type
  U : J → Opens E
  cover : ⋃ i, (U i : Set E) = Set.univ
  x : (ofOpenSubsets U).toGlueData.glued
  D : TopCat.GlueData.MkCore.{0}
  i : D.J
  j : D.J
  k : D.J
  p : D.U i
  q : D.U j
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBOpenGluePairPointOf (z : JBOpenGluePairOf E) : E :=
  openCoverGlueHomeo z.U z.cover z.x
noncomputable abbrev JBOpenGluePairImageOf (z : JBOpenGluePairOf E) : E :=
  fromOpenSubsetsGlue z.U z.x
noncomputable abbrev JBOpenGluePairEmbeddingOf (z : JBOpenGluePairOf E) : Prop :=
  Topology.IsOpenEmbedding (fromOpenSubsetsGlue z.U)
noncomputable abbrev JBOpenGluePairRangeOf (z : JBOpenGluePairOf E) : Prop :=
  Set.range (fromOpenSubsetsGlue z.U) = ⋃ i, (z.U i : Set E)
noncomputable abbrev JBOpenGluePairTripleOf (z : JBOpenGluePairOf E) : Prop :=
  (TopCat.GlueData.mk' z.D).t' z.i z.j z.k = z.D.t' z.i z.j z.k
noncomputable abbrev JBOpenGluePairEquivalentOf (z : JBOpenGluePairOf E) : Prop :=
  Equivalence (TopCat.GlueData.mk' z.D).Rel
noncomputable abbrev JBOpenGluePairRelOf (z : JBOpenGluePairOf E) : Prop :=
  let d := TopCat.GlueData.mk' z.D
  d.toGlueData.ι z.i z.p = d.toGlueData.ι z.j z.q ↔ d.Rel ⟨z.i,z.p⟩ ⟨z.j,z.q⟩
noncomputable abbrev JBOpenGluePairInjectiveOf (z : JBOpenGluePairOf E) : Prop :=
  Function.Injective ((TopCat.GlueData.mk' z.D).toGlueData.ι z.i)

end
section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
structure JBOpenSectionGlueOf where
  C : Type 1
  [hC : Category.{0} C]
  [hL : HasLimits.{0} C]
  D : AlgebraicGeometry.PresheafedSpace.GlueData.{0,1} C
  i : D.J
  j : D.J
  U : Opens (D.U i).carrier
  w : (limit (D.diagramOverOpen (i := i) U) ⟶ limit (D.diagramOverOpen (i := i) U)) → ℝ
noncomputable abbrev JBOpenSectionGluePointOf (z : JBOpenSectionGlueOf) : ℝ :=
  let _ := z.hC
  let _ := z.hL
  z.w (z.D.diagramOverOpenπ (i := z.i) z.U z.i ≫ z.D.ιInvAppπEqMap (i := z.i) z.U ≫ z.D.ιInvApp (i := z.i) z.U)
noncomputable abbrev JBOpenSectionGlueImageOf (z : JBOpenSectionGlueOf) : ℝ :=
  let _ := z.hC
  let _ := z.hL
  z.w (𝟙 (limit (z.D.diagramOverOpen (i := z.i) z.U)))
noncomputable abbrev JBOpenSectionGlueProjectionOf (z : JBOpenSectionGlueOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  z.D.diagramOverOpenπ (i := z.i) z.U z.i ≫ z.D.ιInvAppπEqMap (i := z.i) z.U ≫ z.D.ιInvApp (i := z.i) z.U ≫ z.D.diagramOverOpenπ (i := z.i) z.U z.j = z.D.diagramOverOpenπ (i := z.i) z.U z.j
noncomputable abbrev JBOpenSectionGlueComponentOf (z : JBOpenSectionGlueOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  z.D.ιInvAppπApp (i := z.i) z.U (WalkingMultispan.right z.j) = z.D.opensImagePreimageMap z.i z.j z.U
noncomputable abbrev JBOpenSectionGlueFirstOf (z : JBOpenSectionGlueOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  z.D.ιInvApp (i := z.i) z.U ≫ z.D.diagramOverOpenπ (i := z.i) z.U z.i = (z.D.U z.i).presheaf.map (eqToHom (z.D.ιInvApp_π (i := z.i) z.U).choose)
noncomputable abbrev JBOpenSectionGlueOverlapOf (z : JBOpenSectionGlueOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  Nonempty (IsLimit (z.D.toGlueData.vPullbackCone z.i z.j))
noncomputable abbrev JBOpenSectionGlueEmbeddingOf (z : JBOpenSectionGlueOf) : Prop :=
  let _ := z.hC
  let _ := z.hL
  Topology.IsOpenEmbedding (z.D.toGlueData.ι z.i).base

end
section
open CategoryTheory CategoryTheory.Limits
structure JBLocalGlueMapsOf where
  D : AlgebraicGeometry.LocallyRingedSpace.GlueData.{0}
  i : D.J
  j : D.J
  w : ((D.U i).toSheafedSpace ⟶ D.toGlueData.glued.toSheafedSpace) → ℝ
noncomputable abbrev JBLocalGlueMapsPointOf (z : JBLocalGlueMapsOf) : ℝ :=
  z.w (z.D.toSheafedSpaceGlueData.toGlueData.ι z.i ≫ z.D.isoSheafedSpace.inv)
noncomputable abbrev JBLocalGlueMapsImageOf (z : JBLocalGlueMapsOf) : ℝ :=
  z.w (z.D.toGlueData.ι z.i).toShHom
noncomputable abbrev JBLocalGlueMapsOverlapOf (z : JBLocalGlueMapsOf) : Prop :=
  Nonempty (IsLimit (z.D.toGlueData.vPullbackCone z.i z.j))
noncomputable abbrev JBLocalGlueMapsRoundOf (z : JBLocalGlueMapsOf) : Prop :=
  z.D.isoSheafedSpace.hom ≫ z.D.isoSheafedSpace.inv = 𝟙 _
noncomputable abbrev JBLocalGlueMapsUnderlyingOf (z : JBLocalGlueMapsOf) : Prop :=
  let s := z.D.toSheafedSpaceGlueData
  s.toPresheafedSpaceGlueData.toGlueData.ι z.j ≫ s.isoPresheafedSpace.inv = (s.toGlueData.ι z.j).hom
noncomputable abbrev JBLocalGlueMapsSheafOf (z : JBLocalGlueMapsOf) : Prop :=
  Nonempty (IsLimit (z.D.toSheafedSpaceGlueData.toGlueData.vPullbackCone z.i z.j))
noncomputable abbrev JBLocalGlueMapsPresheafOf (z : JBLocalGlueMapsOf) : Prop :=
  Nonempty (IsLimit (z.D.toSheafedSpaceGlueData.toPresheafedSpaceGlueData.toGlueData.vPullbackCone z.i z.j))

end
section
open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
structure JBSheafImmersionOf where
  C : Type 1
  [hC : Category.{0} C]
  X : SheafedSpace.{1,0,0} C
  Y : SheafedSpace.{1,0,0} C
  f : X ⟶ Y
  hf : SheafedSpace.IsOpenImmersion f
  U : Opens X
  w : C → ℝ
noncomputable abbrev JBSheafImmersionPointOf (z : JBSheafImmersionOf) : ℝ :=
  let _ := z.hC
  z.w (SheafedSpace.Γ.obj (op z.X))
noncomputable abbrev JBSheafImmersionImageOf (z : JBSheafImmersionOf) : ℝ :=
  let _ := z.hC
  z.w (z.X.sheaf.obj.obj (op ⊤))
noncomputable abbrev JBSheafImmersionForgetOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  SheafedSpace.forgetToPresheafedSpace.map z.f = z.f.hom
noncomputable abbrev JBSheafImmersionTopOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  (SheafedSpace.forget z.C).map z.f = z.f.hom.base
noncomputable abbrev JBSheafImmersionUnitOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  (SheafedSpace.unit (z.X : TopCat) : TopCat) = (z.X : TopCat)
noncomputable abbrev JBSheafImmersionRestrictOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  z.X.restrictTopIso.inv ≫ z.X.restrictTopIso.hom = 𝟙 z.X
noncomputable abbrev JBSheafImmersionOpenOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  let _ := z.hf
  (SheafedSpace.IsOpenImmersion.isoRestrict z.f).hom ≫ z.Y.ofRestrict z.hf.base_open = z.f
noncomputable abbrev JBSheafImmersionUnderlyingOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  let _ := z.hf
  PresheafedSpace.IsOpenImmersion.toSheafedSpace z.Y z.f.hom = z.X
noncomputable abbrev JBSheafImmersionBaseMapOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  let _ := z.hf
  (PresheafedSpace.IsOpenImmersion.toSheafedSpaceHom z.Y z.f.hom).hom.base = z.f.hom.base
noncomputable abbrev JBSheafImmersionInvOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  let _ := z.hf
  SheafedSpace.IsOpenImmersion.invApp z.f z.U = PresheafedSpace.IsOpenImmersion.invApp z.f.hom z.U
noncomputable abbrev JBSheafImmersionImageOpenOf (z : JBSheafImmersionOf) : Prop :=
  let _ := z.hC
  let _ := z.hf
  ((SheafedSpace.IsOpenImmersion.opensFunctor z.f).obj z.U : Set z.Y) = z.f.hom.base '' (z.U : Set z.X)

end
section
open CategoryTheory AlgebraicGeometry
structure JBLocalComparisonOf where
  X : LocallyRingedSpace.{0}
  Y : LocallyRingedSpace.{0}
  Z : LocallyRingedSpace.{0}
  f : X ⟶ Y
  g : Y ⟶ Z
  e : X.toSheafedSpace ≅ Z.toSheafedSpace
  w : (X.toSheafedSpace ⟶ Z.toSheafedSpace) → ℝ
noncomputable abbrev JBLocalComparisonPointOf (z : JBLocalComparisonOf) : ℝ :=
  z.w (LocallyRingedSpace.comp z.f z.g).toShHom
noncomputable abbrev JBLocalComparisonImageOf (z : JBLocalComparisonOf) : ℝ :=
  z.w (z.f.toShHom ≫ z.g.toShHom)
noncomputable abbrev JBLocalComparisonForgetOf (z : JBLocalComparisonOf) : Prop :=
  LocallyRingedSpace.forgetToSheafedSpace.map z.f = z.f.toShHom
noncomputable abbrev JBLocalComparisonIdentityOf (z : JBLocalComparisonOf) : Prop :=
  (LocallyRingedSpace.id z.X).toHom = PresheafedSpace.id z.X.toPresheafedSpace
noncomputable abbrev JBLocalComparisonCompositeOf (z : JBLocalComparisonOf) : Prop :=
  (PresheafedSpace.comp z.f.toHom z.g.toHom).toPshHom = (z.f ≫ z.g).toHom
noncomputable abbrev JBLocalComparisonUpgradeOf (z : JBLocalComparisonOf) : Prop :=
  (LocallyRingedSpace.isoOfSheafedSpaceIso z.e).hom.toShHom = z.e.hom
noncomputable abbrev JBLocalComparisonMapOf (z : JBLocalComparisonOf) : Prop :=
  (LocallyRingedSpace.isoOfSheafedSpaceIso z.e).inv = LocallyRingedSpace.homOfSheafedSpaceHomOfIsIso z.e.inv
noncomputable abbrev JBLocalComparisonInverseOf (z : JBLocalComparisonOf) : Prop :=
  LocallyRingedSpace.homOfSheafedSpaceHomOfIsIso z.e.hom ≫ LocallyRingedSpace.homOfSheafedSpaceHomOfIsIso z.e.inv = 𝟙 z.X

end
section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
structure JBLocalParallelOf where
  X : LocallyRingedSpace.{0}
  Y : LocallyRingedSpace.{0}
  f : X ⟶ Y
  g : X ⟶ Y
  hf : LocallyRingedSpace.IsOpenImmersion f
  w : (X ⟶ (LocallyRingedSpace.coequalizerCofork f g).pt) → ℝ
noncomputable abbrev JBLocalParallelPointOf (z : JBLocalParallelOf) : ℝ :=
  z.w (z.f ≫ (LocallyRingedSpace.coequalizerCofork z.f z.g).π)
noncomputable abbrev JBLocalParallelImageOf (z : JBLocalParallelOf) : ℝ :=
  z.w (z.g ≫ (LocallyRingedSpace.coequalizerCofork z.f z.g).π)
noncomputable abbrev JBLocalParallelCoforkOf (z : JBLocalParallelOf) : Prop :=
  Nonempty (IsColimit (LocallyRingedSpace.coequalizerCofork z.f z.g))
noncomputable abbrev JBLocalParallelDiagramOf (z : JBLocalParallelOf) : Prop :=
  let d := parallelPair z.f.toHom.toPshHom z.g.toHom.toPshHom
  (PresheafedSpace.colimit d).presheaf = limit (PresheafedSpace.pushforwardDiagramToColimit d).leftOp
noncomputable abbrev JBLocalParallelPullbackOf (z : JBLocalParallelOf) : Prop :=
  let _ := z.hf
  Nonempty (IsLimit (LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g))
noncomputable abbrev JBLocalParallelUnderlyingOf (z : JBLocalParallelOf) : Prop :=
  let _ := z.hf
  Nonempty (IsLimit (PresheafedSpace.IsOpenImmersion.pullbackConeOfLeft z.f.toHom z.g.toHom))
noncomputable abbrev JBLocalParallelCommuteOf (z : JBLocalParallelOf) : Prop :=
  let _ := z.hf
  let p := LocallyRingedSpace.IsOpenImmersion.pullbackConeOfLeft z.f z.g
  p.fst ≫ z.f = p.snd ≫ z.g

end
section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf TopCat.Presheaf.presieveOfCovering
structure JBSheafBasisOf where
  C : Type 1
  [hC : Category.{0} C]
  X : TopCat.{0}
  J : Type
  B : J → Opens X
  basis : Opens.IsBasis (Set.range B)
  i : J
  F : X.Presheaf C
  G : X.Sheaf C
  u : F ⟶ G.obj
  V : Opens X
  empty : V = ⊥
  w : Opens X → ℝ
noncomputable abbrev JBSheafBasisPointOf (z : JBSheafBasisOf) : ℝ :=
  z.w (homOfIndex z.B z.i).1
noncomputable abbrev JBSheafBasisImageOf (z : JBSheafBasisOf) : ℝ :=
  z.w (z.B z.i)
noncomputable abbrev JBSheafBasisIndexOf (z : JBSheafBasisOf) : Prop :=
  z.B z.i = z.B (indexOfHom z.B (homOfIndex z.B z.i))
noncomputable abbrev JBSheafBasisCoverOf (z : JBSheafBasisOf) : Prop :=
  Sieve.generate (presieveOfCovering z.B) ∈ Opens.grothendieckTopology z.X (iSup z.B)
noncomputable abbrev JBSheafBasisRecoverOf (z : JBSheafBasisOf) : Prop :=
  let _ := z.hC
  let e := TopCat.Sheaf.restrictHomEquivHom z.F z.G z.basis
  e (e.symm z.u) = z.u
noncomputable abbrev JBSheafBasisEmptyOf (z : JBSheafBasisOf) : Prop :=
  let _ := z.hC
  Nonempty (IsTerminal (z.G.obj.obj (op ⊥)))
noncomputable abbrev JBSheafBasisMarkedOf (z : JBSheafBasisOf) : Prop :=
  let _ := z.hC
  Nonempty (IsTerminal (z.G.obj.obj (op z.V)))
noncomputable abbrev JBSheafBasisLocalOf (z : JBSheafBasisOf) : Prop :=
  let _ := z.hC
  let g : (TopCat.of (z.B z.i)).Sheaf z.C := ((z.B z.i).sheafRestrict (C := z.C)).obj z.G
  Nonempty (IsTerminal (g.obj.obj (op ⊥)))

end
section
open Metric.Snowflaking
structure JBSnowMetricOf (E : Type) [MetricSpace E] where
  a : ℝ
  pos : 0 < a
  le : a ≤ 1
  x : E
  y : E
  p : Metric.Snowflaking E a pos le
  w : E → ℝ
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBSnowMetricPointOf (z : JBSnowMetricOf E) : ℝ :=
  dist (toSnowflaking z.x : Metric.Snowflaking E z.a z.pos z.le) (toSnowflaking z.y)
noncomputable abbrev JBSnowMetricImageOf (z : JBSnowMetricOf E) : ℝ :=
  dist z.x z.y ^ z.a
noncomputable abbrev JBSnowMetricReverseOf (z : JBSnowMetricOf E) : Prop :=
  dist (ofSnowflaking z.p) z.y = dist z.p (toSnowflaking z.y) ^ z.a⁻¹
noncomputable abbrev JBSnowMetricRoundOf (z : JBSnowMetricOf E) : Prop :=
  ofSnowflaking (toSnowflaking z.x : Metric.Snowflaking E z.a z.pos z.le) = z.x
noncomputable abbrev JBSnowMetricRuleOf (z : JBSnowMetricOf E) : ℝ :=
  casesOn_toSnowflaking (motive := fun _ => ℝ) z.w z.p
noncomputable abbrev JBSnowMetricBaseOf (z : JBSnowMetricOf E) : ℝ :=
  z.w (ofSnowflaking z.p)
noncomputable abbrev JBSnowMetricHomeoOf (z : JBSnowMetricOf E) : Prop :=
  Metric.Snowflaking.homeomorph z.p = ofSnowflaking z.p
noncomputable abbrev JBSnowMetricUniformOf (z : JBSnowMetricOf E) : Prop :=
  Metric.Snowflaking.uniformEquiv z.p = Metric.Snowflaking.homeomorph z.p

end
section
open scoped Manifold ContDiff
structure JBSingularCycleOf (E : Type) [TopologicalSpace E] where
  d : ℕ
  k : ℕ∞ω
  s : SingularManifold.{0} E k 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  a : s.M
  u : C(E,E)
  v : C(s.M,s.M)
  t : SingularManifold.{0} E k 𝓘(ℝ, EuclideanSpace ℝ (Fin d))
  he : IsEmpty t.M
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSingularCyclePointOf (z : JBSingularCycleOf E) : E :=
  (z.s.map z.u.continuous).f z.a
noncomputable abbrev JBSingularCycleImageOf (z : JBSingularCycleOf E) : E :=
  z.u (z.s.f z.a)
noncomputable abbrev JBSingularCyclePreOf (z : JBSingularCycleOf E) : Prop :=
  (z.s.comap z.v.continuous).f z.a = z.s.f (z.v z.a)
noncomputable abbrev JBSingularCycleCombinedOf (z : JBSingularCycleOf E) : Prop :=
  ((z.s.comap z.v.continuous).map z.u.continuous).f z.a = ((z.s.map z.u.continuous).comap z.v.continuous).f z.a
noncomputable abbrev JBSingularCycleEmptyOf (z : JBSingularCycleOf E) : Prop :=
  let _ := z.he
  IsEmpty (SingularManifold.empty E z.t.M 𝓘(ℝ, EuclideanSpace ℝ (Fin z.d)) (k := z.k)).M
noncomputable abbrev JBSingularCycleSumOf (z : JBSingularCycleOf E) : Prop :=
  (z.s.sum z.t).f (Sum.inl z.a) = z.s.f z.a
noncomputable abbrev JBSingularCycleUnitOf (z : JBSingularCycleOf E) : Prop :=
  (SingularManifold.toPUnit.{0,0,0,0} z.s.M 𝓘(ℝ, EuclideanSpace ℝ (Fin z.d)) (k := z.k)).f z.a = PUnit.unit
noncomputable abbrev JBSingularCycleProductOf (z : JBSingularCycleOf E) : Prop :=
  let p := SingularManifold.toPUnit.{0,0,0,0} z.s.M 𝓘(ℝ, EuclideanSpace ℝ (Fin z.d)) (k := z.k)
  (SingularManifold.prod.{0,0,0,0,0,0,0,0,0} p p).M = (z.s.M × z.s.M)

end
section
open scoped Manifold ContDiff
structure JBPartialDiffeoOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ∞ω
  hn : n ≠ 0
  f : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E n
  g : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) E E n
  x : E
  hx : x ∈ f.source
  hy : f x ∈ g.source
  v : TangentSpace 𝓘(ℝ, E) x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPartialDiffeoPointOf (z : JBPartialDiffeoOf E) : E :=
  (z.f.trans z.g) z.x
noncomputable abbrev JBPartialDiffeoImageOf (z : JBPartialDiffeoOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBPartialDiffeoHomeoOf (z : JBPartialDiffeoOf E) : Prop :=
  z.f.toOpenPartialHomeomorph z.x = z.f z.x
noncomputable abbrev JBPartialDiffeoRecoverOf (z : JBPartialDiffeoOf E) : Prop :=
  z.f.symm (z.f z.x) = z.x
noncomputable abbrev JBPartialDiffeoLocalOf (z : JBPartialDiffeoOf E) : Prop :=
  IsLocalDiffeomorphOn 𝓘(ℝ, E) 𝓘(ℝ, E) z.n z.f z.f.source
noncomputable abbrev JBPartialDiffeoForwardOf (z : JBPartialDiffeoOf E) : Prop :=
  (PartialDiffeomorph.isLocalDiffeomorphAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) z.n z.f z.hx).mfderivToContinuousLinearEquiv z.hn z.v = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) z.f z.x z.v
noncomputable abbrev JBPartialDiffeoInverseOf (z : JBPartialDiffeoOf E) : Prop :=
  ((PartialDiffeomorph.isLocalDiffeomorphAt (modelWithCornersSelf ℝ E) (modelWithCornersSelf ℝ E) z.n z.f z.hx).mfderivToContinuousLinearEquiv z.hn).symm (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) z.f z.x z.v) = z.v

end
section
open Besicovitch
structure JBBallSelectionOf (E : Type) [MetricSpace E] where
  B : Type
  [hB : Nonempty B]
  p : TauPackage B E
  b : B
  N : ℕ
  exclude : IsEmpty (SatelliteConfig E N p.τ)
  i : Ordinal.{0}
  hi : i < p.lastStep
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBBallSelectionPointOf (z : JBBallSelectionOf E) : E :=
  (unitBallPackage E).c (z.p.c z.b)
noncomputable abbrev JBBallSelectionImageOf (z : JBBallSelectionOf E) : E :=
  z.p.c z.b
noncomputable abbrev JBBallSelectionUnionOf (z : JBBallSelectionOf E) : Prop :=
  let _ := z.hB
  z.p.c z.b ∈ z.p.iUnionUpTo z.p.lastStep
noncomputable abbrev JBBallSelectionInclusionOf (z : JBBallSelectionOf E) : Prop :=
  let _ := z.hB
  z.p.iUnionUpTo z.i ⊆ z.p.iUnionUpTo z.p.lastStep
noncomputable abbrev JBBallSelectionChoiceOf (z : JBBallSelectionOf E) : Prop :=
  let _ := z.hB
  z.p.c (z.p.index z.i) ∉ z.p.iUnionUpTo z.i ∧ z.p.R z.i ≤ z.p.τ * z.p.r (z.p.index z.i)
noncomputable abbrev JBBallSelectionRadiusOf (z : JBBallSelectionOf E) : Prop :=
  let _ := z.hB
  0 < z.p.r (z.p.index z.i)
noncomputable abbrev JBBallSelectionColorOf (z : JBBallSelectionOf E) : Prop :=
  let _ := z.hB
  z.p.color z.i < z.N

end
section
structure JBRootIntegralOf where
  n : ℕ
  M : ModuleCat.{0} ℝ
  N : ModuleCat.{0} ℝ
  P : RootPairing (Fin n) ℝ M N
  [h : P.IsRootSystem]
  [hi : P.IsValuedIn ℤ]
  B : P.Base
  e : P.Equiv P
  i : B.support
  j : Fin n
  w : M → ℝ
noncomputable abbrev JBRootIntegralPointOf (z : JBRootIntegralOf) : ℝ :=
  let _ := z.h
  z.w (z.B.toWeightBasis z.i)
noncomputable abbrev JBRootIntegralImageOf (z : JBRootIntegralOf) : ℝ :=
  z.w (z.P.root z.i)
noncomputable abbrev JBRootIntegralDualOf (z : JBRootIntegralOf) : Prop :=
  let _ := z.h
  z.B.toCoweightBasis z.i = z.P.coroot z.i
noncomputable abbrev JBRootIntegralIntegralOf (z : JBRootIntegralOf) : Prop :=
  (z.B.toWeightBasisInt z.i : z.M) = z.P.root z.i
noncomputable abbrev JBRootIntegralFlipOf (z : JBRootIntegralOf) : Prop :=
  z.B.flip.support = z.B.support
noncomputable abbrev JBRootIntegralPushOf (z : JBRootIntegralOf) : Prop :=
  (z.B.map z.e).support = z.B.support.image z.e.indexEquiv
noncomputable abbrev JBRootIntegralIndexOf (z : JBRootIntegralOf) : Prop :=
  let e := z.B.supportMapEquiv z.e
  e.symm (e z.i) = z.i
noncomputable abbrev JBRootIntegralRootOf (z : JBRootIntegralOf) : Prop :=
  let _ := z.hi
  z.P.root'In ℤ z.i (z.P.corootSpanMem ℤ z.j) = z.P.pairingIn ℤ z.i z.j
noncomputable abbrev JBRootIntegralCorootOf (z : JBRootIntegralOf) : Prop :=
  let _ := z.hi
  z.P.coroot'In ℤ z.i (z.P.rootSpanMem ℤ z.j) = z.P.pairingIn ℤ z.j z.i
noncomputable abbrev JBRootIntegralCoxeterOf (z : JBRootIntegralOf) : Prop :=
  let _ := z.hi
  z.P.coxeterWeightIn ℤ z.i z.j = z.P.pairingIn ℤ z.i z.j * z.P.pairingIn ℤ z.j z.i

end
section
open Simplicial CategoryTheory Opposite
structure JBInnerHornEdgesOf where
  n : ℕ
  i : Fin (n+4)
  hin : 0 < i
  hout : i < Fin.last (n+3)
  j : Fin (n+4)
  ne : j ≠ i
  k : Fin (n+2)
  w : Fin (n+4) → ℝ
noncomputable abbrev JBInnerHornEdgesPointOf (z : JBInnerHornEdgesOf) : ℝ :=
  z.w ((SSet.horn.primitiveEdge.{0} z.hin z.hout z.k.castSucc).val 0)
noncomputable abbrev JBInnerHornEdgesImageOf (z : JBInnerHornEdgesOf) : ℝ :=
  z.w z.k.castSucc.castSucc
noncomputable abbrev JBInnerHornEdgesEdgeOf (z : JBInnerHornEdgesOf) : Prop :=
  SSet.horn.primitiveEdge.{0} z.hin z.hout z.k.castSucc = SSet.horn.edge₃ (z.n+3) z.i z.k.castSucc.castSucc z.k.castSucc.succ (Fin.castSucc_le_succ z.k.castSucc) (by omega)
noncomputable abbrev JBInnerHornEdgesDimensionOf (z : JBInnerHornEdgesOf) : Prop :=
  SSet.horn.edge.{0} (z.n+3) z.i z.k.castSucc.castSucc z.k.castSucc.succ (Fin.castSucc_le_succ z.k.castSucc) (Finset.card_le_three.trans (by omega)) = SSet.horn.edge₃ (z.n+3) z.i z.k.castSucc.castSucc z.k.castSucc.succ (Fin.castSucc_le_succ z.k.castSucc) (by omega)
noncomputable abbrev JBInnerHornEdgesTriangleOf (z : JBInnerHornEdgesOf) : Prop :=
  (SSet.horn.primitiveTriangle.{0} z.i z.hin z.hout z.k.val z.k.isLt).val 0 = (SSet.horn.primitiveEdge.{0} z.hin z.hout z.k.castSucc).val 0
noncomputable abbrev JBInnerHornEdgesMiddleOf (z : JBInnerHornEdgesOf) : Prop :=
  (SSet.horn.primitiveTriangle.{0} z.i z.hin z.hout z.k.val z.k.isLt).val 1 = (SSet.horn.primitiveEdge.{0} z.hin z.hout z.k.castSucc).val 1
noncomputable abbrev JBInnerHornEdgesConstantOf (z : JBInnerHornEdgesOf) : Prop :=
  (SSet.horn.const.{0} (z.n+1) z.i z.j (op ⦋2⦌)).val 2 = z.j
noncomputable abbrev JBInnerHornEdgesFaceOf (z : JBInnerHornEdgesOf) : Prop :=
  SSet.horn.faceι.{0} z.i z.j z.ne ≫ (SSet.horn (z.n+3) z.i).ι = (SSet.stdSimplex.face {z.j}ᶜ).ι

end
section
open CategoryTheory CategoryTheory.Limits Opposite SimplexCategory
open scoped Simplicial
open SSet.StrictSegal.isPointwiseRightKanExtensionAt
structure JBSegalLiftOf where
  X : SSet.{0}
  h : SSet.StrictSegal X
  n : ℕ
  s : Cone (StructuredArrow.proj (op ⦋n⦌) (SimplexCategory.Truncated.inclusion 2).op ⋙
      (SimplexCategory.Truncated.inclusion 2).op ⋙ X)
  x : s.pt
  f : ⦋1⦌ ⟶ ⦋n⦌
  w : X _⦋1⦌ → ℝ
  C : Cat.{0,0}
noncomputable abbrev JBSegalLiftPointOf (z : JBSegalLiftOf) : ℝ :=
  z.w (z.X.map z.f.op (SSet.StrictSegal.isPointwiseRightKanExtensionAt.lift z.h z.s z.x))
noncomputable abbrev JBSegalLiftImageOf (z : JBSegalLiftOf) : ℝ :=
  z.w (z.s.π.app (strArrowMk₂ z.f) z.x)
noncomputable abbrev JBSegalLiftLimitOf (z : JBSegalLiftOf) : Prop :=
  Nonempty ((SSet.Truncated.rightExtensionInclusion z.X 2).IsPointwiseRightKanExtensionAt (op ⦋z.n⦌))
noncomputable abbrev JBSegalLiftKanOf (z : JBSegalLiftOf) : Prop :=
  Nonempty ((SSet.Truncated.rightExtensionInclusion z.X 2).IsPointwiseRightKanExtension)
noncomputable abbrev JBSegalLiftCoskOf (z : JBSegalLiftOf) : Prop :=
  SimplicialObject.IsCoskeletal z.X 2
noncomputable abbrev JBSegalLiftNerveOf (z : JBSegalLiftOf) : Prop :=
  let e := CategoryTheory.Nerve.cosk₂Iso.app z.C
  e.hom ≫ e.inv = 𝟙 _
noncomputable abbrev JBSegalLiftTargetOf (z : JBSegalLiftOf) : Prop :=
  let e := CategoryTheory.Nerve.cosk₂Iso.app z.C
  e.inv ≫ e.hom = 𝟙 _

end
section
open CategoryTheory AlgebraicGeometry
structure JBSheafChangeOf where
  X : SheafedSpace.{1,0,0} (Type)
  Y : SheafedSpace.{1,0,0} (Type)
  e : (X : TopCat) ≅ (Y : TopCat)
  a : (TopCat.Presheaf.pushforward (Type) e.hom).obj X.presheaf ≅ Y.presheaf
  w : ((X : TopCat) ⟶ (Y : TopCat)) → ℝ
noncomputable abbrev JBSheafChangePointOf (z : JBSheafChangeOf) : ℝ :=
  let i := PresheafedSpace.isoOfComponents (X := z.X.toPresheafedSpace) (Y := z.Y.toPresheafedSpace) z.e z.a
  z.w i.hom.base
noncomputable abbrev JBSheafChangeImageOf (z : JBSheafChangeOf) : ℝ :=
  z.w z.e.hom
noncomputable abbrev JBSheafChangeProjectionOf (z : JBSheafChangeOf) : Prop :=
  let i := PresheafedSpace.isoOfComponents (X := z.X.toPresheafedSpace) (Y := z.Y.toPresheafedSpace) z.e z.a
  (PresheafedSpace.sheafIsoOfIso i).hom = z.a.inv
noncomputable abbrev JBSheafChangePushOf (z : JBSheafChangeOf) : Prop :=
  (TopCat.Sheaf.pushforwardForgetIso (Type) z.e.hom).hom.app z.X.sheaf = 𝟙 _
noncomputable abbrev JBSheafChangePullOf (z : JBSheafChangeOf) : Prop :=
  let i := (TopCat.Sheaf.pullbackIso (Type) z.e.hom).app z.Y.sheaf
  i.hom ≫ i.inv = 𝟙 _
noncomputable abbrev JBSheafChangeRestrictOf (z : JBSheafChangeOf) : Prop :=
  let h : Topology.IsOpenEmbedding z.e.hom := (TopCat.homeoOfIso z.e).isOpenEmbedding
  let i := (h.sheafPullbackIso (Type)).app z.Y.sheaf
  i.inv ≫ i.hom = 𝟙 ((h.sheafPullback (Type)).obj z.Y.sheaf)
noncomputable abbrev JBSheafChangeAdjOf (z : JBSheafChangeOf) : Prop :=
  let f := TopCat.Sheaf.pullback (Type) z.e.hom
  let a := TopCat.Sheaf.pullbackPushforwardAdjunction (Type) z.e.hom
  f.map (a.unit.app z.Y.sheaf) ≫ a.counit.app (f.obj z.Y.sheaf) = 𝟙 _

end
section ComparisonAcrossInverseFunctors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmpAcrossQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  H : D ≌ E
  F : C ⥤ E
  G : C ⥤ D
  i : F ≅ G ⋙ H.functor
abbrev JFCmpAcrossQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmpAcrossQData C
open Classical in
noncomputable abbrev JFCmpAcrossQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmpAcrossQInputOf C) : Prop := letI := S.d; letI := S.e; (Iso.compInverseIso S.i).symm = Iso.isoCompInverse S.i.symm
end ComparisonAcrossInverseFunctors
section InverseEquivalenceRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInvEquRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ≌ D
  H : C ≌ D
  i : G.functor ≅ H.functor
abbrev JFInvEquRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInvEquRecQData C
open Classical in
noncomputable abbrev JFInvEquRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInvEquRecQInputOf C) : Prop := letI := S.d; Iso.isoFunctorOfIsoInverse (Iso.isoInverseOfIsoFunctor S.i) = S.i
end InverseEquivalenceRecovery
section MonoidalOppositeIsoRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonOppIsoRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  i : X ≅ Y
abbrev JFMonOppIsoRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonOppIsoRecQData C
open Classical in
noncomputable abbrev JFMonOppIsoRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonOppIsoRecQInputOf C) : S.X ⟶ S.Y := S.i.mop.unmop.hom
open Classical in
noncomputable abbrev JFMonOppIsoRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonOppIsoRecQInputOf C) : S.X ⟶ S.Y := S.i.hom
end MonoidalOppositeIsoRecovery
section OppositeBicategoryIsoRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOppBicIsoRecQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  i : f ≅ g
abbrev JFOppBicIsoRecQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOppBicIsoRecQData C
open Classical in
noncomputable abbrev JFOppBicIsoRecQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOppBicIsoRecQInputOf C) : Prop := S.i.op2.unop2 = S.i
end OppositeBicategoryIsoRecovery
section FilteredTripleEqualizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiltTriEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : IsFiltered C]
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  h : X ⟶ Y
abbrev JFFiltTriEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiltTriEqQData C
open Classical in
noncomputable abbrev JFFiltTriEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiltTriEqQInputOf C) : Prop := letI := S.t; let k : S.Y ⟶ IsFiltered.coeq₃ S.f S.g S.h := IsFiltered.coeq₃Hom S.f S.g S.h; S.f ≫ k = S.g ≫ k ∧ S.g ≫ k = S.h ≫ k
end FilteredTripleEqualizations
section KaroubiExtensionRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKarExtReQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Idempotents.Karoubi C ⥤ Idempotents.Karoubi D
abbrev JFKarExtReQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarExtReQData C
open Classical in
noncomputable abbrev JFKarExtReQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarExtReQInputOf C) : Prop := letI := S.d; (Idempotents.karoubiUniversal₁ C S.D).inverse.obj S.F = Idempotents.toKaroubi C ⋙ S.F
end KaroubiExtensionRestriction
section KaroubiDifferentialComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKarDfCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  I : Type
  c : ComplexShape I
  P : Idempotents.Karoubi (HomologicalComplex C c)
  i : I
  j : I
abbrev JFKarDfCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarDfCpQData C
open Classical in
noncomputable abbrev JFKarDfCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarDfCpQInputOf C) : Prop := letI := S.p; (((Idempotents.karoubiHomologicalComplexEquivalence C S.c).functor.obj S.P).d S.i S.j).f = S.P.p.f S.i ≫ S.P.X.d S.i S.j
end KaroubiDifferentialComponents
section InjectiveComparisonQuotient
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInjCpQuQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [r : HasInjectiveResolutions C]
  X : C
  I : InjectiveResolution X
abbrev JFInjCpQuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInjCpQuQData C
open Classical in
noncomputable abbrev JFInjCpQuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInjCpQuQInputOf C) : Prop := letI := S.a; letI := S.r; S.I.iso.hom = (HomotopyCategory.quotient C (ComplexShape.up ℕ)).map (InjectiveResolution.homotopyEquiv (injectiveResolution S.X) S.I).hom
end InjectiveComparisonQuotient
section FreeGroupoidAdjunctionRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFreeGpAdResQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Grpd.{0,0}
  F : Grpd.free.obj (Cat.of C) ⟶ D
abbrev JFFreeGpAdResQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFreeGpAdResQData C
open Classical in
noncomputable abbrev JFFreeGpAdResQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFreeGpAdResQInputOf C) : Prop := ((Grpd.freeForgetAdjunction.homEquiv (Cat.of C) S.D) S.F).toFunctor = FreeGroupoid.of C ⋙ S.F
end FreeGroupoidAdjunctionRestriction
section TransportedGradingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrGrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  e : I ≃ J
  X : GradedObject I C
  j : J
abbrev JFTrGrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrGrVQData C
open Classical in
noncomputable abbrev JFTrGrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrGrVQInputOf C) : Prop := (GradedObject.comapEquiv C S.e).functor.obj S.X S.j = S.X (S.e.symm S.j)
end TransportedGradingValues
section GradingCofanComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrCoCompQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  p : I → J
  X : GradedObject I C
  [h : X.HasMap p]
  j : J
  c : X.CofanMapObjFun p j
  t : Limits.IsColimit c
  i : I
  e : p i = j
abbrev JFGrCoCompQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrCoCompQData C
open Classical in
noncomputable abbrev JFGrCoCompQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrCoCompQInputOf C) : Prop := letI := S.h; S.c.inj ⟨S.i, S.e⟩ ≫ (GradedObject.CofanMapObjFun.iso S.t).hom = S.X.ιMapObj S.p S.i S.j S.e
end GradingCofanComparisons
section SubcanonicalLiftedComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSubLiftCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : J.Subcanonical]
  X : Cᵒᵖ
  F : Sheaf J (Type 0)
abbrev JFSubLiftCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSubLiftCmpQData C
open Classical in
noncomputable abbrev JFSubLiftCmpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSubLiftCmpQInputOf C) : Prop := letI := S.h; (S.J.uliftYonedaOpCompCoyoneda.app S.X).app S.F = (S.J.uliftYonedaEquiv.trans Equiv.ulift.symm).toIso
end SubcanonicalLiftedComparisons
section FiberElementFunctorArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFibEltArrQData (C : Type) [Leanify.Types.SmallCategory C] where
  N : Type
  [n : Leanify.Types.SmallCategory N]
  [a : InitiallySmall.{0} N]
  p : N ⥤ C
  X : N
  Y : N
  f : X ⟶ Y
abbrev JFFibEltArrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFibEltArrQData C
open Classical in
noncomputable abbrev JFFibEltArrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFibEltArrQInputOf C) : Prop := letI := S.n; letI := S.a; ((GrothendieckTopology.Point.ofIsCofiltered.functor.{0} S.p).map S.f).1 = S.p.map S.f
end FiberElementFunctorArrows
section GradedLeftUnitorNaturality
open CategoryTheory CategoryTheory.Limits Opposite
open Limits MonoidalCategory GradedObject.Monoidal
structure JFGradLUnNaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [a : HasInitial C]
  [t : ∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).flip.obj X)]
  I : Type
  [h : AddMonoid I]
  [e : DecidableEq I]
  X : GradedObject I C
  Y : GradedObject I C
  f : X ⟶ Y
abbrev JFGradLUnNaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGradLUnNaQData C
open Classical in
noncomputable abbrev JFGradLUnNaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGradLUnNaQInputOf C) : Prop := letI := S.m; letI := S.a; letI := S.t; letI := S.h; letI := S.e; tensorHom (𝟙 GradedObject.Monoidal.tensorUnit) S.f ≫ (GradedObject.Monoidal.leftUnitor S.Y).hom = (GradedObject.Monoidal.leftUnitor S.X).hom ≫ S.f
end GradedLeftUnitorNaturality
section GradedRightUnitorNaturality
open CategoryTheory CategoryTheory.Limits Opposite
open Limits MonoidalCategory GradedObject.Monoidal
structure JFGradRUnNaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [a : HasInitial C]
  [t : ∀ X, PreservesColimit (Functor.empty.{0} C) ((curriedTensor C).obj X)]
  I : Type
  [h : AddMonoid I]
  [e : DecidableEq I]
  X : GradedObject I C
  Y : GradedObject I C
  f : X ⟶ Y
abbrev JFGradRUnNaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGradRUnNaQData C
open Classical in
noncomputable abbrev JFGradRUnNaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGradRUnNaQInputOf C) : Prop := letI := S.m; letI := S.a; letI := S.t; letI := S.h; letI := S.e; tensorHom S.f (𝟙 GradedObject.Monoidal.tensorUnit) ≫ (GradedObject.Monoidal.rightUnitor S.Y).hom = (GradedObject.Monoidal.rightUnitor S.X).hom ≫ S.f
end GradedRightUnitorNaturality
section BinaryFanLeftUnitMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiFaLeftUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  s : Limits.Cone (Functor.empty.{0} C)
  P : Limits.IsLimit s
  X : C
  t : Limits.BinaryFan s.pt X
  Q : Limits.IsLimit t
abbrev JFBiFaLeftUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiFaLeftUnQData C
open Classical in
noncomputable abbrev JFBiFaLeftUnQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaLeftUnQInputOf C) : S.t.pt ⟶ S.X := (Limits.BinaryFan.leftUnitor S.P S.Q).hom
open Classical in
noncomputable abbrev JFBiFaLeftUnQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaLeftUnQInputOf C) : S.t.pt ⟶ S.X := S.t.snd
end BinaryFanLeftUnitMaps
section BinaryFanRightUnitMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiFaRightUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  s : Limits.Cone (Functor.empty.{0} C)
  P : Limits.IsLimit s
  X : C
  t : Limits.BinaryFan X s.pt
  Q : Limits.IsLimit t
abbrev JFBiFaRightUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiFaRightUnQData C
open Classical in
noncomputable abbrev JFBiFaRightUnQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaRightUnQInputOf C) : S.t.pt ⟶ S.X := (Limits.BinaryFan.rightUnitor S.P S.Q).hom
open Classical in
noncomputable abbrev JFBiFaRightUnQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaRightUnQInputOf C) : S.t.pt ⟶ S.X := S.t.fst
end BinaryFanRightUnitMaps
section BinaryFanReassociationProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiFaReasQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  u : Limits.BinaryFan X Y
  v : Limits.BinaryFan Y Z
  Q : Limits.IsLimit v
  t : Limits.BinaryFan u.pt Z
abbrev JFBiFaReasQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiFaReasQData C
open Classical in
noncomputable abbrev JFBiFaReasQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaReasQInputOf C) : S.t.pt ⟶ S.X := (Limits.BinaryFan.assoc (sXY := S.u) S.Q S.t).fst
open Classical in
noncomputable abbrev JFBiFaReasQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaReasQInputOf C) : S.t.pt ⟶ S.X := S.t.fst ≫ S.u.fst
end BinaryFanReassociationProjections
section BinaryFanSwapProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiFaSwpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  t : Limits.BinaryFan X Y
abbrev JFBiFaSwpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiFaSwpQData C
open Classical in
noncomputable abbrev JFBiFaSwpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaSwpQInputOf C) : S.t.pt ⟶ S.Y := S.t.swap.fst
open Classical in
noncomputable abbrev JFBiFaSwpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFaSwpQInputOf C) : S.t.pt ⟶ S.Y := S.t.snd
end BinaryFanSwapProjections
section ConeArrowEquivalenceLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFConeArEqLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  t : Limits.Cone F
  k : J
abbrev JFConeArEqLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFConeArEqLegQData C
open Classical in
noncomputable abbrev JFConeArEqLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFConeArEqLegQInputOf C) : letI := S.j; S.t.pt ⟶ S.F.obj S.k := letI := S.j; ((Limits.Cone.equivCostructuredArrow S.F).functor.obj S.t).hom.app S.k
open Classical in
noncomputable abbrev JFConeArEqLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFConeArEqLegQInputOf C) : letI := S.j; S.t.pt ⟶ S.F.obj S.k := letI := S.j; S.t.π.app S.k
end ConeArrowEquivalenceLegs
section CoconeArrowEquivalenceLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoconeArEqLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  t : Limits.Cocone F
  k : J
abbrev JFCoconeArEqLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoconeArEqLegQData C
open Classical in
noncomputable abbrev JFCoconeArEqLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoconeArEqLegQInputOf C) : letI := S.j; S.F.obj S.k ⟶ S.t.pt := letI := S.j; ((Limits.Cocone.equivStructuredArrow S.F).functor.obj S.t).hom.app S.k
open Classical in
noncomputable abbrev JFCoconeArEqLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoconeArEqLegQInputOf C) : letI := S.j; S.F.obj S.k ⟶ S.t.pt := letI := S.j; S.t.ι.app S.k
end CoconeArrowEquivalenceLegs
section LimitBiconeComparisonMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLimitBiCoCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : Limits.HasZeroMorphisms C]
  I : Type
  X : I → C
  t : Limits.Cone (Discrete.functor X)
  h : Limits.IsLimit t
  i : I
abbrev JFLimitBiCoCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLimitBiCoCvQData C
open Classical in
noncomputable abbrev JFLimitBiCoCvQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLimitBiCoCvQInputOf C) : S.t.pt ⟶ S.X S.i := letI := S.z; (Limits.Bicone.ofLimitCone S.h).π S.i
open Classical in
noncomputable abbrev JFLimitBiCoCvQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLimitBiCoCvQInputOf C) : S.t.pt ⟶ S.X S.i := S.t.π.app ⟨S.i⟩
end LimitBiconeComparisonMaps
section ColimitBiconeComparisonMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFColimitBiCoCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : Limits.HasZeroMorphisms C]
  I : Type
  X : I → C
  t : Limits.Cocone (Discrete.functor X)
  h : Limits.IsColimit t
  i : I
abbrev JFColimitBiCoCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFColimitBiCoCvQData C
open Classical in
noncomputable abbrev JFColimitBiCoCvQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColimitBiCoCvQInputOf C) : S.X S.i ⟶ S.t.pt := letI := S.z; (Limits.Bicone.ofColimitCocone S.h).ι S.i
open Classical in
noncomputable abbrev JFColimitBiCoCvQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColimitBiCoCvQInputOf C) : S.X S.i ⟶ S.t.pt := S.t.ι.app ⟨S.i⟩
end ColimitBiconeComparisonMaps
section KernelForkInducedSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKernelForkIndSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : Limits.HasZeroMorphisms C]
  X : C
  Y : C
  A : C
  B : C
  f : X ⟶ Y
  g : A ⟶ B
  φ : Arrow.mk f ⟶ Arrow.mk g
  s : Limits.KernelFork f
  t : Limits.KernelFork g
  h : Limits.IsLimit t
abbrev JFKernelForkIndSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKernelForkIndSqQData C
open Classical in
noncomputable abbrev JFKernelForkIndSqQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKernelForkIndSqQInputOf C) : (letI := S.z; S.s.pt) ⟶ S.A := letI := S.z; S.s.mapOfIsLimit S.h S.φ ≫ S.t.ι
open Classical in
noncomputable abbrev JFKernelForkIndSqQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKernelForkIndSqQInputOf C) : (letI := S.z; S.s.pt) ⟶ S.A := letI := S.z; S.s.ι ≫ S.φ.left
end KernelForkInducedSquares
section CokernelCoforkInducedSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCokernelCoforkIndSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : Limits.HasZeroMorphisms C]
  X : C
  Y : C
  A : C
  B : C
  f : X ⟶ Y
  g : A ⟶ B
  φ : Arrow.mk f ⟶ Arrow.mk g
  s : Limits.CokernelCofork f
  t : Limits.CokernelCofork g
  h : Limits.IsColimit s
abbrev JFCokernelCoforkIndSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCokernelCoforkIndSqQData C
open Classical in
noncomputable abbrev JFCokernelCoforkIndSqQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCokernelCoforkIndSqQInputOf C) : S.Y ⟶ (letI := S.z; S.t.pt) := letI := S.z; S.s.π ≫ Limits.CokernelCofork.mapOfIsColimit S.h S.t S.φ
open Classical in
noncomputable abbrev JFCokernelCoforkIndSqQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCokernelCoforkIndSqQInputOf C) : S.Y ⟶ (letI := S.z; S.t.pt) := letI := S.z; S.φ.right ≫ S.t.π
end CokernelCoforkInducedSquares
section FormalSummandTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoSuTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Limits.FormalCoproduct.{0} C
  i : X.I
  j : X.I
  e : i = j
abbrev JFFoSuTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoSuTrQData C
open Classical in
noncomputable abbrev JFFoSuTrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoSuTrQInputOf C) : S.X.obj S.i ⟶ S.X.obj S.j := (S.X.objIsoOfEq S.e).hom
open Classical in
noncomputable abbrev JFFoSuTrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoSuTrQInputOf C) : S.X.obj S.i ⟶ S.X.obj S.j := eqToHom (congrArg S.X.obj S.e)
end FormalSummandTransport
section FormalCoproductIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoCoIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Limits.FormalCoproduct.{0} C
  Y : Limits.FormalCoproduct.{0} C
  e : X.I ≃ Y.I
  h : ∀ i, X.obj i ≅ Y.obj (e i)
  i : X.I
abbrev JFFoCoIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoCoIsoCpQData C
open Classical in
noncomputable abbrev JFFoCoIsoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoCoIsoCpQInputOf C) : S.X.obj S.i ⟶ S.Y.obj (S.e S.i) := (Limits.FormalCoproduct.isoOfComponents (X := S.X) (Y := S.Y) S.e S.h).hom.φ S.i
open Classical in
noncomputable abbrev JFFoCoIsoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoCoIsoCpQInputOf C) : S.X.obj S.i ⟶ S.Y.obj (S.e S.i) := (S.h S.i).hom
end FormalCoproductIsoComponents
section FormalCoproductSummandRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoCoSumRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Limits.FormalCoproduct.{0} C
  i : Y.I
  h : X ⟶ Y.obj i
abbrev JFFoCoSumRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoCoSumRecQData C
open Classical in
noncomputable abbrev JFFoCoSumRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoCoSumRecQInputOf C) : Prop := Limits.FormalCoproduct.inclHomEquiv S.X S.Y (Limits.FormalCoproduct.Hom.fromIncl S.i S.h) = ⟨S.i, S.h⟩
end FormalCoproductSummandRecovery
section FormalCoproductFamilyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoCoFamCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : I → Limits.FormalCoproduct.{0} C
  Y : Limits.FormalCoproduct.{0} C
  h : (Limits.FormalCoproduct.cofan I X).pt ⟶ Y
  i : I
abbrev JFFoCoFamCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoCoFamCpQData C
open Classical in
noncomputable abbrev JFFoCoFamCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoCoFamCpQInputOf C) : Prop := Limits.FormalCoproduct.cofanHomEquiv S.I S.X S.Y S.h S.i = (Limits.FormalCoproduct.cofan S.I S.X).inj S.i ≫ S.h
end FormalCoproductFamilyComponents
section LimitPresentationSelection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLimitPresSelQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  K : Type
  [j : Leanify.Types.SmallCategory J]
  [k : Leanify.Types.SmallCategory K]
  X : C
  P : Limits.LimitPresentation J X
  F : K ⥤ J
  [f : F.Initial]
  i : K
abbrev JFLimitPresSelQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLimitPresSelQData C
open Classical in
noncomputable abbrev JFLimitPresSelQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLimitPresSelQInputOf C) : letI := S.j; letI := S.k; S.X ⟶ S.P.diag.obj (S.F.obj S.i) := letI := S.j; letI := S.k; letI := S.f; (S.P.reindex S.F).π.app S.i
open Classical in
noncomputable abbrev JFLimitPresSelQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLimitPresSelQInputOf C) : letI := S.j; letI := S.k; S.X ⟶ S.P.diag.obj (S.F.obj S.i) := letI := S.j; letI := S.k; S.P.π.app (S.F.obj S.i)
end LimitPresentationSelection
section ColimitPresentationSelection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFColimitPresSelQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  K : Type
  [j : Leanify.Types.SmallCategory J]
  [k : Leanify.Types.SmallCategory K]
  X : C
  P : Limits.ColimitPresentation J X
  F : K ⥤ J
  [f : F.Final]
  i : K
abbrev JFColimitPresSelQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFColimitPresSelQData C
open Classical in
noncomputable abbrev JFColimitPresSelQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColimitPresSelQInputOf C) : letI := S.j; letI := S.k; S.P.diag.obj (S.F.obj S.i) ⟶ S.X := letI := S.j; letI := S.k; letI := S.f; (S.P.reindex S.F).ι.app S.i
open Classical in
noncomputable abbrev JFColimitPresSelQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColimitPresSelQInputOf C) : letI := S.j; letI := S.k; S.P.diag.obj (S.F.obj S.i) ⟶ S.X := letI := S.j; letI := S.k; S.P.ι.app (S.F.obj S.i)
end ColimitPresentationSelection
section BinaryBiconeFunctorProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBinBiFunProjQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : Limits.HasZeroMorphisms C]
  X : C
  Y : C
  s : Limits.BinaryBicone X Y
abbrev JFBinBiFunProjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBinBiFunProjQData C
open Classical in
noncomputable abbrev JFBinBiFunProjQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinBiFunProjQInputOf C) : (letI := S.z; S.s.pt) ⟶ S.X := letI := S.z; (Limits.BinaryBicone.toBiconeFunctor.obj S.s).π Limits.WalkingPair.left
open Classical in
noncomputable abbrev JFBinBiFunProjQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinBiFunProjQInputOf C) : (letI := S.z; S.s.pt) ⟶ S.X := letI := S.z; S.s.fst
end BinaryBiconeFunctorProjections
section LeftResolutionOppositeObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftResOppObQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  V : MorphismProperty D
  F : LocalizerMorphism W V
  X : D
  R : F.LeftResolution X
abbrev JFLeftResOppObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftResOppObQData C
open Classical in
noncomputable abbrev JFLeftResOppObQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftResOppObQInputOf C) : Prop := letI := S.d; let e := LocalizerMorphism.LeftResolution.opEquivalence S.F S.X; let T := LocalizerMorphism.LeftResolution.opFunctor S.F S.X; e.functor.obj (Opposite.op S.R) = T.obj (Opposite.op S.R) ∧ T.obj (Opposite.op S.R) = S.R.op
end LeftResolutionOppositeObjects
section RightResolutionOppositeObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightResOppObQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  V : MorphismProperty D
  F : LocalizerMorphism W V
  X : D
  R : F.op.RightResolution (Opposite.op X)
abbrev JFRightResOppObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightResOppObQData C
open Classical in
noncomputable abbrev JFRightResOppObQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightResOppObQInputOf C) : Prop := letI := S.d; let e := LocalizerMorphism.LeftResolution.opEquivalence S.F S.X; let T := LocalizerMorphism.RightResolution.unopFunctor S.F (Opposite.op S.X); (e.inverse.obj S.R).unop = T.obj (Opposite.op S.R) ∧ T.obj (Opposite.op S.R) = S.R.unop
end RightResolutionOppositeObjects
section MonadIdentityAlgebraComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonIdentityAlgCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Monad C
  X : Monad.Algebra T
abbrev JFMonIdentityAlgCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonIdentityAlgCpQData C
open Classical in
noncomputable abbrev JFMonIdentityAlgCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonIdentityAlgCpQInputOf C) : S.X.A ⟶ S.X.A := (Monad.algebraFunctorOfMonadHomId (T₁ := S.T)).hom.app S.X |>.f
open Classical in
noncomputable abbrev JFMonIdentityAlgCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonIdentityAlgCpQInputOf C) : S.X.A ⟶ S.X.A := 𝟙 S.X.A
end MonadIdentityAlgebraComparisons
section MonadCompositionAlgebraComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonCompositionAlgCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Monad C
  U : Monad C
  V : Monad C
  f : T ⟶ U
  g : U ⟶ V
  X : Monad.Algebra V
abbrev JFMonCompositionAlgCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonCompositionAlgCpQData C
open Classical in
noncomputable abbrev JFMonCompositionAlgCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonCompositionAlgCpQInputOf C) : S.X.A ⟶ S.X.A := (Monad.algebraFunctorOfMonadHomComp S.f S.g).hom.app S.X |>.f
open Classical in
noncomputable abbrev JFMonCompositionAlgCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonCompositionAlgCpQInputOf C) : S.X.A ⟶ S.X.A := 𝟙 S.X.A
end MonadCompositionAlgebraComparisons
section MonadicEquivalenceAlgebraActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonEqAlgActQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Monad C
  U : Monad C
  e : T ≅ U
  X : Monad.Algebra T
abbrev JFMonEqAlgActQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonEqAlgActQData C
open Classical in
noncomputable abbrev JFMonEqAlgActQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonEqAlgActQInputOf C) : (S.U : C ⥤ C).obj S.X.A ⟶ S.X.A := ((Monad.algebraEquivOfIsoMonads S.e).functor.obj S.X).a
open Classical in
noncomputable abbrev JFMonEqAlgActQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonEqAlgActQInputOf C) : (S.U : C ⥤ C).obj S.X.A ⟶ S.X.A := S.e.inv.app S.X.A ≫ S.X.a
end MonadicEquivalenceAlgebraActions
section DayConvolutionUnitComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDayCoUnCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [n : MonoidalCategory V]
  F : C ⥤ V
  G : C ⥤ V
  h : MonoidalCategory.DayConvolution F G
  k : MonoidalCategory.DayConvolution F G
abbrev JFDayCoUnCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDayCoUnCmQData C
open Classical in
noncomputable abbrev JFDayCoUnCmQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDayCoUnCmQInputOf C) : Prop := letI := S.m; letI := S.v; letI := S.n; S.h.unit ≫ Functor.whiskerLeft (MonoidalCategory.tensor C) (S.h.uniqueUpToIso S.k).hom = S.k.unit
end DayConvolutionUnitComparison
section PullbackPointCoordinates
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPbPtCrQData (C : Type) where
  X : Type
  Y : Type
  f : X ⟶ C
  g : Y ⟶ C
  t : Limits.PullbackCone f g
  h : Limits.IsLimit t
  x : t.pt
abbrev JFPbPtCrQInputOf (C : Type) := JFPbPtCrQData C
open Classical in
noncomputable abbrev JFPbPtCrQLawOf {C : Type} (S : JFPbPtCrQInputOf C) : Prop := let e := Limits.PullbackCone.IsLimit.equivPullbackObj S.h; (e S.x).1 = (S.t.fst S.x, S.t.snd S.x)
end PullbackPointCoordinates
section ColimitRepresentativeImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoLiReprImQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  [h : Limits.HasColimit F]
  i : C
  x : F.obj i
abbrev JFCoLiReprImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoLiReprImQData C
open Classical in
noncomputable abbrev JFCoLiReprImQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoLiReprImQInputOf C) : Prop := letI := S.h; (Limits.Types.colimitEquivColimitType S.F).symm (Quot.mk _ ⟨S.i, S.x⟩) = Limits.colimit.ι S.F S.i S.x
end ColimitRepresentativeImages
section PushoutRepresentativeIdentification
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoReIdQData (C : Type) where
  X : Type
  Y : Type
  f : C ⟶ X
  g : C ⟶ Y
  x : C
abbrev JFPoReIdQInputOf (C : Type) := JFPoReIdQData C
open Classical in
noncomputable abbrev JFPoReIdQLawOf {C : Type} (S : JFPoReIdQInputOf C) : Prop := Quot.mk (Limits.Types.Pushout.Rel S.f S.g) (.inl (S.f S.x)) = Quot.mk _ (.inr (S.g S.x))
end PushoutRepresentativeIdentification
section SetCofanLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSetCoLegQData (C : Type) where
  F : C → Type
  t : Limits.Cofan F
  i : C
  x : F i
abbrev JFSetCoLegQInputOf (C : Type) := JFSetCoLegQData C
open Classical in
noncomputable abbrev JFSetCoLegQLawOf {C : Type} (S : JFSetCoLegQInputOf C) : Prop := S.t.cofanTypes.ι ⟨S.i⟩ S.x = S.t.inj S.i S.x
end SetCofanLegs
section TerminalDiagramLegInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTerDiaLegInvQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  [i : ∀ (a b : J) (f : a ⟶ b), IsIso (F.map f)]
  X : J
  h : Limits.IsTerminal X
  k : J
abbrev JFTerDiaLegInvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTerDiaLegInvQData C
open Classical in
noncomputable abbrev JFTerDiaLegInvQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTerDiaLegInvQInputOf C) : letI := S.j; S.F.obj S.X ⟶ S.F.obj S.k := letI := S.j; letI := S.i; (Limits.coneOfDiagramTerminal S.h S.F).π.app S.k
open Classical in
noncomputable abbrev JFTerDiaLegInvQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTerDiaLegInvQInputOf C) : letI := S.j; S.F.obj S.X ⟶ S.F.obj S.k := letI := S.j; letI := S.i; letI : IsIso ((Limits.coconeOfDiagramTerminal S.h S.F).ι.app S.k) := S.i _ _ (S.h.from S.k); CategoryTheory.inv ((Limits.coconeOfDiagramTerminal S.h S.F).ι.app S.k)
end TerminalDiagramLegInverses
section MonoidalDiagramArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonObjArrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : D ⥤ C
  [o : MonObj A]
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFMonObjArrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonObjArrQData C
open Classical in
noncomputable abbrev JFMonObjArrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonObjArrQInputOf C) : letI := S.d; S.A.obj S.X ⟶ S.A.obj S.Y := letI := S.m; letI := S.d; letI := S.o; ((Monoidal.MonFunctorCategoryEquivalence.functorObj S.A).map S.f).hom
open Classical in
noncomputable abbrev JFMonObjArrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonObjArrQInputOf C) : letI := S.d; S.A.obj S.X ⟶ S.A.obj S.Y := letI := S.d; S.A.map S.f
end MonoidalDiagramArrows
section ComonoidalDiagramArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComonObjArrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : D ⥤ C
  [o : ComonObj A]
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFComonObjArrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComonObjArrQData C
open Classical in
noncomputable abbrev JFComonObjArrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonObjArrQInputOf C) : letI := S.d; S.A.obj S.X ⟶ S.A.obj S.Y := letI := S.m; letI := S.d; letI := S.o; ((Monoidal.ComonFunctorCategoryEquivalence.functorObj S.A).map S.f).hom
open Classical in
noncomputable abbrev JFComonObjArrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComonObjArrQInputOf C) : letI := S.d; S.A.obj S.X ⟶ S.A.obj S.Y := letI := S.d; S.A.map S.f
end ComonoidalDiagramArrows
section CommutativeMonoidDiagramValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFComMonDiagVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : CommMon (D ⥤ C)
  X : D
abbrev JFComMonDiagVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFComMonDiagVlQData C
open Classical in
noncomputable abbrev JFComMonDiagVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFComMonDiagVlQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; (((Monoidal.commMonFunctorCategoryEquivalence S.D C).functor.obj S.A).obj S.X).X = S.A.X.obj S.X
end CommutativeMonoidDiagramValues
section LaxMonoidalArrowComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxMonoidalArCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [n : MonoidalCategory D]
  F : LaxMonoidalFunctor D C
  G : LaxMonoidalFunctor D C
  t : F.toFunctor ⟶ G.toFunctor
  [h : NatTrans.IsMonoidal t]
  X : D
abbrev JFLxMonoidalArCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLxMonoidalArCpQData C
open Classical in
noncomputable abbrev JFLxMonoidalArCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxMonoidalArCpQInputOf C) : letI := S.m; letI := S.d; letI := S.n; S.F.obj S.X ⟶ S.G.obj S.X := letI := S.m; letI := S.d; letI := S.n; letI := S.h; (LaxMonoidalFunctor.homMk (F := S.F) (G := S.G) S.t).hom.app S.X
open Classical in
noncomputable abbrev JFLxMonoidalArCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxMonoidalArCpQInputOf C) : letI := S.m; letI := S.d; letI := S.n; S.F.obj S.X ⟶ S.G.obj S.X := letI := S.d; S.t.app S.X
end LaxMonoidalArrowComponents
section LaxBraidedArrowComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxBraidedArCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [n : MonoidalCategory D]
  [e : BraidedCategory D]
  F : LaxBraidedFunctor D C
  G : LaxBraidedFunctor D C
  t : F.toFunctor ⟶ G.toFunctor
  [h : NatTrans.IsMonoidal t]
  X : D
abbrev JFLxBraidedArCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLxBraidedArCpQData C
open Classical in
noncomputable abbrev JFLxBraidedArCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxBraidedArCpQInputOf C) : letI := S.m; letI := S.d; letI := S.n; letI := S.b; letI := S.e; S.F.obj S.X ⟶ S.G.obj S.X := letI := S.m; letI := S.d; letI := S.n; letI := S.b; letI := S.e; letI := S.h; (LaxBraidedFunctor.homMk (F := S.F) (G := S.G) S.t).hom.hom.app S.X
open Classical in
noncomputable abbrev JFLxBraidedArCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxBraidedArCpQInputOf C) : letI := S.m; letI := S.d; letI := S.n; letI := S.b; letI := S.e; S.F.obj S.X ⟶ S.G.obj S.X := letI := S.d; S.t.app S.X
end LaxBraidedArrowComponents
section LaxMonoidalIsomorphismComponents
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory Functor.LaxMonoidal
structure JFLxMonIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [n : MonoidalCategory D]
  F : LaxMonoidalFunctor D C
  G : LaxMonoidalFunctor D C
  e : ∀ X, F.obj X ≅ G.obj X
  a : ∀ {X Y : D} (f : X ⟶ Y), F.map f ≫ (e Y).hom = (e X).hom ≫ G.map f
  u : ε F.toFunctor ≫ (e (𝟙_ D)).hom = ε G.toFunctor
  t : ∀ X Y, μ F.toFunctor X Y ≫ (e (X ⊗ Y)).hom = ((e X).hom ⊗ₘ (e Y).hom) ≫ μ G.toFunctor X Y
  X : D
abbrev JFLxMonIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLxMonIsoCpQData C
open Classical in
noncomputable abbrev JFLxMonIsoCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxMonIsoCpQInputOf C) : letI := S.m; letI := S.d; letI := S.n; S.F.obj S.X ⟶ S.G.obj S.X := letI := S.m; letI := S.d; letI := S.n; (LaxMonoidalFunctor.isoOfComponents (F := S.F) (G := S.G) S.e S.a S.u S.t).hom.hom.app S.X
open Classical in
noncomputable abbrev JFLxMonIsoCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLxMonIsoCpQInputOf C) : letI := S.m; letI := S.d; letI := S.n; S.F.obj S.X ⟶ S.G.obj S.X := (S.e S.X).hom
end LaxMonoidalIsomorphismComponents
section ParallelProductComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaProdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : C ⥤ D
  H : C ⥤ E
  K : C ⥤ E
  a : F ⟶ G
  b : H ⟶ K
  X : C
abbrev JFPaProdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaProdCpQData C
open Classical in
noncomputable abbrev JFPaProdCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaProdCpQInputOf C) : Prop := letI := S.d; letI := S.e; ((NatTrans.prod' S.a S.b).app S.X).1 = S.a.app S.X ∧ ((NatTrans.prod' S.a S.b).app S.X).2 = S.b.app S.X
end ParallelProductComponents
section RestrictedUnderArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResUnderArRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  A : P.Under Q X
  B : P.Under Q X
  f : A.right ⟶ B.right
  w : A.hom ≫ f = B.hom
  h : Q f
abbrev JFResUnderArRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResUnderArRecQData C
open Classical in
noncomputable abbrev JFResUnderArRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResUnderArRecQInputOf C) : letI := S.q; S.A.right ⟶ S.B.right := letI := S.q; (MorphismProperty.Under.homMk (A := S.A) (B := S.B) S.f S.w S.h).right
open Classical in
noncomputable abbrev JFResUnderArRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResUnderArRecQInputOf C) : letI := S.q; S.A.right ⟶ S.B.right := S.f
end RestrictedUnderArrowRecovery
section RestrictedSliceIsoRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResSlIsoRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
  X : C
  A : P.Over Q X
  B : P.Over Q X
  e : A.left ≅ B.left
  w : e.hom ≫ B.hom = A.hom
abbrev JFResSlIsoRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResSlIsoRecQData C
open Classical in
noncomputable abbrev JFResSlIsoRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResSlIsoRecQInputOf C) : letI := S.q; S.A.left ⟶ S.B.left := letI := S.q; letI := S.r; (MorphismProperty.Over.isoMk (A := S.A) (B := S.B) S.e S.w).hom.left
open Classical in
noncomputable abbrev JFResSlIsoRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResSlIsoRecQInputOf C) : letI := S.q; S.A.left ⟶ S.B.left := S.e.hom
end RestrictedSliceIsoRecovery
section RestrictedCostructuredArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResCoArRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  P : MorphismProperty D
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : D
  A : P.CostructuredArrow Q F X
  B : P.CostructuredArrow Q F X
  f : A.left ⟶ B.left
  w : F.map f ≫ B.hom = A.hom
  h : Q f
abbrev JFResCoArRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResCoArRecQData C
open Classical in
noncomputable abbrev JFResCoArRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResCoArRecQInputOf C) : letI := S.d; letI := S.q; S.A.left ⟶ S.B.left := letI := S.d; letI := S.q; (MorphismProperty.CostructuredArrow.homMk (A := S.A) (B := S.B) S.f S.h S.w).left
open Classical in
noncomputable abbrev JFResCoArRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResCoArRecQInputOf C) : letI := S.d; letI := S.q; S.A.left ⟶ S.B.left := S.f
end RestrictedCostructuredArrowRecovery
section RestrictedUnderIdentityComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResUnderIdentityCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsMultiplicative]
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
  X : C
  A : P.Under Q X
abbrev JFResUnderIdentityCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResUnderIdentityCpQData C
open Classical in
noncomputable abbrev JFResUnderIdentityCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResUnderIdentityCpQInputOf C) : letI := S.q; S.A.right ⟶ S.A.right := letI := S.p; letI := S.q; letI := S.r; ((MorphismProperty.Under.mapId (P := S.P) S.Q S.X (𝟙 S.X) rfl).hom.app S.A).right
open Classical in
noncomputable abbrev JFResUnderIdentityCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResUnderIdentityCpQInputOf C) : letI := S.q; S.A.right ⟶ S.A.right := letI := S.q; 𝟙 S.A.right
end RestrictedUnderIdentityComparisons
section RestrictedUnderCompositionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResUnderCompositionCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsStableUnderComposition]
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  h : P f
  t : P g
  A : P.Under Q Z
abbrev JFResUnderCompositionCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResUnderCompositionCpQData C
open Classical in
noncomputable abbrev JFResUnderCompositionCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResUnderCompositionCpQInputOf C) : letI := S.q; S.A.right ⟶ S.A.right := letI := S.p; letI := S.q; letI := S.r; ((MorphismProperty.Under.mapComp (P := S.P) S.Q S.h S.t (S.f ≫ S.g) rfl).hom.app S.A).right
open Classical in
noncomputable abbrev JFResUnderCompositionCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResUnderCompositionCpQInputOf C) : letI := S.q; S.A.right ⟶ S.A.right := letI := S.q; 𝟙 S.A.right
end RestrictedUnderCompositionComparisons
section RestrictedOverIdentityComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResOverIdentityCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsMultiplicative]
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
  X : C
  A : P.Over Q X
abbrev JFResOverIdentityCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResOverIdentityCpQData C
open Classical in
noncomputable abbrev JFResOverIdentityCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResOverIdentityCpQInputOf C) : letI := S.q; S.A.left ⟶ S.A.left := letI := S.p; letI := S.q; letI := S.r; ((MorphismProperty.Over.mapId (P := S.P) S.Q S.X (𝟙 S.X) rfl).hom.app S.A).left
open Classical in
noncomputable abbrev JFResOverIdentityCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResOverIdentityCpQInputOf C) : letI := S.q; S.A.left ⟶ S.A.left := letI := S.q; 𝟙 S.A.left
end RestrictedOverIdentityComparisons
section RestrictedOverCompositionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResOverCompositionCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsStableUnderComposition]
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  h : P f
  t : P g
  A : P.Over Q X
abbrev JFResOverCompositionCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResOverCompositionCpQData C
open Classical in
noncomputable abbrev JFResOverCompositionCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResOverCompositionCpQInputOf C) : letI := S.q; S.A.left ⟶ S.A.left := letI := S.p; letI := S.q; letI := S.r; ((MorphismProperty.Over.mapComp (P := S.P) S.Q S.h S.t (S.f ≫ S.g) rfl).hom.app S.A).left
open Classical in
noncomputable abbrev JFResOverCompositionCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResOverCompositionCpQInputOf C) : letI := S.q; S.A.left ⟶ S.A.left := letI := S.q; 𝟙 S.A.left
end RestrictedOverCompositionComparisons
section RightFractionNumeratorRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiFracNuRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  [h : W.ContainsIdentities]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFRiFracNuRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiFracNuRecQData C
open Classical in
noncomputable abbrev JFRiFracNuRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiFracNuRecQInputOf C) : S.X ⟶ S.Y := letI := S.h; (MorphismProperty.RightFraction.ofHom S.W S.f).f
open Classical in
noncomputable abbrev JFRiFracNuRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiFracNuRecQInputOf C) : S.X ⟶ S.Y := S.f
end RightFractionNumeratorRecovery
section OppositeLeftFractionDenominators
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOppLeFrDenQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty Cᵒᵖ
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : W.LeftFraction X Y
abbrev JFOppLeFrDenQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOppLeFrDenQData C
open Classical in
noncomputable abbrev JFOppLeFrDenQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOppLeFrDenQInputOf C) : S.f.Y'.unop ⟶ S.Y.unop := S.f.unop.s
open Classical in
noncomputable abbrev JFOppLeFrDenQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOppLeFrDenQInputOf C) : S.f.Y'.unop ⟶ S.Y.unop := S.f.s.unop
end OppositeLeftFractionDenominators
section RestrictedCosliceIsoRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFResCoSlIsoRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
  X : C
  A : P.Under Q X
  B : P.Under Q X
  e : A.right ≅ B.right
  w : A.hom ≫ e.hom = B.hom
abbrev JFResCoSlIsoRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFResCoSlIsoRecQData C
open Classical in
noncomputable abbrev JFResCoSlIsoRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResCoSlIsoRecQInputOf C) : letI := S.q; S.A.right ⟶ S.B.right := letI := S.q; letI := S.r; (MorphismProperty.Under.isoMk (A := S.A) (B := S.B) S.e S.w).hom.right
open Classical in
noncomputable abbrev JFResCoSlIsoRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFResCoSlIsoRecQInputOf C) : letI := S.q; S.A.right ⟶ S.B.right := S.e.hom
end RestrictedCosliceIsoRecovery
section StructuredArrowCondition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrArCondQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  W : MorphismProperty C
  X : C
  A : StructuredArrow X F
abbrev JFStrArCondQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrArCondQData C
open Classical in
noncomputable abbrev JFStrArCondQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrArCondQInputOf C) : Prop := letI := S.d; S.W.structuredArrowObj S.F S.A ↔ S.W S.A.hom
end StructuredArrowCondition
section StrictInitialSliceChoice
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrInitialSlChQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : Limits.HasStrictInitialObjects C]
  X : C
  h : Limits.IsInitial X
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.ContainsIdentities]
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
abbrev JFStrInitialSlChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrInitialSlChQData C
open Classical in
noncomputable abbrev JFStrInitialSlChQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrInitialSlChQInputOf C) : S.X ⟶ S.X := letI := S.s; letI := S.p; letI := S.q; letI := S.r; ((MorphismProperty.overEquivOfIsInitial.{0} S.P S.Q S.X S.h).inverse.obj ⟨PUnit.unit⟩).hom
open Classical in
noncomputable abbrev JFStrInitialSlChQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrInitialSlChQInputOf C) : S.X ⟶ S.X := 𝟙 S.X
end StrictInitialSliceChoice
section StrictTerminalSliceChoice
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrTerminalSlChQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : Limits.HasStrictTerminalObjects C]
  X : C
  h : Limits.IsTerminal X
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.ContainsIdentities]
  [q : Q.IsMultiplicative]
  [r : Q.RespectsIso]
abbrev JFStrTerminalSlChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrTerminalSlChQData C
open Classical in
noncomputable abbrev JFStrTerminalSlChQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrTerminalSlChQInputOf C) : S.X ⟶ S.X := letI := S.s; letI := S.p; letI := S.q; letI := S.r; ((MorphismProperty.underEquivOfIsTerminal.{0} S.P S.Q S.X S.h).inverse.obj ⟨PUnit.unit⟩).hom
open Classical in
noncomputable abbrev JFStrTerminalSlChQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrTerminalSlChQInputOf C) : S.X ⟶ S.X := 𝟙 S.X
end StrictTerminalSliceChoice
section PairedIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  J : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [j : Leanify.Types.SmallCategory J]
  F : C ⥤ D
  G : C ⥤ D
  H : J ⥤ E
  K : J ⥤ E
  a : F ≅ G
  b : H ≅ K
  X : C
  Y : J
abbrev JFPaIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaIsoCpQData C
open Classical in
noncomputable abbrev JFPaIsoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaIsoCpQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.j; let f := (NatIso.prod S.a S.b).hom.app (S.X, S.Y); f.1 = S.a.hom.app S.X ∧ f.2 = S.b.hom.app S.Y
end PairedIsoComponents
section RightOpTransformationRemoval
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRmRightOpTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ D
  G : Cᵒᵖ ⥤ D
  a : F.rightOp ⟶ G.rightOp
  X : Cᵒᵖ
abbrev JFRmRightOpTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRmRightOpTrQData C
open Classical in
noncomputable abbrev JFRmRightOpTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRmRightOpTrQInputOf C) : Prop := letI := S.d; (NatTrans.removeRightOp (F := S.F) (G := S.G) S.a).app S.X = (S.a.app S.X.unop).unop
end RightOpTransformationRemoval
section UnopTransformationRemoval
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRmUnopTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ Dᵒᵖ
  G : Cᵒᵖ ⥤ Dᵒᵖ
  a : F.unop ⟶ G.unop
  X : Cᵒᵖ
abbrev JFRmUnopTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRmUnopTrQData C
open Classical in
noncomputable abbrev JFRmUnopTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRmUnopTrQInputOf C) : Prop := letI := S.d; (NatTrans.removeUnop (F := S.F) (G := S.G) S.a).app S.X = (S.a.app S.X.unop).op
end UnopTransformationRemoval
section EqualSubcategoryArrowTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqSuArTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  Q : ObjectProperty C
  h : P = Q
  X : P.FullSubcategory
  Y : P.FullSubcategory
  f : X ⟶ Y
abbrev JFEqSuArTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqSuArTrQData C
open Classical in
noncomputable abbrev JFEqSuArTrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqSuArTrQInputOf C) : S.X.obj ⟶ S.Y.obj := ((ObjectProperty.fullSubcategoryCongr S.h).functor.map S.f).hom
open Classical in
noncomputable abbrev JFEqSuArTrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqSuArTrQInputOf C) : S.X.obj ⟶ S.Y.obj := S.f.hom
end EqualSubcategoryArrowTransport
section UniversalSubcategoryArrowTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTopSuArTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFTopSuArTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTopSuArTrQData C
open Classical in
noncomputable abbrev JFTopSuArTrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTopSuArTrQInputOf C) : S.X ⟶ S.Y := ((ObjectProperty.topEquivalence C).inverse.map S.f).hom
open Classical in
noncomputable abbrev JFTopSuArTrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTopSuArTrQInputOf C) : S.X ⟶ S.Y := S.f
end UniversalSubcategoryArrowTransport
section ColimitShapePreservation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFColShPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  D : Type
  [j : Leanify.Types.SmallCategory J]
  [d : Leanify.Types.SmallCategory D]
  F : J ⥤ C
  G : C ⥤ D
abbrev JFColShPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFColShPrQData C
open Classical in
noncomputable abbrev JFColShPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFColShPrQInputOf C) : Prop := letI := S.j; letI := S.d; ObjectProperty.preservesColimitsOfShape S.J S.G → ObjectProperty.preservesColimit S.F S.G
end ColimitShapePreservation
section BinaryClosureContainment
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiClContQData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : Limits.HasTerminal C]
  P : ObjectProperty C
  Q : ObjectProperty C
  [b : Q.IsClosedUnderBinaryProducts]
  [e : Q.IsClosedUnderLimitsOfShape (Discrete.{0} PEmpty)]
abbrev JFBiClContQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiClContQData C
open Classical in
noncomputable abbrev JFBiClContQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiClContQInputOf C) : Prop := letI := S.t; S.P.binaryProductsClosure ≤ S.Q ↔ S.P ≤ S.Q
end BinaryClosureContainment
section ProjectiveResolutionExtensionSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFProjectiveResExSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
  R : ProjectiveResolution X
  T : ProjectiveResolution Y
  φ : ProjectiveResolution.Hom R T f
abbrev JFProjectiveResExSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFProjectiveResExSqQData C
open Classical in
noncomputable abbrev JFProjectiveResExSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFProjectiveResExSqQInputOf C) : Prop := letI := S.a; S.φ.hom' ≫ S.T.π' = S.R.π' ≫ (CochainComplex.singleFunctor C 0).map S.f
end ProjectiveResolutionExtensionSquares
section InjectiveResolutionExtensionSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInjectiveResExSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
  R : InjectiveResolution X
  T : InjectiveResolution Y
  φ : InjectiveResolution.Hom R T f
abbrev JFInjectiveResExSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInjectiveResExSqQData C
open Classical in
noncomputable abbrev JFInjectiveResExSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInjectiveResExSqQInputOf C) : Prop := letI := S.a; S.R.ι' ≫ S.φ.hom' = (CochainComplex.singleFunctor C 0).map S.f ≫ S.T.ι'
end InjectiveResolutionExtensionSquares
section TriangleComponentIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCoIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : HasShift C ℤ]
  T : Pretriangulated.Triangle C
abbrev JFTrCoIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCoIdQData C
open Classical in
noncomputable abbrev JFTrCoIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCoIdQInputOf C) : Prop := letI := S.s; let i := Pretriangulated.triangleMorphismId S.T; i.hom₁ = 𝟙 S.T.obj₁ ∧ i.hom₂ = 𝟙 S.T.obj₂ ∧ i.hom₃ = 𝟙 S.T.obj₃
end TriangleComponentIdentities
section TriangleComponentCompositions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCoCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : HasShift C ℤ]
  R : Pretriangulated.Triangle C
  S : Pretriangulated.Triangle C
  T : Pretriangulated.Triangle C
  f : Pretriangulated.TriangleMorphism R S
  g : Pretriangulated.TriangleMorphism S T
abbrev JFTrCoCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCoCmpQData C
open Classical in
noncomputable abbrev JFTrCoCmpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCoCmpQInputOf C) : Prop := letI := S.s; let i := Pretriangulated.TriangleMorphism.comp S.f S.g; i.hom₁ = S.f.hom₁ ≫ S.g.hom₁ ∧ i.hom₂ = S.f.hom₂ ≫ S.g.hom₂ ∧ i.hom₃ = S.f.hom₃ ≫ S.g.hom₃
end TriangleComponentCompositions
section PrelaxIdentityTwoCells
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrelaxIdTwoQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  a : f ⟶ g
abbrev JFPrelaxIdTwoQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPrelaxIdTwoQData C
open Classical in
noncomputable abbrev JFPrelaxIdTwoQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPrelaxIdTwoQInputOf C) : Prop := (PrelaxFunctor.id C).map₂ S.a = S.a
end PrelaxIdentityTwoCells
section PrelaxStructureComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrelaxStrCpQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : C → D
  H : ∀ X Y : C, Prefunctor (X ⟶ Y) (F X ⟶ F Y)
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  a : f ⟶ g
abbrev JFPrelaxStrCpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPrelaxStrCpQData C
open Classical in
noncomputable abbrev JFPrelaxStrCpQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPrelaxStrCpQInputOf C) : Prop := letI := S.d; (PrelaxFunctorStruct.mkOfHomPrefunctors S.F S.H).map₂ S.a = (S.H S.X S.Y).map S.a
end PrelaxStructureComponents
section OptionIndexedProductValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOptIdxPrVlQData (C : Type) where
  D : Option C → Type
  [d : ∀ i, Leanify.Types.SmallCategory (D i)]
  X : ∀ i, D i
  j : C
abbrev JFOptIdxPrVlQInputOf (C : Type) := JFOptIdxPrVlQData C
open Classical in
noncomputable abbrev JFOptIdxPrVlQLawOf {C : Type} (S : JFOptIdxPrVlQInputOf C) : Prop := letI := S.d; let y := (Pi.optionEquivalence S.D).functor.obj S.X; y.1 = S.X none ∧ y.2 S.j = S.X (some S.j)
end OptionIndexedProductValues
section ProductCategoryTransportNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPiCatTrNaQData (C : Type) where
  D : C → Type
  [d : ∀ i, Leanify.Types.SmallCategory (D i)]
  i : C
  j : C
  e : i = j
  X : ∀ i, D i
  Y : ∀ i, D i
  f : X ⟶ Y
abbrev JFPiCatTrNaQInputOf (C : Type) := JFPiCatTrNaQData C
open Classical in
noncomputable abbrev JFPiCatTrNaQLawOf {C : Type} (S : JFPiCatTrNaQInputOf C) : Prop := letI := S.d; let t := (Pi.evalCompEqToEquivalenceFunctor S.D S.e).hom; (Pi.eqToEquivalence S.D S.e).functor.map (S.f S.i) ≫ t.app S.Y = t.app S.X ≫ S.f S.j
end ProductCategoryTransportNaturality
section SieveExtensionRestriction
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSieExtRestQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  R : Sieve X
  F : Cᵒᵖ ⥤ Type
  h : Presieve.IsSheafFor F R.arrows
  t : R.functor ⟶ F
abbrev JFSieExtRestQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSieExtRestQData C
open Classical in
noncomputable abbrev JFSieExtRestQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSieExtRestQInputOf C) : Prop := S.R.functorInclusion ≫ S.h.extend S.t = S.t
end SieveExtensionRestriction
section SieveFamilyAmalgamation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSieFaAmQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  R : Sieve X
  F : Cᵒᵖ ⥤ Type
  f : R.shrinkFunctor.toFunctor ⟶ F
  g : shrinkYoneda.obj X ⟶ F
abbrev JFSieFaAmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSieFaAmQData C
open Classical in
noncomputable abbrev JFSieFaAmQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSieFaAmQInputOf C) : Prop := S.R.shrinkFunctor.ι ≫ S.g = S.f ↔ (Presieve.shrinkFunctorHomEquiv S.f).1.IsAmalgamation (shrinkYonedaEquiv S.g)
end SieveFamilyAmalgamation
section SquareArrowOrientations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqArOrQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Square C
abbrev JFSqArOrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqArOrQData C
open Classical in
noncomputable abbrev JFSqArOrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqArOrQInputOf C) : Prop := let a := Square.arrowArrowEquivalence.functor.obj S.T; let b := Square.arrowArrowEquivalence'.functor.obj S.T; a.hom.left = S.T.f₁₂ ∧ a.hom.right = S.T.f₃₄ ∧ b.hom.left = S.T.f₁₃ ∧ b.hom.right = S.T.f₂₄
end SquareArrowOrientations
section SquareCompositionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqCpCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Square C
  B : Square C
  T : Square C
  f : Square.Hom A B
  g : Square.Hom B T
abbrev JFSqCpCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqCpCpQData C
open Classical in
noncomputable abbrev JFSqCpCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqCpCpQInputOf C) : Prop := let t := Square.Hom.comp S.f S.g; t.τ₁ = S.f.τ₁ ≫ S.g.τ₁ ∧ t.τ₂ = S.f.τ₂ ≫ S.g.τ₂ ∧ t.τ₃ = S.f.τ₃ ≫ S.g.τ₃ ∧ t.τ₄ = S.f.τ₄ ≫ S.g.τ₄
end SquareCompositionComponents
section SquareIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqIdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Square C
abbrev JFSqIdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqIdCpQData C
open Classical in
noncomputable abbrev JFSqIdCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqIdCpQInputOf C) : Prop := let t := Square.Hom.id S.T; t.τ₁ = 𝟙 S.T.X₁ ∧ t.τ₂ = 𝟙 S.T.X₂ ∧ t.τ₃ = 𝟙 S.T.X₃ ∧ t.τ₄ = 𝟙 S.T.X₄
end SquareIdentityComponents
section IdentitySpanLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdSpanLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.ContainsIdentities]
  [q : Q.ContainsIdentities]
  X : C
abbrev JFIdSpanLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIdSpanLegQData C
open Classical in
noncomputable abbrev JFIdSpanLegQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIdSpanLegQInputOf C) : Prop := letI := S.p; letI := S.q; let a := Span.id (Wₗ := S.P) (Wᵣ := S.Q) S.X; a.l = 𝟙 S.X ∧ a.r = 𝟙 S.X
end IdentitySpanLegs
section CompositeSpanLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSpanLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsStableUnderComposition]
  [q : Q.IsStableUnderComposition]
  [a : P.IsStableUnderBaseChangeAgainst Q]
  [b : Q.IsStableUnderBaseChangeAgainst P]
  [h : P.HasPullbacksAgainst Q]
  X : C
  Y : C
  Z : C
  L : Span P Q X Y
  R : Span P Q Y Z
abbrev JFCoSpanLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSpanLegQData C
open Classical in
noncomputable abbrev JFCoSpanLegQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSpanLegQInputOf C) : Prop := letI := S.p; letI := S.q; letI := S.a; letI := S.b; letI := S.h; let t := Span.comp S.L S.R; t.l = pullback.fst S.L.r S.R.l ≫ S.L.l ∧ t.r = pullback.snd S.L.r S.R.l ≫ S.R.r
end CompositeSpanLegs
section CompositeSpanLifting
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSpanLiftQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [p : P.IsStableUnderComposition]
  [q : Q.IsStableUnderComposition]
  [a : P.IsStableUnderBaseChangeAgainst Q]
  [b : Q.IsStableUnderBaseChangeAgainst P]
  [h : P.HasPullbacksAgainst Q]
  [i : P.ContainsIdentities]
  [j : Q.ContainsIdentities]
  X : Span.SpanBicat C P Q
  Y : Span.SpanBicat C P Q
  Z : Span.SpanBicat C P Q
  L : X ⟶ Y
  R : Y ⟶ Z
  T : X ⟶ Z
  f : T.apex ⟶ L.apex
  g : T.apex ⟶ R.apex
  l : f ≫ L.l = T.l
  m : f ≫ L.r = g ≫ R.l
  r : g ≫ R.r = T.r
abbrev JFCoSpanLiftQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSpanLiftQData C
open Classical in
noncomputable abbrev JFCoSpanLiftQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSpanLiftQInputOf C) : Prop := letI := S.p; letI := S.q; letI := S.a; letI := S.b; letI := S.h; letI := S.i; letI := S.j; let c := Span.SpanBicat.compPullbackCone S.L S.R; let k := Span.SpanBicat.compLift (S₁ := S.L) (S₂ := S.R) (S := S.T) S.f S.g S.l S.m S.r; k.hom ≫ c.fst = S.f ∧ k.hom ≫ c.snd = S.g
end CompositeSpanLifting
section SheafGlobalSectionNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShGlSecNaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  A : Type
  [a : Leanify.Types.SmallCategory A]
  [h : HasWeakSheafify J A]
  [k : HasGlobalSectionsFunctor J A]
  X : A
  Y : A
  F : Sheaf J A
  f : X ⟶ Y
  g : (Functor.const Cᵒᵖ).obj Y ⟶ F.obj
abbrev JFShGlSecNaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShGlSecNaQData C
open Classical in
noncomputable abbrev JFShGlSecNaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShGlSecNaQInputOf C) : Prop := letI := S.a; letI := S.h; letI := S.k; Sheaf.ΓHomEquiv (F := S.F) ((Functor.const Cᵒᵖ).map S.f ≫ S.g) = S.f ≫ Sheaf.ΓHomEquiv (F := S.F) S.g
end SheafGlobalSectionNaturality
section SheafAdjunctionCounitMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShAdjCounQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  F : D ⥤ E
  G : E ⥤ D
  [h : HasWeakSheafify J D]
  [k : J.HasSheafCompose F]
  a : G ⊣ F
  Y : Sheaf J D
abbrev JFShAdjCounQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShAdjCounQData C
open Classical in
noncomputable abbrev JFShAdjCounQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShAdjCounQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.k; ((Sheaf.adjunction S.J S.a).counit.app S.Y).hom = sheafifyLift S.J ((S.a.whiskerRight Cᵒᵖ).counit.app S.Y.obj) S.Y.property
end SheafAdjunctionCounitMaps
section ShrunkHomRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShrHmRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFShrHmRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShrHmRecQData C
open Classical in
noncomputable abbrev JFShrHmRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShrHmRecQInputOf C) : S.X ⟶ S.Y := let e := ShrinkHoms.equivalence.{0} C; e.inverse.map (e.functor.map S.f)
open Classical in
noncomputable abbrev JFShrHmRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShrHmRecQInputOf C) : S.X ⟶ S.Y := S.f
end ShrunkHomRecovery
section RelationDualityMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRelDuMapQData (C : Type) where
  Y : Type
  f : RelCat.Hom C Y
abbrev JFRelDuMapQInputOf (C : Type) := JFRelDuMapQData C
open Classical in
noncomputable abbrev JFRelDuMapQLawOf {C : Type} (S : JFRelDuMapQInputOf C) : Prop := (RelCat.opEquivalence.functor.map (X := C) (Y := S.Y) S.f).unop.rel = S.f.rel.inv
end RelationDualityMaps
section InducedDescentComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndDescCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  M : F.obj (.mk (op A))
  i : I
abbrev JFIndDescCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndDescCpQData C
open Classical in
noncomputable abbrev JFIndDescCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndDescCpQInputOf C) : Prop := (Pseudofunctor.DescentData.ofObj (F := S.F) (f := S.f) S.M).obj S.i = (S.F.map (S.f S.i).op.toLoc).toFunctor.obj S.M
end InducedDescentComponents
section PulledDescentTransitions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPullDescTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  D : F.DescentData f
  J : Type
  B : C
  Y : J → C
  g : ∀ j, Y j ⟶ B
  p : B ⟶ A
  a : J → I
  u : ∀ j, Y j ⟶ X (a j)
  w : ∀ j, u j ≫ f (a j) = g j ≫ p
  j : J
  k : J
  Z : C
  t : Z ⟶ B
  l : Z ⟶ Y j
  r : Z ⟶ Y k
  h : l ≫ g j = t
  m : r ≫ g k = t
abbrev JFPullDescTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullDescTrQData C
open Classical in
noncomputable abbrev JFPullDescTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullDescTrQInputOf C) : Prop := (Pseudofunctor.DescentData.pullFunctorObj (α := S.a) (p' := S.u) S.w S.D).hom S.t S.l S.r S.h S.m = Pseudofunctor.DescentData.pullFunctorObjHom (α := S.a) (p' := S.u) S.w S.D S.t S.l S.r S.h S.m
end PulledDescentTransitions
section DescentIdentityComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDesIdCmpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  D : F.DescentData f
  i : I
abbrev JFDesIdCmpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDesIdCmpQData C
open Classical in
noncomputable abbrev JFDesIdCmpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDesIdCmpQInputOf C) : Prop := ((Pseudofunctor.DescentData.pullFunctorIdIso S.F S.A (f := S.f)).hom.app S.D).hom S.i = (S.F.mapId (.mk (op (S.X S.i)))).hom.toNatTrans.app (S.D.obj S.i)
end DescentIdentityComparisons
section DescentComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDesCmpCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  D : F.DescentData f
  J : Type
  B : C
  Y : J → C
  g : ∀ j, Y j ⟶ B
  p : B ⟶ A
  a : J → I
  u : ∀ j, Y j ⟶ X (a j)
  w : ∀ j, u j ≫ f (a j) = g j ≫ p
  b : J → I
  v : ∀ j, Y j ⟶ X (b j)
  t : ∀ j, v j ≫ f (b j) = g j ≫ p
  j : J
abbrev JFDesCmpCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDesCmpCpQData C
open Classical in
noncomputable abbrev JFDesCmpCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDesCmpCpQInputOf C) : Prop := let e := Pseudofunctor.DescentData.pullFunctorIso S.F (α := S.a) (p' := S.u) (β := S.b) (p'' := S.v) S.w S.t; (e.hom.app S.D).hom S.j = S.D.hom (S.g S.j ≫ S.p) (S.u S.j) (S.v S.j) (S.w S.j) (S.t S.j)
end DescentComparisonComponents
section DescentEquivalenceComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDesEqCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  D : F.DescentData f
  J : Type
  B : C
  Y : J → C
  g : ∀ j, Y j ⟶ B
  p : B ≅ A
  a : J → I
  u : ∀ j, Y j ⟶ X (a j)
  w : ∀ j, u j ≫ f (a j) = g j ≫ p.hom
  b : I → J
  v : ∀ i, X i ⟶ Y (b i)
  t : ∀ i, v i ≫ g (b i) = f i ≫ p.inv
  j : J
abbrev JFDesEqCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDesEqCpQData C
open Classical in
noncomputable abbrev JFDesEqCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDesEqCpQInputOf C) : Prop := let e := Pseudofunctor.DescentData.pullFunctorEquivalence S.F S.p (α := S.a) (p' := S.u) (β := S.b) (q' := S.v) S.w S.t; (e.functor.obj S.D).obj S.j = (S.F.map (S.u S.j).op.toLoc).toFunctor.obj (S.D.obj (S.a S.j))
end DescentEquivalenceComponents
section DescentCompositeComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDesComCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  D : F.DescentData f
  J : Type
  B : C
  Y : J → C
  g : ∀ j, Y j ⟶ B
  p : B ⟶ A
  a : J → I
  u : ∀ j, Y j ⟶ X (a j)
  w : ∀ j, u j ≫ f (a j) = g j ≫ p
  K : Type
  Z : C
  V : K → C
  h : ∀ k, V k ⟶ Z
  q : Z ⟶ B
  b : K → J
  v : ∀ k, V k ⟶ Y (b k)
  t : ∀ k, v k ≫ g (b k) = h k ≫ q
  k : K
abbrev JFDesComCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDesComCpQData C
open Classical in
noncomputable abbrev JFDesComCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDesComCpQInputOf C) : Prop := let e := Pseudofunctor.DescentData.pullFunctorCompIso S.F (α := S.a) (p' := S.u) (β := S.b) (q' := S.v) (r' := fun k => S.v k ≫ S.u (S.b k)) S.w S.t (S.q ≫ S.p) rfl (fun _ => rfl); (e.hom.app S.D).hom S.k = (S.F.mapComp (S.u (S.b S.k)).op.toLoc (S.v S.k).op.toLoc).inv.toNatTrans.app (S.D.obj (S.a (S.b S.k)))
end DescentCompositeComparisons
section DescentIsomorphismComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDesIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  D : F.DescentData f
  E : F.DescentData f
  e : ∀ i, D.obj i ≅ E.obj i
  w : ∀ ⦃Y : C⦄ (q : Y ⟶ A) ⦃i j : I⦄ (l : Y ⟶ X i) (r : Y ⟶ X j) (h : l ≫ f i = q) (m : r ≫ f j = q), (F.map l.op.toLoc).toFunctor.map (e i).hom ≫ E.hom q l r h m = D.hom q l r h m ≫ (F.map r.op.toLoc).toFunctor.map (e j).hom
  i : I
abbrev JFDesIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDesIsoCpQData C
open Classical in
noncomputable abbrev JFDesIsoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDesIsoCpQInputOf C) : Prop := let e := Pseudofunctor.DescentData.isoMk (D₁ := S.D) (D₂ := S.E) S.e S.w; e.hom.hom S.i = (S.e S.i).hom ∧ e.inv.hom S.i = (S.e S.i).inv
end DescentIsomorphismComponents
section ChosenDescentIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChDesIsoCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  A : C
  X : I → C
  f : ∀ i, X i ⟶ A
  s : ∀ i j, ChosenPullback (f i) (f j)
  t : ∀ i j k, ChosenPullback₃ (s i j) (s j k) (s i k)
  D : F.DescentData' s t
  E : F.DescentData' s t
  e : ∀ i, D.obj i ≅ E.obj i
  w : ∀ i j, (F.map (s i j).p₁.op.toLoc).toFunctor.map (e i).hom ≫ E.hom i j = D.hom i j ≫ (F.map (s i j).p₂.op.toLoc).toFunctor.map (e j).hom
  i : I
abbrev JFChDesIsoCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChDesIsoCpQData C
open Classical in
noncomputable abbrev JFChDesIsoCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChDesIsoCpQInputOf C) : Prop := let e := Pseudofunctor.DescentData'.isoMk (D₁ := S.D) (D₂ := S.E) S.e S.w; e.hom.hom S.i = (S.e S.i).hom ∧ e.inv.hom S.i = (S.e S.i).inv
end ChosenDescentIsoComponents
section StructuredArrowSubobjectFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStructuredArrowSubobjectFacQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasFiniteLimits C]
  F : C ⥤ D
  [p : PreservesFiniteLimits F]
  X : D
  A : StructuredArrow X F
  P : Subobject A
abbrev JFStructuredArrowSubobjectFacQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStructuredArrowSubobjectFacQData C
open Classical in
noncomputable abbrev JFStructuredArrowSubobjectFacQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStructuredArrowSubobjectFacQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.p; ∃ q, q ≫ S.F.map (StructuredArrow.projectSubobject S.P).arrow = S.A.hom
end StructuredArrowSubobjectFactorizations
section CostructuredArrowQuotientFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCostructuredArrowQuotientFacQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasFiniteColimits C]
  F : C ⥤ D
  [p : PreservesFiniteColimits F]
  X : D
  A : CostructuredArrow F X
  P : Subobject (op A)
abbrev JFCostructuredArrowQuotientFacQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCostructuredArrowQuotientFacQData C
open Classical in
noncomputable abbrev JFCostructuredArrowQuotientFacQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCostructuredArrowQuotientFacQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.p; ∃ q, S.F.map (CostructuredArrow.projectQuotient S.P).arrow.unop ≫ q = S.A.hom
end CostructuredArrowQuotientFactorizations
section StructuredDualArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrDuArRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : C
  A : StructuredArrow X F
abbrev JFStrDuArRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrDuArRecQData C
open Classical in
noncomputable abbrev JFStrDuArRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrDuArRecQInputOf C) : Prop := letI := S.d; ((StructuredArrow.toCostructuredArrow S.F S.X).obj (op S.A)).hom = S.A.hom.op
end StructuredDualArrowRecovery
section StructuredCommaProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrComProjQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  F : D ⥤ C
  G : E ⥤ C
  X : D
  A : StructuredArrow X (Comma.fst F G)
abbrev JFStrComProjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrComProjQData C
open Classical in
noncomputable abbrev JFStrComProjQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrComProjQInputOf C) : Prop := letI := S.d; letI := S.e; let a := (StructuredArrow.ofCommaSndEquivalence S.F S.G S.X).functor.obj S.A; a.left.hom = S.A.hom ∧ a.hom = S.A.right.hom
end StructuredCommaProjections
section StructuredArrowProductComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrArProdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  B : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [b : Leanify.Types.SmallCategory B]
  F : C ⥤ D
  G : E ⥤ B
  X : D
  Y : B
  A : StructuredArrow (X, Y) (F.prod G)
abbrev JFStrArProdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrArProdCpQData C
open Classical in
noncomputable abbrev JFStrArProdCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrArProdCpQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; let a := (StructuredArrow.prodEquivalence S.X S.Y S.F S.G).functor.obj S.A; a.1.hom = S.A.hom.1 ∧ a.2.hom = S.A.hom.2
end StructuredArrowProductComponents
section StructuredFunctorComparison
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrFunCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  B : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [b : Leanify.Types.SmallCategory B]
  L : D
  M : B
  R : C ⥤ D
  T : E ⥤ B
  F : C ⥤ E
  G : D ⥤ B
  a : M ⟶ G.obj L
  u : R ⋙ G ⟶ F ⋙ T
  A : StructuredArrow L R
  H : C ⥤ E
  K : D ⥤ B
  i : F ≅ H
  j : G ≅ K
  t : M ⟶ K.obj L
  v : R ⋙ K ⟶ H ⋙ T
  h : a = t ≫ j.inv.app L
  w : u ≫ Functor.whiskerRight i.hom T = Functor.whiskerLeft R j.hom ≫ v
abbrev JFStrFunCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrFunCpQData C
open Classical in
noncomputable abbrev JFStrFunCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrFunCpQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; ((StructuredArrow.map₂Congr S.a S.u S.i S.j S.t S.v S.h S.w).hom.app S.A).right = S.i.hom.app S.A.right
end StructuredFunctorComparison
section StructuredFunctorComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrFunComQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  B : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [b : Leanify.Types.SmallCategory B]
  L : D
  M : B
  R : C ⥤ D
  T : E ⥤ B
  F : C ⥤ E
  G : D ⥤ B
  a : M ⟶ G.obj L
  u : R ⋙ G ⟶ F ⋙ T
  J : Type
  K : Type
  [j : Leanify.Types.SmallCategory J]
  [k : Leanify.Types.SmallCategory K]
  X : K
  V : J ⥤ K
  H : J ⥤ C
  I : K ⥤ D
  t : L ⟶ I.obj X
  v : V ⋙ I ⟶ H ⋙ R
  A : StructuredArrow X V
abbrev JFStrFunComQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrFunComQData C
open Classical in
noncomputable abbrev JFStrFunComQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrFunComQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; letI := S.j; letI := S.k; ((StructuredArrow.map₂CompMap₂Iso S.a S.u S.t S.v).hom.app S.A).right = 𝟙 (S.F.obj (S.H.obj S.A.right))
end StructuredFunctorComposition
section StructuredFunctorEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrFunEqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  B : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [b : Leanify.Types.SmallCategory B]
  L : D
  M : B
  R : C ⥤ D
  T : E ⥤ B
  F : C ≌ E
  G : D ≌ B
  a : M ⟶ G.functor.obj L
  t : L ⟶ G.inverse.obj M
  u : R ⋙ G.functor ⟶ F.functor ⋙ T
  v : T ⋙ G.inverse ⟶ F.inverse ⋙ R
  h : a ≫ G.functor.map t = G.counitIso.inv.app _
  k : t ≫ G.inverse.map a = G.unitIso.hom.app _
  w : (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv ≫ Functor.whiskerRight F.unitIso.hom _ ≫ (Functor.associator ..).hom = Functor.whiskerLeft R G.unitIso.hom ≫ (Functor.associator ..).inv ≫ Functor.whiskerRight u _ ≫ (Functor.associator ..).hom ≫ Functor.whiskerLeft _ v
  z : Functor.whiskerRight v G.functor ≫ (Functor.associator ..).hom ≫ Functor.whiskerLeft _ u ≫ (Functor.associator ..).inv ≫ Functor.whiskerRight F.counitIso.hom _ = (Functor.associator ..).hom ≫ Functor.whiskerLeft _ G.counitIso.hom ≫ (Functor.rightUnitor _).hom ≫ (Functor.leftUnitor _).inv
  A : StructuredArrow L R
abbrev JFStrFunEqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrFunEqVlQData C
open Classical in
noncomputable abbrev JFStrFunEqVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrFunEqVlQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.b; let e := StructuredArrow.map₂Iso (F := S.F) (G := S.G) S.a S.t S.u S.v S.h S.k S.w S.z; (e.functor.obj S.A).right = S.F.functor.obj S.A.right
end StructuredFunctorEquivalenceValues
section BinaryCoalgebraEquivalenceMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBinCoalgebraEqMapQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasBinaryProducts C]
  X : C
  A : Comonad.Coalgebra (prodComonad X)
abbrev JFBinCoalgebraEqMapQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBinCoalgebraEqMapQData C
open Classical in
noncomputable abbrev JFBinCoalgebraEqMapQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinCoalgebraEqMapQInputOf C) : letI := S.h; S.A.A ⟶ S.X := letI := S.h; ((coalgebraEquivOver S.X).functor.obj S.A).hom
open Classical in
noncomputable abbrev JFBinCoalgebraEqMapQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinCoalgebraEqMapQInputOf C) : letI := S.h; S.A.A ⟶ S.X := letI := S.h; S.A.a ≫ Limits.prod.fst
end BinaryCoalgebraEquivalenceMaps
section BinaryAlgebraEquivalenceMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBinAlgebraEqMapQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasBinaryCoproducts C]
  X : C
  A : Monad.Algebra (coprodMonad X)
abbrev JFBinAlgebraEqMapQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBinAlgebraEqMapQData C
open Classical in
noncomputable abbrev JFBinAlgebraEqMapQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinAlgebraEqMapQInputOf C) : letI := S.h; S.X ⟶ S.A.A := letI := S.h; ((algebraEquivUnder S.X).functor.obj S.A).hom
open Classical in
noncomputable abbrev JFBinAlgebraEqMapQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBinAlgebraEqMapQInputOf C) : letI := S.h; S.X ⟶ S.A.A := letI := S.h; Limits.coprod.inl ≫ S.A.a
end BinaryAlgebraEquivalenceMaps
section SubmonoidFunctorLiftRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSubMonFnLfRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ MonCat.{0}
  G : C ⥤ MonCat.{0}
  p : F ⟶ G
  T : SubmonoidFunctor G
  h : SubmonoidFunctor.image p ⊤ ≤ T
abbrev JFSubMonFnLfRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSubMonFnLfRecQData C
open Classical in
noncomputable abbrev JFSubMonFnLfRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSubMonFnLfRecQInputOf C) : Prop := SubmonoidFunctor.lift S.p S.T S.h ≫ S.T.ι = S.p
end SubmonoidFunctorLiftRecovery
section SubmonoidFunctorPreimageMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSubMonFnPiQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ MonCat.{0}
  G : C ⥤ MonCat.{0}
  p : F ⟶ G
  T : SubmonoidFunctor G
  X : C
  x : F.obj X
abbrev JFSubMonFnPiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSubMonFnPiQData C
open Classical in
noncomputable abbrev JFSubMonFnPiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSubMonFnPiQInputOf C) : Prop := S.x ∈ (SubmonoidFunctor.comap S.p S.T).obj S.X ↔ S.p.app S.X S.x ∈ S.T.obj S.X
end SubmonoidFunctorPreimageMembership
section AbelianOppositeImageFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbOppImgFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
abbrev JFAbOppImgFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbOppImgFaQData C
open Classical in
noncomputable abbrev JFAbOppImgFaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbOppImgFaQInputOf C) : Prop := letI := S.a; (Limits.image.ι S.f.unop).op ≫ (imageUnopOp S.f).hom = Limits.factorThruImage S.f
end AbelianOppositeImageFactors
section OppositeHomEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOppHomEqVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
abbrev JFOppHomEqVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOppHomEqVlQData C
open Classical in
noncomputable abbrev JFOppHomEqVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOppHomEqVlQInputOf C) : S.Y.unop ⟶ S.X.unop := opEquiv S.X S.Y S.f
open Classical in
noncomputable abbrev JFOppHomEqVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOppHomEqVlQInputOf C) : S.Y.unop ⟶ S.X.unop := S.f.unop
end OppositeHomEquivalenceValues
section FunctorPairEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnPrEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : C ⥤ E
  X : C
abbrev JFFnPrEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnPrEvQData C
open Classical in
noncomputable abbrev JFFnPrEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnPrEvQInputOf C) : Prop := letI := S.d; letI := S.e; ((functorProdFunctorEquiv C S.D S.E).functor.obj (S.F, S.G)).obj S.X = (S.F.obj S.X, S.G.obj S.X)
end FunctorPairEvaluation
section CoyonedaPairingActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoPairAcQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  F : C ⥤ Type
  G : C ⥤ Type
  t : F ⟶ G
  r : coyoneda.obj (op X) ⟶ F
abbrev JFCoYoPairAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoPairAcQData C
open Classical in
noncomputable abbrev JFCoYoPairAcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoPairAcQInputOf C) : Prop := (coyonedaPairing C).map (X := (S.X, S.F)) (Y := (S.Y, S.G)) (S.f, S.t) S.r = coyoneda.map S.f.op ≫ S.r ≫ S.t
end CoyonedaPairingActions
section SumSwapInclusionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSumSwInclCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  Y : D
abbrev JFSumSwInclCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSumSwInclCpQData C
open Classical in
noncomputable abbrev JFSumSwInclCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSumSwInclCpQInputOf C) : Prop := letI := S.d; (CategoryTheory.Sum.swapCompInl C S.D).hom.app S.X = 𝟙 _ ∧ (CategoryTheory.Sum.swapCompInr C S.D).hom.app S.Y = 𝟙 _
end SumSwapInclusionComponents
section SumSwapFunctorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSumSwFnCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  F : C ⊕ D ⥤ E
  X : C
  Y : D
abbrev JFSumSwFnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSumSwFnCpQData C
open Classical in
noncomputable abbrev JFSumSwFnCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSumSwFnCpQInputOf C) : Prop := letI := S.d; letI := S.e; let t := (CategoryTheory.Sum.Swap.equivalenceFunctorEquivFunctorIso (A := C) (A' := S.D) (B := S.E)).hom.app S.F; t.1.app S.Y = 𝟙 _ ∧ t.2.app S.X = 𝟙 _
end SumSwapFunctorComparisons
section TransfiniteCompositionTransportLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrfCpTrLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [o : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  X : C
  Y : C
  U : C
  V : C
  f : X ⟶ Y
  g : U ⟶ V
  c : TransfiniteCompositionOfShape J f
  e : Arrow.mk f ≅ Arrow.mk g
  j : J
abbrev JFTrfCpTrLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrfCpTrLegQData C
open Classical in
noncomputable abbrev JFTrfCpTrLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrfCpTrLegQInputOf C) : letI := S.l; letI := S.o; letI := S.s; letI := S.w; S.c.F.obj S.j ⟶ S.V := letI := S.l; letI := S.o; letI := S.s; letI := S.w; (S.c.ofArrowIso S.e).incl.app S.j
open Classical in
noncomputable abbrev JFTrfCpTrLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrfCpTrLegQInputOf C) : letI := S.l; letI := S.o; letI := S.s; letI := S.w; S.c.F.obj S.j ⟶ S.V := letI := S.l; letI := S.o; letI := S.s; letI := S.w; S.c.incl.app S.j ≫ S.e.hom.right
end TransfiniteCompositionTransportLegs
section TransfiniteCompositionImageLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrfCpImLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [o : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : D
  Y : D
  f : X ⟶ Y
  c : TransfiniteCompositionOfShape J f
  H : D ⥤ C
  [p : PreservesWellOrderContinuousOfShape J H]
  [q : PreservesColimitsOfShape J H]
  j : J
abbrev JFTrfCpImLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrfCpImLegQData C
open Classical in
noncomputable abbrev JFTrfCpImLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrfCpImLegQInputOf C) : letI := S.l; letI := S.o; letI := S.s; letI := S.w; letI := S.d; S.H.obj (S.c.F.obj S.j) ⟶ S.H.obj S.Y := letI := S.l; letI := S.o; letI := S.s; letI := S.w; letI := S.d; letI := S.p; letI := S.q; (S.c.map S.H).incl.app S.j
open Classical in
noncomputable abbrev JFTrfCpImLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrfCpImLegQInputOf C) : letI := S.l; letI := S.o; letI := S.s; letI := S.w; letI := S.d; S.H.obj (S.c.F.obj S.j) ⟶ S.H.obj S.Y := letI := S.l; letI := S.o; letI := S.s; letI := S.w; letI := S.d; S.H.map (S.c.incl.app S.j)
end TransfiniteCompositionImageLegs
section HorizontalTwoSquareWhiskering
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHorizontalTwSqWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  U : C ⥤ D
  V : E ⥤ A
  f : U ⟶ T
  g : B ⟶ V
abbrev JFHorizontalTwSqWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHorizontalTwSqWhQData C
open Classical in
noncomputable abbrev JFHorizontalTwSqWhQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHorizontalTwSqWhQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; (S.w.whiskerHorizontal S.f S.g).natTrans = (Functor.whiskerRight S.f S.R ≫ S.w.natTrans) ≫ Functor.whiskerLeft S.L S.g
end HorizontalTwoSquareWhiskering
section VerticalTwoSquareWhiskering
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVerticalTwSqWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  U : C ⥤ E
  V : D ⥤ A
  f : L ⟶ U
  g : V ⟶ R
abbrev JFVerticalTwSqWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFVerticalTwSqWhQData C
open Classical in
noncomputable abbrev JFVerticalTwSqWhQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVerticalTwSqWhQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; (S.w.whiskerVertical S.f S.g).natTrans = Functor.whiskerLeft S.T S.g ≫ S.w.natTrans ≫ Functor.whiskerRight S.f S.B
end VerticalTwoSquareWhiskering
section TwoSquareFactorizationExchange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwoSqFacExQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  X : D
  Y : E
  g : R.obj X ⟶ B.obj Y
  f : w.StructuredArrowRightwards g
abbrev JFTwoSqFacExQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwoSqFacExQData C
open Classical in
noncomputable abbrev JFTwoSqFacExQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwoSqFacExQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; let t := (TwoSquare.EquivalenceJ.functor S.w S.g).obj S.f; let u := (TwoSquare.EquivalenceJ.inverse S.w S.g).obj t; u.right.hom = S.f.right.hom ∧ u.hom.left = S.f.hom.left
end TwoSquareFactorizationExchange
section TwoSquareDualFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwoSqDuFacQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  X : Dᵒᵖ
  Y : Eᵒᵖ
  g : B.op.obj Y ⟶ R.op.obj X
  f : w.op.StructuredArrowRightwards g
abbrev JFTwoSqDuFacQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTwoSqDuFacQData C
open Classical in
noncomputable abbrev JFTwoSqDuFacQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTwoSqDuFacQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; let t := (S.w.structuredArrowRightwardsOpEquivalence S.g).functor.obj (op S.f); t.left.hom = S.f.right.hom.unop ∧ t.hom.right = S.f.hom.left.unop
end TwoSquareDualFactors
section LeftKanBaseChangeCriteria
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKanLeftBaseCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [h : ∀ F : C ⥤ V, L.HasLeftKanExtension F]
  [k : ∀ F : D ⥤ V, R.HasLeftKanExtension F]
  F : D ⥤ V
abbrev JFKanLeftBaseCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKanLeftBaseCrQData C
open Classical in
noncomputable abbrev JFKanLeftBaseCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKanLeftBaseCrQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.v; letI := S.h; letI := S.k; IsIso (S.w.lanBaseChange.app S.F) ↔ Functor.IsLeftKanExtension (S.B ⋙ S.R.lan.obj S.F) ((Functor.LeftExtension.mk _ (S.R.lanUnit.app S.F)).compTwoSquare S.w).hom
end LeftKanBaseChangeCriteria
section RightKanBaseChangeCriteria
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKanRightBaseCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  A : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  V : Type
  [v : Leanify.Types.SmallCategory V]
  [h : ∀ F : C ⥤ V, T.HasRightKanExtension F]
  [k : ∀ F : E ⥤ V, B.HasRightKanExtension F]
  F : E ⥤ V
abbrev JFKanRightBaseCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKanRightBaseCrQData C
open Classical in
noncomputable abbrev JFKanRightBaseCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKanRightBaseCrQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.v; letI := S.h; letI := S.k; IsIso (S.w.ranBaseChange.app S.F) ↔ Functor.IsRightKanExtension (S.R ⋙ S.B.ran.obj S.F) ((Functor.RightExtension.mk _ (S.B.ranCounit.app S.F)).compTwoSquare S.w).hom
end RightKanBaseChangeCriteria
section YonedaPairingActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoPairAcQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  t : F ⟶ G
  r : yoneda.obj Y ⟶ F
abbrev JFYoPairAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoPairAcQData C
open Classical in
noncomputable abbrev JFYoPairAcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoPairAcQInputOf C) : Prop := (yonedaPairing C).map (X := (op S.Y, S.F)) (Y := (op S.X, S.G)) (S.f.op, S.t) S.r = yoneda.map S.f ≫ S.r ≫ S.t
end YonedaPairingActions
section YonedaFunctorArrowImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoFnArImQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFYoFnArImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoFnArImQData C
open Classical in
noncomputable abbrev JFYoFnArImQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoFnArImQInputOf C) : letI := S.d; S.F.obj S.X ⟶ S.F.obj S.Y := letI := S.d; (yonedaMap S.F S.Y).app (op S.X) S.f
open Classical in
noncomputable abbrev JFYoFnArImQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoFnArImQInputOf C) : letI := S.d; S.F.obj S.X ⟶ S.F.obj S.Y := letI := S.d; S.F.map S.f
end YonedaFunctorArrowImages
section TypeSheafGluingEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTyShGlEvQData (C : Type) where
  F : (Type 0)ᵒᵖ ⥤ Type
  h : Presheaf.IsSheaf typesGrothendieckTopology F
  f : C → F.obj (op PUnit)
abbrev JFTyShGlEvQInputOf (C : Type) := JFTyShGlEvQData C
open Classical in
noncomputable abbrev JFTyShGlEvQLawOf {C : Type} (S : JFTyShGlEvQInputOf C) : Prop := (equivYoneda S.F S.h).inv.app (op C) (TypeCat.ofHom S.f) = typesGlue S.F ((isSheaf_iff_isSheaf_of_type _ _).1 S.h) C S.f
end TypeSheafGluingEvaluation
section ShiftInverseArrowMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShInvArMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddGroup A]
  [h : HasShift C A]
  i : A
  j : A
  e : i + j = 0
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFShInvArMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShInvArMpQData C
open Classical in
noncomputable abbrev JFShInvArMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShInvArMpQInputOf C) : letI := S.a; letI := S.h; (shiftFunctor C S.j).obj S.X ⟶ (shiftFunctor C S.j).obj S.Y := letI := S.a; letI := S.h; (shiftEquiv' C S.i S.j S.e).inverse.map S.f
open Classical in
noncomputable abbrev JFShInvArMpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShInvArMpQInputOf C) : letI := S.a; letI := S.h; (shiftFunctor C S.j).obj S.X ⟶ (shiftFunctor C S.j).obj S.Y := letI := S.a; letI := S.h; (shiftFunctor C S.j).map S.f
end ShiftInverseArrowMaps
section StrictInitialFullSliceChoice
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrInitialFSlChQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : Limits.HasStrictInitialObjects C]
  X : C
  h : Limits.IsInitial X
abbrev JFStrInitialFSlChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrInitialFSlChQData C
open Classical in
noncomputable abbrev JFStrInitialFSlChQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrInitialFSlChQInputOf C) : S.X ⟶ S.X := letI := S.s; ((overEquivOfIsInitial.{0} S.X S.h).inverse.obj ⟨PUnit.unit⟩).hom
open Classical in
noncomputable abbrev JFStrInitialFSlChQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrInitialFSlChQInputOf C) : S.X ⟶ S.X := 𝟙 S.X
end StrictInitialFullSliceChoice
section StrictTerminalFullSliceChoice
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStrTerminalFSlChQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : Limits.HasStrictTerminalObjects C]
  X : C
  h : Limits.IsTerminal X
abbrev JFStrTerminalFSlChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStrTerminalFSlChQData C
open Classical in
noncomputable abbrev JFStrTerminalFSlChQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrTerminalFSlChQInputOf C) : S.X ⟶ S.X := letI := S.s; ((underEquivOfIsTerminal.{0} S.X S.h).inverse.obj ⟨PUnit.unit⟩).hom
open Classical in
noncomputable abbrev JFStrTerminalFSlChQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStrTerminalFSlChQInputOf C) : S.X ⟶ S.X := 𝟙 S.X
end StrictTerminalFullSliceChoice
section OrdinalDiagramRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrdDiResQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : Fin (n + 1) ⥤ C
  i : Fin n
abbrev JFOrdDiResQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrdDiResQData C
open Classical in
noncomputable abbrev JFOrdDiResQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrdDiResQInputOf C) : Prop := ((Fin.castSuccFunctor S.n) ⋙ S.F).obj S.i = S.F.obj S.i.castSucc ∧ ((Fin.succFunctor S.n) ⋙ S.F).obj S.i = S.F.obj S.i.succ
end OrdinalDiagramRestrictions
section InverseAssociatorInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSumInvAsIncQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  X : C
  Y : D
  Z : E
abbrev JFSumInvAsIncQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSumInvAsIncQData C
open Classical in
noncomputable abbrev JFSumInvAsIncQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSumInvAsIncQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.sum.inlCompInverseAssociator C S.D S.E).hom.app S.X = 𝟙 _ ∧ (CategoryTheory.sum.inlCompInrCompInverseAssociator C S.D S.E).hom.app S.Y = 𝟙 _ ∧ (CategoryTheory.sum.inrCompInrCompInverseAssociator C S.D S.E).hom.app S.Z = 𝟙 _
end InverseAssociatorInclusions
section PartialMapEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFParMapEqVlQData (C : Type) where
  Y : Type
  e : C ≃ Y
  x : C
abbrev JFParMapEqVlQInputOf (C : Type) := JFParMapEqVlQData C
open Classical in
noncomputable abbrev JFParMapEqVlQLawOf {C : Type} (S : JFParMapEqVlQInputOf C) : Prop := (PartialFun.Iso.mk (α := PartialFun.of C) (β := PartialFun.of S.Y) S.e).hom S.x = Part.some (S.e S.x)
end PartialMapEquivalenceValues
section ChosenFiberLiftMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChFibLfMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [h : HasFibers.{0,0} F]
  X : D
  a : HasFibers.Fib F X
  b : HasFibers.Fib F X
  f : (HasFibers.ι (p := F) X).obj a ⟶ (HasFibers.ι (p := F) X).obj b
  [i : Functor.IsHomLift F (𝟙 X) f]
abbrev JFChFibLfMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChFibLfMpQData C
open Classical in
noncomputable abbrev JFChFibLfMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChFibLfMpQInputOf C) : letI := S.d; letI := S.h; (HasFibers.ι (p := S.F) S.X).obj S.a ⟶ (HasFibers.ι (p := S.F) S.X).obj S.b := letI := S.d; letI := S.h; letI := S.i; (HasFibers.ι (p := S.F) S.X).map (HasFibers.Fib.homMk (a := S.a) (b := S.b) S.f)
open Classical in
noncomputable abbrev JFChFibLfMpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChFibLfMpQInputOf C) : letI := S.d; letI := S.h; (HasFibers.ι (p := S.F) S.X).obj S.a ⟶ (HasFibers.ι (p := S.F) S.X).obj S.b := S.f
end ChosenFiberLiftMaps
section ActionEquivalenceUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcEqUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [m : Monoid G]
  X : Action C G
abbrev JFAcEqUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcEqUnVlQData C
open Classical in
noncomputable abbrev JFAcEqUnVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcEqUnVlQInputOf C) : letI := S.m; S.X.V ⟶ S.X.V := letI := S.m; (Action.FunctorCategoryEquivalence.unitIso.hom.app S.X).hom
open Classical in
noncomputable abbrev JFAcEqUnVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcEqUnVlQInputOf C) : letI := S.m; S.X.V ⟶ S.X.V := letI := S.m; 𝟙 S.X.V
end ActionEquivalenceUnitValues
section ActionEquivalenceCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcEqCoVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [m : Monoid G]
  F : SingleObj G ⥤ C
  X : SingleObj G
abbrev JFAcEqCoVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcEqCoVlQData C
open Classical in
noncomputable abbrev JFAcEqCoVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcEqCoVlQInputOf C) : letI := S.m; S.F.obj S.X ⟶ S.F.obj S.X := letI := S.m; (Action.FunctorCategoryEquivalence.counitIso.hom.app S.F).app S.X
open Classical in
noncomputable abbrev JFAcEqCoVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcEqCoVlQInputOf C) : letI := S.m; S.F.obj S.X ⟶ S.F.obj S.X := letI := S.m; 𝟙 (S.F.obj S.X)
end ActionEquivalenceCounitValues
section ActionRestrictionCongruence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcResCgQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  H : Type
  [m : Monoid G]
  [n : Monoid H]
  f : G →* H
  g : G →* H
  e : f = g
  X : Action C H
abbrev JFAcResCgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcResCgQData C
open Classical in
noncomputable abbrev JFAcResCgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcResCgQInputOf C) : letI := S.n; S.X.V ⟶ S.X.V := letI := S.m; letI := S.n; ((Action.resCongr C S.e).hom.app S.X).hom
open Classical in
noncomputable abbrev JFAcResCgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcResCgQInputOf C) : letI := S.n; S.X.V ⟶ S.X.V := letI := S.n; 𝟙 S.X.V
end ActionRestrictionCongruence
section RegularTensorActionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRegTenAcVlQData (C : Type) where
  [g : Group C]
  X : Action (Type 0) C
  a : C
  x : X.V
abbrev JFRegTenAcVlQInputOf (C : Type) := JFRegTenAcVlQData C
open Classical in
noncomputable abbrev JFRegTenAcVlQLawOf {C : Type} (S : JFRegTenAcVlQInputOf C) : Prop := letI := S.g; (Action.leftRegularTensorIso C S.X).hom.hom (S.a, S.x) = (S.a, S.X.ρ S.a⁻¹ S.x)
end RegularTensorActionValues
section DiagonalActionCoordinateDifferences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiagAcDifQData (C : Type) where
  [g : Group C]
  n : ℕ
  f : Fin (n + 1) → C
abbrev JFDiagAcDifQInputOf (C : Type) := JFDiagAcDifQData C
open Classical in
noncomputable abbrev JFDiagAcDifQLawOf {C : Type} (S : JFDiagAcDifQInputOf C) : Prop := letI := S.g; (Action.diagonalSuccIsoTensorTrivial C S.n).hom.hom S.f = (S.f 0, fun i : Fin S.n => (S.f (Fin.castSucc i))⁻¹ * S.f i.succ)
end DiagonalActionCoordinateDifferences
section DiagonalActionCoordinateSplitting
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiagAcSplQData (C : Type) where
  [m : Monoid C]
  n : ℕ
  f : Fin (n + 1) → C
abbrev JFDiagAcSplQInputOf (C : Type) := JFDiagAcSplQData C
open Classical in
noncomputable abbrev JFDiagAcSplQLawOf {C : Type} (S : JFDiagAcSplQInputOf C) : Prop := letI := S.m; (Action.diagonalSuccIsoTensorDiagonal C S.n).hom.hom S.f = (S.f 0, fun i : Fin S.n => S.f i.succ)
end DiagonalActionCoordinateSplitting
section AbelianMonoLiftFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbMonoLfFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  T : C
  f : X ⟶ Y
  [m : Mono f]
  g : T ⟶ Y
  h : g ≫ cokernel.π f = 0
abbrev JFAbMonoLfFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbMonoLfFaQData C
open Classical in
noncomputable abbrev JFAbMonoLfFaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbMonoLfFaQInputOf C) : S.T ⟶ S.Y := letI := S.a; letI := S.m; Abelian.monoLift S.f S.g S.h ≫ S.f
open Classical in
noncomputable abbrev JFAbMonoLfFaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbMonoLfFaQInputOf C) : S.T ⟶ S.Y := S.g
end AbelianMonoLiftFactors
section AbelianImageFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbImageFacQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFAbImageFacQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbImageFacQData C
open Classical in
noncomputable abbrev JFAbImageFacQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbImageFacQInputOf C) : S.X ⟶ S.Y := letI := S.a; let t := Abelian.imageStrongEpiMonoFactorisation S.f; t.e ≫ t.m
open Classical in
noncomputable abbrev JFAbImageFacQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbImageFacQInputOf C) : S.X ⟶ S.Y := S.f
end AbelianImageFactorizations
section ActionCategoryPointRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcCatPtRecQData (C : Type) where
  M : Type
  [m : Monoid M]
  [a : MulAction M C]
  x : C
abbrev JFAcCatPtRecQInputOf (C : Type) := JFAcCatPtRecQData C
open Classical in
noncomputable abbrev JFAcCatPtRecQLawOf {C : Type} (S : JFAcCatPtRecQInputOf C) : Prop := letI := S.m; letI := S.a; ActionCategory.back (S.x : ActionCategory S.M C) = S.x
end ActionCategoryPointRecovery
section NaturalAdjunctionCorrespondenceRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNaturalAdjCorRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  t : Adjunction.CoreHomEquiv F G
abbrev JFNaturalAdjCorRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNaturalAdjCorRecQData C
open Classical in
noncomputable abbrev JFNaturalAdjCorRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNaturalAdjCorRecQInputOf C) : Prop := letI := S.d; (Adjunction.mkOfHomEquiv S.t).homEquiv = S.t.homEquiv
end NaturalAdjunctionCorrespondenceRecovery
section FullAdjunctionCorrespondenceRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFullAdjCorRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  t : Adjunction.CoreHomEquivUnitCounit F G
abbrev JFFullAdjCorRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFullAdjCorRecQData C
open Classical in
noncomputable abbrev JFFullAdjCorRecQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFullAdjCorRecQInputOf C) : Prop := letI := S.d; (Adjunction.mk' S.t).homEquiv = S.t.homEquiv
end FullAdjunctionCorrespondenceRecovery
section AdjunctionAdditiveCorrespondence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdjAddCorQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : Preadditive C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [p : Preadditive D]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  [h : F.Additive]
  X : C
  Y : D
  f : F.obj X ⟶ Y
  g : F.obj X ⟶ Y
abbrev JFAdjAddCorQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdjAddCorQData C
open Classical in
noncomputable abbrev JFAdjAddCorQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdjAddCorQInputOf C) : Prop := letI := S.c; letI := S.d; letI := S.p; letI := S.h; let e := S.a.homAddEquiv S.X S.Y; e (S.f + S.g) = e S.f + e S.g
end AdjunctionAdditiveCorrespondence
section LeftOppositeAdjunctionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOppLeftAdjUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ Dᵒᵖ
  G : D ⥤ Cᵒᵖ
  a : F ⊣ G.leftOp
abbrev JFOppLeftAdjUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOppLeftAdjUnQData C
open Classical in
noncomputable abbrev JFOppLeftAdjUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOppLeftAdjUnQInputOf C) : Prop := letI := S.d; let b := Adjunction.leftOp (F := S.F) (G := S.G) S.a; b.unit = NatTrans.unop S.a.counit ∧ b.counit = NatTrans.op S.a.unit
end LeftOppositeAdjunctionUnits
section RightOppositeAdjunctionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOppRightAdjUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ D
  G : Dᵒᵖ ⥤ C
  a : F.rightOp ⊣ G
abbrev JFOppRightAdjUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOppRightAdjUnQData C
open Classical in
noncomputable abbrev JFOppRightAdjUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOppRightAdjUnQInputOf C) : Prop := letI := S.d; let b := Adjunction.rightOp (F := S.F) (G := S.G) S.a; b.unit = NatTrans.unop S.a.counit ∧ b.counit = NatTrans.op S.a.unit
end RightOppositeAdjunctionUnits
section RightDerivedUnitUniversality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiDerUnUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  H : Type
  [d : Leanify.Types.SmallCategory D]
  [h : Leanify.Types.SmallCategory H]
  F : C ⥤ H
  L : C ⥤ D
  W : MorphismProperty C
  [a : L.IsLocalization W]
  [b : F.HasRightDerivedFunctor W]
abbrev JFRiDerUnUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiDerUnUnQData C
open Classical in
noncomputable abbrev JFRiDerUnUnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiDerUnUnQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.a; letI := S.b; (S.F.totalRightDerived S.L S.W).IsRightDerivedFunctor (S.F.totalRightDerivedUnit S.L S.W) S.W
end RightDerivedUnitUniversality
section HomologicalKernelShiftTests
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHomKerShTestQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : HasShift C ℤ]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  F : C ⥤ A
  [h : F.ShiftSequence ℤ]
  X : C
abbrev JFHomKerShTestQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHomKerShTestQData C
open Classical in
noncomputable abbrev JFHomKerShTestQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHomKerShTestQInputOf C) : Prop := letI := S.s; letI := S.a; letI := S.h; S.F.homologicalKernel S.X ↔ ∀ n : ℤ, IsZero ((S.F.shift n).obj S.X)
end HomologicalKernelShiftTests
section TypeFunctorRangeFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTypeFnRaFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  f : F ⟶ G
abbrev JFTypeFnRaFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTypeFnRaFaQData C
open Classical in
noncomputable abbrev JFTypeFnRaFaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTypeFnRaFaQInputOf C) : Prop := let t := FunctorToTypes.monoFactorisation S.f; t.e ≫ t.m = S.f
end TypeFunctorRangeFactorizations
section LeftExactWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExWhVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  E : Type
  [d : Leanify.Types.SmallCategory D]
  [e : Leanify.Types.SmallCategory E]
  F : LeftExactFunctor D E
  G : LeftExactFunctor E C
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFLeExWhVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeExWhVlQData C
open Classical in
noncomputable abbrev JFLeExWhVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeExWhVlQInputOf C) : letI := S.d; letI := S.e; S.G.obj.obj (S.F.obj.obj S.X) ⟶ S.G.obj.obj (S.F.obj.obj S.Y) := letI := S.d; letI := S.e; (((LeftExactFunctor.whiskeringRight S.D S.E C).obj S.G).obj S.F).obj.map S.f
open Classical in
noncomputable abbrev JFLeExWhVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeExWhVlQInputOf C) : letI := S.d; letI := S.e; S.G.obj.obj (S.F.obj.obj S.X) ⟶ S.G.obj.obj (S.F.obj.obj S.Y) := letI := S.d; letI := S.e; S.G.obj.map (S.F.obj.map S.f)
end LeftExactWhiskerValues

section
open CategoryTheory TopologicalSpace Opposite
structure JBLocalGermsOf where
  X : TopCat.{0}
  F : X.Presheaf (Type)
  U : Opens X
  x : U
  s : F.obj (op U)
  w : F.stalk x.val → ℝ
noncomputable abbrev JBLocalGermsPointOf (z : JBLocalGermsOf) : ℝ :=
  z.w ((z.F.toSheafify.app (op z.U) z.s).val z.x)
noncomputable abbrev JBLocalGermsImageOf (z : JBLocalGermsOf) : ℝ :=
  z.w (z.F.germ z.U z.x.val z.x.property z.s)
noncomputable abbrev JBLocalGermsGlobalOf (z : JBLocalGermsOf) : Prop :=
  (TopCat.Presheaf.Sheafify.isGerm z.F).pred (U := z.U) (z.F.toSheafify.app (op z.U) z.s).val
noncomputable abbrev JBLocalGermsLocalOf (z : JBLocalGermsOf) : Prop :=
  (TopCat.Presheaf.Sheafify.isLocallyGerm z.F).pred (U := z.U) (z.F.toSheafify.app (op z.U) z.s).val
noncomputable abbrev JBLocalGermsStalkOf (z : JBLocalGermsOf) : Prop :=
  (z.F.sheafifyStalkIso z.x.val).hom = z.F.stalkToFiber z.x.val
noncomputable abbrev JBLocalGermsInjectiveOf (z : JBLocalGermsOf) : Prop :=
  Function.Injective (z.F.stalkToFiber z.x.val)
noncomputable abbrev JBLocalGermsSurjectiveOf (z : JBLocalGermsOf) : Prop :=
  Function.Surjective (z.F.stalkToFiber z.x.val)
noncomputable abbrev JBLocalGermsEtaleOf (z : JBLocalGermsOf) : Prop :=
  ∀ h : ∀ (x : z.X) (hx : x ∈ z.U), Function.Bijective (z.F.germ z.U x hx), ∀ p, ((TopCat.Presheaf.EtaleSpace.homeomorph (F := z.F) z.U h z.x.val z.x.property p).1).val = p.val.base

end
section
open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf
structure JBSectionMatchOf where
  X : TopCat.{0}
  F : X.Sheaf (Type)
  J : Type
  U : J → Opens X
  s : ∀ i, F.obj.obj (op (U i))
  compat : TopCat.Presheaf.IsCompatible F.obj U s
  i : J
  j : J
  w : F.obj.obj (op (U i)) → ℝ
  T : Type
  A : X → Type
noncomputable abbrev JBSectionMatchPointOf (z : JBSectionMatchOf) : ℝ :=
  z.w (z.compat.sectionPairwise.val (op (Pairwise.single z.i)))
noncomputable abbrev JBSectionMatchImageOf (z : JBSectionMatchOf) : ℝ :=
  z.w (z.s z.i)
noncomputable abbrev JBSectionMatchOverlapOf (z : JBSectionMatchOf) : Prop :=
  objPairwiseOfFamily (F := z.F.obj) (U := z.U) z.s (op (Pairwise.pair z.i z.j)) = z.F.obj.map (Opens.infLERight (z.U z.i) (z.U z.j)).op (z.s z.j)
noncomputable abbrev JBSectionMatchGlueOf (z : JBSectionMatchOf) : Prop :=
  ∃! t : z.F.obj.obj (op (iSup z.U)), TopCat.Presheaf.IsGluing z.F.obj z.U z.s t
noncomputable abbrev JBSectionMatchGeneralOf (z : JBSectionMatchOf) : Prop :=
  TopCat.Presheaf.IsSheafUniqueGluing (X := z.X) z.F.obj
noncomputable abbrev JBSectionMatchOrdinaryOf (z : JBSectionMatchOf) : Prop :=
  (TopCat.presheafToType z.X z.T).IsSheaf
noncomputable abbrev JBSectionMatchDependentOf (z : JBSectionMatchOf) : Prop :=
  TopCat.Presheaf.IsSheafUniqueGluing (X := z.X) (TopCat.sheafToTypes z.X z.A).obj

end
section
open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace Alexandrov
open TopCat.Presheaf.SheafCondition
structure JBPrincipalDescentOf where
  X : TopCat.{0}
  [p : Preorder X]
  [h : _root_.Topology.IsUpperSet X]
  C : Type 1
  [hC : Category.{0} C]
  [hL : HasLimits.{0} C]
  F : X ⥤ C
  J : Type
  U : J → Opens X
  f : StructuredArrow (op (iSup U)) (principals X)
  S : Cone ((ObjectProperty.ι _ : OpensLeCover (X := X) U ⥤ _).op ⋙ principalsKanExtension F)
  w : X → ℝ
noncomputable abbrev JBPrincipalDescentPointOf (z : JBPrincipalDescentOf) : ℝ :=
  let _ := z.p
  let _ := z.h
  z.w ((Alexandrov.generator (iSup z.U)).obj z.f)
noncomputable abbrev JBPrincipalDescentImageOf (z : JBPrincipalDescentOf) : ℝ :=
  let _ := z.p
  let _ := z.h
  z.w z.f.right
noncomputable abbrev JBPrincipalDescentProjectionOf (z : JBPrincipalDescentOf) : Prop :=
  let _ := z.p
  let _ := z.h
  ((Alexandrov.projSup z.U).obj z.f).unop.obj = principalOpen z.f.right
noncomputable abbrev JBPrincipalDescentCoverOf (z : JBPrincipalDescentOf) : Prop :=
  let _ := z.p
  let _ := z.h
  ∃ i, principalOpen z.f.right ≤ z.U i
noncomputable abbrev JBPrincipalDescentLowerOf (z : JBPrincipalDescentOf) : Prop :=
  let _ := z.p
  let _ := z.h
  let _ := z.hC
  let _ := z.hL
  (Alexandrov.lowerCone (F := z.F) z.U z.S).pt = z.S.pt
noncomputable abbrev JBPrincipalDescentLimitOf (z : JBPrincipalDescentOf) : Prop :=
  let _ := z.p
  let _ := z.h
  let _ := z.hC
  let _ := z.hL
  Nonempty (IsLimit ((principalsKanExtension z.F).mapCone (opensLeCoverCocone (X := z.X) z.U).op))
noncomputable abbrev JBPrincipalDescentSheafOf (z : JBPrincipalDescentOf) : Prop :=
  let _ := z.p
  let _ := z.h
  let _ := z.hC
  let _ := z.hL
  TopCat.Presheaf.IsSheaf (X := z.X) (principalsKanExtension z.F)

end
section
open CategoryTheory TopologicalSpace
structure JBOpenOverOf where
  X : TopCat.{0}
  U : Opens X
  R : X.Sheaf RingCat.{0}
  M : SheafOfModules.{0} (R.over U)
  w : Sheaf (Opens.grothendieckTopology U) RingCat.{0} → ℝ
noncomputable abbrev JBOpenOverPointOf (z : JBOpenOverOf) : ℝ :=
  z.w ((z.U.sheafEquivOver (A := RingCat.{0})).functor.obj (z.R.over z.U))
noncomputable abbrev JBOpenOverImageOf (z : JBOpenOverOf) : ℝ :=
  z.w (z.U.sheafRestrict.obj z.R)
noncomputable abbrev JBOpenOverForwardOf (z : JBOpenOverOf) : Prop :=
  (z.U.overPullbackSheafEquivOver (A := RingCat.{0})).hom.app z.R = 𝟙 _
noncomputable abbrev JBOpenOverReverseOf (z : JBOpenOverOf) : Prop :=
  let i := (z.U.sheafRestrictSheafEquivOver (A := RingCat.{0})).app z.R
  i.hom ≫ i.inv = 𝟙 _
noncomputable abbrev JBOpenOverUnitOf (z : JBOpenOverOf) : Prop :=
  (z.U.sheafOfModulesEquivOverUnit z.R).hom = 𝟙 _
noncomputable abbrev JBOpenOverInvUnitOf (z : JBOpenOverOf) : Prop :=
  let i := z.U.sheafOfModulesEquivOverInverseUnit z.R
  i.hom ≫ i.inv = 𝟙 _
noncomputable abbrev JBOpenOverModuleOf (z : JBOpenOverOf) : Prop :=
  let i := (z.U.sheafOfModulesEquivOver z.R).unitIso.app z.M
  i.hom ≫ i.inv = 𝟙 z.M

end
section
open CategoryTheory TopologicalSpace
open scoped _root_.Topology
structure JBOpenSiteOf (E : Type) [TopologicalSpace E] where
  x : E
  y : E
  U : Opens E
  V : Opens E
  w : Opens E → ℝ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBOpenSitePointOf (z : JBOpenSiteOf E) : ℝ :=
  z.w (_root_.Opens.mayerVietorisSquare z.U z.V).toSquare.X₁
noncomputable abbrev JBOpenSiteImageOf (z : JBOpenSiteOf E) : ℝ :=
  z.w (z.U ⊓ z.V)
noncomputable abbrev JBOpenSiteUnionOf (z : JBOpenSiteOf E) : Prop :=
  (_root_.Opens.mayerVietorisSquare z.U z.V).toSquare.X₄ = z.U ⊔ z.V
noncomputable abbrev JBOpenSiteSquareOf (z : JBOpenSiteOf E) : Prop :=
  _root_.Opens.mayerVietorisSquare' (_root_.Opens.mayerVietorisSquare z.U z.V).toSquare rfl rfl = _root_.Opens.mayerVietorisSquare z.U z.V
noncomputable abbrev JBOpenSiteSpecializationOf (z : JBOpenSiteOf E) : Prop :=
  let e := _root_.Opens.pointGrothendieckTopologyHomEquiv (x := z.x) (y := z.y)
  (z.x ⤳ z.y) ↔ Nonempty (_root_.Opens.pointGrothendieckTopology z.x ⟶ _root_.Opens.pointGrothendieckTopology z.y) ∧ Function.Injective e
noncomputable abbrev JBOpenSiteUniqueOf (z : JBOpenSiteOf E) : Prop :=
  Subsingleton (_root_.Opens.pointGrothendieckTopology z.x ⟶ _root_.Opens.pointGrothendieckTopology z.y)
noncomputable abbrev JBOpenSitePointsOf (_z : JBOpenSiteOf E) : Prop :=
  (_root_.Opens.pointsGrothendieckTopology E).IsConservativeFamilyOfPoints

end
section
open CategoryTheory
structure JBTopHomotopyOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  g : X ⟶ Y
  h : X ⟶ Y
  a : TopCat.Homotopy f g
  b : TopCat.Homotopy g h
  e : Y ≃ₜ Y
  x : X
  w : Y → ℝ
noncomputable abbrev JBTopHomotopyPointOf (z : JBTopHomotopyOf) : ℝ :=
  z.w (TopCat.Hom.equivContinuousMap z.X z.Y z.f z.x)
noncomputable abbrev JBTopHomotopyImageOf (z : JBTopHomotopyOf) : ℝ :=
  z.w (TopCat.Hom.Simps.hom z.X z.Y z.f z.x)
noncomputable abbrev JBTopHomotopyConstantOf (z : JBTopHomotopyOf) : Prop :=
  (TopCat.const (X := z.X) (Y := z.Y) (z.f z.x)) z.x = z.f z.x
noncomputable abbrev JBTopHomotopyHomeoOf (z : JBTopHomotopyOf) : Prop :=
  TopCat.homeoOfIso (TopCat.isoOfHomeo (X := z.Y) (Y := z.Y) z.e) = z.e
noncomputable abbrev JBTopHomotopyCylinderOf (z : JBTopHomotopyOf) : Prop :=
  TopCat.ι₀ ≫ TopCat.Homotopy.h z.a = z.f
noncomputable abbrev JBTopHomotopyReverseOf (z : JBTopHomotopyOf) : Prop :=
  TopCat.ι₀ ≫ TopCat.Homotopy.h (TopCat.Homotopy.symm z.a) = z.g
noncomputable abbrev JBTopHomotopyTransOf (z : JBTopHomotopyOf) : Prop :=
  TopCat.ι₁ ≫ TopCat.Homotopy.h (TopCat.Homotopy.trans z.a z.b) = z.h
noncomputable abbrev JBTopHomotopyCompOf (z : JBTopHomotopyOf) : Prop :=
  (TopCat.Homotopy.comp (TopCat.Homotopy.refl (𝟙 z.Y)) z.a) (0,z.x) = z.a (0,z.x)

end
section
open CategoryTheory
structure JBPairHomotopyOf where
  X : TopPair.{0}
  Y : TopPair.{0}
  f : X ⟶ Y
  g : X ⟶ Y
  h : X ⟶ Y
  a : TopPair.Homotopy f g
  b : TopPair.Homotopy g h
  t : unitInterval
  x : X.snd
  w : Y.fst → ℝ
noncomputable abbrev JBPairHomotopyPointOf (z : JBPairHomotopyOf) : ℝ :=
  z.w (z.a.fst (z.t,z.X.map z.x))
noncomputable abbrev JBPairHomotopyImageOf (z : JBPairHomotopyOf) : ℝ :=
  z.w (z.Y.map (z.a.snd (z.t,z.x)))
noncomputable abbrev JBPairHomotopyMorphismOf (z : JBPairHomotopyOf) : Prop :=
  TopPair.ofHom (X := z.X) (Y := z.Y) (TopPair.Hom.fst z.f) (TopPair.Hom.snd z.f) (TopPair.Hom.w z.f) = z.f
noncomputable abbrev JBPairHomotopyIdentityOf (z : JBPairHomotopyOf) : Prop :=
  (TopPair.Homotopy.refl z.f).snd (z.t,z.x) = TopPair.Hom.snd z.f z.x
noncomputable abbrev JBPairHomotopyReverseOf (z : JBPairHomotopyOf) : Prop :=
  z.a.symm.symm = z.a
noncomputable abbrev JBPairHomotopyTransOf (z : JBPairHomotopyOf) : Prop :=
  (z.a.trans z.b).symm = z.b.symm.trans z.a.symm
noncomputable abbrev JBPairHomotopyCompOf (z : JBPairHomotopyOf) : Prop :=
  ((TopPair.Homotopy.refl (𝟙 z.Y)).comp z.a).snd (z.t,z.x) = z.a.snd (z.t,z.x)

end
section
open MeasureTheory
structure JBFilteredEventsOf (E : Type) [MeasurableSpace E] where
  s : ℕ → Set E
  hs : ∀ i, MeasurableSet (s i)
  u : ℕ → E → ℝ
  hu : ∀ i, StronglyMeasurable (u i)
  n : ℕ
  A : Finset ℕ
  w : MeasurableSpace E → ℝ
variable {E : Type} [MeasurableSpace E]
noncomputable abbrev JBFilteredEventsPointOf (z : JBFilteredEventsOf E) : ℝ :=
  z.w (MeasureTheory.Filtration.natural (β := fun _ => ℝ) z.u z.hu z.n)
noncomputable abbrev JBFilteredEventsImageOf (z : JBFilteredEventsOf E) : ℝ :=
  z.w (MeasurableSpace.comap (fun x (j : Set.Iic z.n) => z.u j x) inferInstance)
noncomputable abbrev JBFilteredEventsEventOf (z : JBFilteredEventsOf E) : Prop :=
  MeasurableSet[filtrationOfSet z.hs z.n] (z.s z.n)
noncomputable abbrev JBFilteredEventsIndicatorsOf (z : JBFilteredEventsOf E) : Prop :=
  filtrationOfSet z.hs = MeasureTheory.Filtration.natural (β := fun _ => ℝ) (fun i => (z.s i).indicator (fun _ => 1 : E → ℝ)) (fun i => stronglyMeasurable_one.indicator (z.hs i))
noncomputable abbrev JBFilteredEventsPastOf (z : JBFilteredEventsOf E) : Prop :=
  MeasureTheory.Filtration.piLE (X := fun _ : ℕ => E) z.n = MeasurableSpace.pi.comap (Preorder.frestrictLe z.n)
noncomputable abbrev JBFilteredEventsFiniteOf (z : JBFilteredEventsOf E) : Prop :=
  MeasureTheory.Filtration.piFinset (X := fun _ : ℕ => E) z.A = MeasurableSpace.pi.comap (z.A : Set ℕ).domRestrict
noncomputable abbrev JBFilteredEventsTailOf (z : JBFilteredEventsOf E) : Prop :=
  MeasureTheory.Filtration.cylinderEventsCompl (Ω := E) (m := inferInstance) (OrderDual.toDual z.A) = cylinderEvents (z.A : Set ℕ)ᶜ

end
section
structure JBStieltjesIntervalOf where
  f : StieltjesFunction ℝ
  g : StieltjesFunction ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  w : ENNReal → ℝ
noncomputable abbrev JBStieltjesIntervalPointOf (z : JBStieltjesIntervalOf) : ℝ :=
  z.w (z.f.length (Set.Ioc z.a z.b))
noncomputable abbrev JBStieltjesIntervalImageOf (z : JBStieltjesIntervalOf) : ℝ :=
  z.w (ENNReal.ofReal (z.f z.b - z.f z.a))
noncomputable abbrev JBStieltjesIntervalMeasureOf (z : JBStieltjesIntervalOf) : Prop :=
  z.f.measure (Set.Ioc z.a z.b) = z.f.length (Set.Ioc z.a z.b)
noncomputable abbrev JBStieltjesIntervalIdentityOf (z : JBStieltjesIntervalOf) : Prop :=
  StieltjesFunction.id.length (Set.Ioc z.a z.b) = ENNReal.ofReal (z.b - z.a)
noncomputable abbrev JBStieltjesIntervalRightOf (z : JBStieltjesIntervalOf) : Prop :=
  z.f.mono.stieltjesFunction z.a = z.f z.a
noncomputable abbrev JBStieltjesIntervalConstOf (z : JBStieltjesIntervalOf) : Prop :=
  StieltjesFunction.const ℝ z.c z.a = z.c
noncomputable abbrev JBStieltjesIntervalSumOf (z : JBStieltjesIntervalOf) : Prop :=
  StieltjesFunction.add z.f z.g z.b = z.f z.b + z.g z.b

end
section
structure JBCocompactOrderOf (E : Type) [TopologicalSpace E] where
  [pre : Preorder E]
  f : CocompactMap E E
  g : CocompactMap E E
  h : E ≃ₜ E
  a : ContinuousOrderHom E E
  b : ContinuousOrderHom E E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCocompactOrderPointOf (z : JBCocompactOrderOf E) : E :=
  (z.g.comp z.f) z.x
noncomputable abbrev JBCocompactOrderImageOf (z : JBCocompactOrderOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBCocompactOrderHomeoOf (z : JBCocompactOrderOf E) : Prop :=
  z.h.toCocompactMap z.x = z.h z.x
noncomputable abbrev JBCocompactOrderIdentityOf (z : JBCocompactOrderOf E) : Prop :=
  (CocompactMap.id E).comp z.f = z.f
noncomputable abbrev JBCocompactOrderCopyOf (z : JBCocompactOrderOf E) : Prop :=
  (z.g.comp z.f).copy (z.g ∘ z.f) rfl = z.g.comp z.f
noncomputable abbrev JBCocompactOrderBundleOf (z : JBCocompactOrderOf E) : Prop :=
  CocompactMapClass.toCocompactMap z.f = z.f
noncomputable abbrev JBCocompactOrderOrderOf (z : JBCocompactOrderOf E) : E :=
  let _ := z.pre
  (z.b.comp z.a) z.x
noncomputable abbrev JBCocompactOrderIterOf (z : JBCocompactOrderOf E) : E :=
  let _ := z.pre
  z.b.toContinuousMap (z.a.toContinuousMap z.x)
noncomputable abbrev JBCocompactOrderOrderIdOf (z : JBCocompactOrderOf E) : Prop :=
  let _ := z.pre
  ContinuousOrderHom.id E z.x = z.x
noncomputable abbrev JBCocompactOrderOrderCopyOf (z : JBCocompactOrderOf E) : Prop :=
  let _ := z.pre
  (z.b.comp z.a).copy (z.b ∘ z.a) rfl = z.b.comp z.a
noncomputable abbrev JBCocompactOrderOrderBundleOf (z : JBCocompactOrderOf E) : Prop :=
  let _ := z.pre
  ContinuousOrderHomClass.toContinuousOrderHom z.a = z.a

end
section
structure JBClosedTransportOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Submodule ℝ E
  S : ClosedSubmodule ℝ E
  T : ClosedSubmodule ℝ E
  f : E →L[ℝ] E
  e : E ≃L[ℝ] E
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBClosedTransportPointOf (z : JBClosedTransportOf E) : Set E :=
  (z.S.map z.f : Set E)
noncomputable abbrev JBClosedTransportImageOf (z : JBClosedTransportOf E) : Set E :=
  ((z.S.toSubmodule.map z.f.toLinearMap).closure : Set E)
noncomputable abbrev JBClosedTransportUnderlyingOf (z : JBClosedTransportOf E) : Prop :=
  (z.S.toCloseds : Set E) = (z.S : Set E)
noncomputable abbrev JBClosedTransportGaloisOf (z : JBClosedTransportOf E) : Prop :=
  z.S.map z.f ≤ z.T ↔ z.S ≤ z.T.comap z.f
noncomputable abbrev JBClosedTransportMembershipOf (z : JBClosedTransportOf E) : Prop :=
  z.x ∈ z.T.comap z.f ↔ z.f z.x ∈ z.T
noncomputable abbrev JBClosedTransportEquivOf (z : JBClosedTransportOf E) : Prop :=
  z.x ∈ z.S.mapEquiv z.e ↔ z.e.symm z.x ∈ z.S
noncomputable abbrev JBClosedTransportIntersectionOf (z : JBClosedTransportOf E) : Prop :=
  (z.S ⊓ z.T).mapEquiv z.e = z.S.mapEquiv z.e ⊓ z.T.mapEquiv z.e
noncomputable abbrev JBClosedTransportClosureOf (z : JBClosedTransportOf E) : Prop :=
  (z.U.map z.e.toLinearMap).closure = z.U.closure.mapEquiv z.e

end
section
structure JBPositiveMapsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [h : PartialOrder E]
  [ha : IsOrderedAddMonoid E]
  f : PositiveContinuousLinearMap ℝ E E
  g : PositiveContinuousLinearMap ℝ E E
  x : E
  hx : 0 ≤ x
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPositiveMapsPointOf (z : JBPositiveMapsOf E) : E :=
  let _ := z.h
  (z.g.comp z.f) z.x
noncomputable abbrev JBPositiveMapsImageOf (z : JBPositiveMapsOf E) : E :=
  let _ := z.h
  z.g.toContinuousLinearMap (z.f.toContinuousLinearMap z.x)
noncomputable abbrev JBPositiveMapsPositiveOf (z : JBPositiveMapsOf E) : Prop :=
  let _ := z.h
  0 ≤ (z.g.comp z.f) z.x
noncomputable abbrev JBPositiveMapsIdentityOf (z : JBPositiveMapsOf E) : Prop :=
  let _ := z.h
  z.f.comp (PositiveContinuousLinearMap.id ℝ E) = z.f
noncomputable abbrev JBPositiveMapsRebuildOf (z : JBPositiveMapsOf E) : Prop :=
  let _ := z.h
  let _ := z.ha
  PositiveContinuousLinearMap.mk₀ z.f.toContinuousLinearMap (fun _ hx => z.f.map_nonneg hx) = z.f
noncomputable abbrev JBPositiveMapsBundleOf (z : JBPositiveMapsOf E) : Prop :=
  let _ := z.h
  PositiveContinuousLinearMap.ofClass (R := ℝ) z.g = z.g
noncomputable abbrev JBPositiveMapsSumOf (z : JBPositiveMapsOf E) : Prop :=
  let _ := z.h
  let _ := z.ha
  (z.f + z.g).toContinuousLinearMap = z.f.toContinuousLinearMap + z.g.toContinuousLinearMap

end
section
open scoped ComplexOrder
structure JBGNSActionOf (A : Type) [CStarAlgebra A] where
  [h : PartialOrder A]
  [ha : StarOrderedRing A]
  f : A →ₚ[ℂ] ℂ
  a : A
  b : A
variable {A : Type} [CStarAlgebra A]
noncomputable abbrev JBGNSActionPointOf (z : JBGNSActionOf A) : A :=
  let _ := z.h
  let _ := z.ha
  z.f.ofPreGNS (z.f.leftMulMapPreGNS z.a (z.f.toPreGNS z.b))
noncomputable abbrev JBGNSActionImageOf (z : JBGNSActionOf A) : A :=
  z.a * z.b
noncomputable abbrev JBGNSActionInverseOf (z : JBGNSActionOf A) : Prop :=
  let _ := z.h
  let _ := z.ha
  z.f.ofPreGNS (z.f.toPreGNS z.b) = z.b
noncomputable abbrev JBGNSActionProductOf (z : JBGNSActionOf A) : Prop :=
  let _ := z.h
  let _ := z.ha
  z.f.leftMulMapPreGNS (z.a * z.b) = (z.f.leftMulMapPreGNS z.a).comp (z.f.leftMulMapPreGNS z.b)
noncomputable abbrev JBGNSActionForgetOf (z : JBGNSActionOf A) : Prop :=
  let _ := z.h
  let _ := z.ha
  z.f.gnsStarAlgHom z.a = z.f.gnsNonUnitalStarAlgHom z.a
noncomputable abbrev JBGNSActionCompletionOf (z : JBGNSActionOf A) : Prop :=
  let _ := z.h
  let _ := z.ha
  z.f.gnsNonUnitalStarAlgHom z.a = (z.f.leftMulMapPreGNS z.a).completion
noncomputable abbrev JBGNSActionUnitOf (z : JBGNSActionOf A) : Prop :=
  let _ := z.h
  let _ := z.ha
  z.f.gnsStarAlgHom 1 = 1

end
section
structure JBStarPairCoordsOf (A : Type) [CStarAlgebra A] where
  x : WithCStarModule A (A × A)
  y : WithCStarModule A (A × A)
  c : ℂ
variable {A : Type} [CStarAlgebra A]
noncomputable abbrev JBStarPairCoordsPointOf (z : JBStarPairCoordsOf A) : A :=
  (WithCStarModule.addEquiv A (A × A) z.x).1
noncomputable abbrev JBStarPairCoordsImageOf (z : JBStarPairCoordsOf A) : A :=
  (WithCStarModule.equiv A (A × A) z.x).1
noncomputable abbrev JBStarPairCoordsSumOf (z : JBStarPairCoordsOf A) : Prop :=
  let e := WithCStarModule.addEquiv A (A × A)
  e (z.x + z.y) = e z.x + e z.y
noncomputable abbrev JBStarPairCoordsScalarOf (z : JBStarPairCoordsOf A) : Prop :=
  let e := WithCStarModule.linearEquiv ℂ A (A × A)
  e (z.c • z.y) = z.c • e z.y
noncomputable abbrev JBStarPairCoordsContinuousOf (z : JBStarPairCoordsOf A) : A :=
  (WithCStarModule.equivL (A := A) (E := A × A) ℂ z.y).2
noncomputable abbrev JBStarPairCoordsUniformOf (z : JBStarPairCoordsOf A) : A :=
  (WithCStarModule.uniformEquiv (A := A) (E := A × A) z.y).2
noncomputable abbrev JBStarPairCoordsInverseOf (z : JBStarPairCoordsOf A) : Prop :=
  (WithCStarModule.uniformEquiv (A := A) (E := A × A)).symm (WithCStarModule.equiv A (A × A) z.x) = z.x
noncomputable abbrev JBStarPairCoordsDifferenceOf (z : JBStarPairCoordsOf A) : Prop :=
  let e := WithCStarModule.equivL (A := A) (E := A × A) ℂ
  e (z.x - z.y) = e z.x - e z.y

end
section
structure JBMultiplierTrialOf (A : Type) [NonUnitalCStarAlgebra A] where
  a : A
  b : A
  p : DoubleCentralizer ℂ A
  q : DoubleCentralizer ℂ A
variable {A : Type} [NonUnitalCStarAlgebra A]
noncomputable abbrev JBMultiplierTrialPointOf (z : JBMultiplierTrialOf A) : A :=
  (DoubleCentralizer.coe ℂ z.a).fst z.b
noncomputable abbrev JBMultiplierTrialImageOf (z : JBMultiplierTrialOf A) : A :=
  (DoubleCentralizer.coeHom (𝕜 := ℂ) z.b).snd z.a
noncomputable abbrev JBMultiplierTrialCentralOf (z : JBMultiplierTrialOf A) : Prop :=
  z.p.snd z.a * z.b = z.a * z.p.fst z.b
noncomputable abbrev JBMultiplierTrialEmbeddedOf (z : JBMultiplierTrialOf A) : Prop :=
  DoubleCentralizer.coe ℂ (z.a * z.b) = DoubleCentralizer.coe ℂ z.a * DoubleCentralizer.coe ℂ z.b
noncomputable abbrev JBMultiplierTrialPairOf (z : JBMultiplierTrialOf A) : Prop :=
  DoubleCentralizer.toProdHom z.p = (z.p.fst,z.p.snd)
noncomputable abbrev JBMultiplierTrialOppositeOf (z : JBMultiplierTrialOf A) : Prop :=
  DoubleCentralizer.toProdMulOppositeHom z.p = DoubleCentralizer.toProdMulOpposite z.p
noncomputable abbrev JBMultiplierTrialReverseOf (z : JBMultiplierTrialOf A) : Prop :=
  (z.p * z.q).snd z.a = z.q.snd (z.p.snd z.a)

end
section
structure JBZeroConeOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : Set E
  a : S.Nonempty
  c : ∀ x ∈ S, ∀ y ∈ S, ∀ r : ℝ, 0 ≤ r → ∀ t : ℝ, 0 ≤ t → r • x + t • y ∈ S
  C : ConvexCone ℝ E
  h : C.Pointed
  f : E →ₗ[ℝ] E
  U : Submodule ℝ E
  V : Submodule ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBZeroConePointOf (z : JBZeroConeOf E) : Set E :=
  (PointedCone.ofConeComb (R := ℝ) z.S z.a z.c : Set E)
noncomputable abbrev JBZeroConeImageOf (z : JBZeroConeOf E) : Set E :=
  z.S
noncomputable abbrev JBZeroConeZeroOf (z : JBZeroConeOf E) : Prop :=
  (0 : E) ∈ z.S
noncomputable abbrev JBZeroConePreserveOf (z : JBZeroConeOf E) : Prop :=
  (z.C.toPointedCone z.h : Set E) = (z.C : Set E)
noncomputable abbrev JBZeroConePreimageOf (z : JBZeroConeOf E) : Prop :=
  (PointedCone.comap z.f (z.C.toPointedCone z.h) : Set E) = z.f ⁻¹' (z.C : Set E)
noncomputable abbrev JBZeroConeCompareOf (z : JBZeroConeOf E) : Prop :=
  PointedCone.ofSubmoduleEmbedding z.U = PointedCone.ofSubmoduleLatticeHom z.U
noncomputable abbrev JBZeroConeOrderOf (z : JBZeroConeOf E) : Prop :=
  PointedCone.ofSubmoduleEmbedding z.U ≤ PointedCone.ofSubmoduleEmbedding z.V ↔ z.U ≤ z.V
noncomputable abbrev JBZeroConeInfOf (z : JBZeroConeOf E) : Prop :=
  PointedCone.ofSubmoduleLatticeHom (z.U ⊓ z.V) = PointedCone.ofSubmoduleLatticeHom z.U ⊓ PointedCone.ofSubmoduleLatticeHom z.V

end
section
open _root_.Convexity
structure JBSimplexAffineOf where
  X : Type
  [hX : ConvexSpace ℝ X]
  J : Type
  f : J → X
  g : _root_.Convexity.ConvexSpace.AffineMap ℝ X X
  i : J
  u : J → J
  s : _root_.Convexity.StdSimplex ℝ J
  w : X → ℝ
noncomputable abbrev JBSimplexAffineValueOf (z : JBSimplexAffineOf) : ℝ :=
  let _ := z.hX
  z.w (_root_.Convexity.StdSimplex.affineMapMk (R := ℝ) z.f (.single z.i))
noncomputable abbrev JBSimplexAffineBaseOf (z : JBSimplexAffineOf) : ℝ :=
  z.w (z.f z.i)
noncomputable abbrev JBSimplexAffineIdOf (z : JBSimplexAffineOf) : Prop :=
  let _ := z.hX
  _root_.Convexity.ConvexSpace.AffineMap.id (R := ℝ) z.X (z.f z.i) = z.f z.i
noncomputable abbrev JBSimplexAffineConstOf (z : JBSimplexAffineOf) : Prop :=
  let _ := z.hX
  _root_.Convexity.StdSimplex.affineMapMk (R := ℝ) (fun _ : z.J ↦ z.f z.i) = _root_.Convexity.ConvexSpace.AffineMap.const (z.f z.i)
noncomputable abbrev JBSimplexAffineCompOf (z : JBSimplexAffineOf) : Prop :=
  let _ := z.hX
  z.g.comp (_root_.Convexity.StdSimplex.affineMapMk z.f) = _root_.Convexity.StdSimplex.affineMapMk (z.g ∘ z.f)
noncomputable abbrev JBSimplexAffineVertexIdOf (z : JBSimplexAffineOf) : Prop :=
  _root_.Convexity.StdSimplex.affineMap (R := ℝ) (id : z.J → z.J) = .id _
noncomputable abbrev JBSimplexAffineTransferOf (z : JBSimplexAffineOf) : Prop :=
  _root_.Convexity.StdSimplex.affineMap z.u z.s = _root_.Convexity.StdSimplex.map z.u z.s

end
section
structure JBAbsTransitionOf (R : Type) [CommRing R] where
  v : AbsoluteValue R ℝ
  w : AbsoluteValue R ℝ
  x : R
  f : R →+* R
  g : R ≃+* R
variable {R : Type} [CommRing R]
noncomputable abbrev JBAbsTransitionValueOf (z : JBAbsTransitionOf R) : R :=
  WithAbs.equiv z.v (WithAbs.toAbs z.v z.x)
noncomputable abbrev JBAbsTransitionBaseOf (z : JBAbsTransitionOf R) : R :=
  z.x
noncomputable abbrev JBAbsTransitionMapOf (z : JBAbsTransitionOf R) : Prop :=
  WithAbs.map z.v z.w z.f (WithAbs.toAbs z.v z.x) = WithAbs.toAbs z.w (z.f z.x)
noncomputable abbrev JBAbsTransitionCongrOf (z : JBAbsTransitionOf R) : Prop :=
  WithAbs.congr z.v z.w z.g (WithAbs.toAbs z.v z.x) = WithAbs.toAbs z.w (z.g z.x)
noncomputable abbrev JBAbsTransitionInverseOf (z : JBAbsTransitionOf R) : Prop :=
  (WithAbs.congr z.v z.w z.g).symm = WithAbs.congr z.w z.v z.g.symm
noncomputable abbrev JBAbsTransitionLinearOf (z : JBAbsTransitionOf R) : Prop :=
  WithAbs.linearEquiv R z.v (WithAbs.toAbs z.v z.x) = WithAbs.equiv z.v (WithAbs.toAbs z.v z.x)
noncomputable abbrev JBAbsTransitionAlgOf (z : JBAbsTransitionOf R) : Prop :=
  WithAbs.algEquiv R z.w (WithAbs.toAbs z.w z.x) = WithAbs.linearEquiv R z.w (WithAbs.toAbs z.w z.x)

end
section
open ZeroAtInftyContinuousMap
structure JBUnitizedPointOf (X : Type) [TopologicalSpace X] [T2Space X] where
  x : X
  f : Unitization ℂ (ZeroAtInftyContinuousMap X ℂ)
  g : Unitization ℂ (ZeroAtInftyContinuousMap X ℂ)
  c : ℂ
variable {X : Type} [TopologicalSpace X] [T2Space X]
noncomputable abbrev JBUnitizedPointValueOf (z : JBUnitizedPointOf X) : ℂ :=
  unitizationEquiv X ℂ z.f (none : OnePoint X)
noncomputable abbrev JBUnitizedPointBaseOf (z : JBUnitizedPointOf X) : ℂ :=
  z.f.fst
noncomputable abbrev JBUnitizedPointMarkedOf (z : JBUnitizedPointOf X) : Prop :=
  unitizationEquiv X ℂ z.f z.x = z.f.fst + z.f.snd z.x
noncomputable abbrev JBUnitizedPointAddOf (z : JBUnitizedPointOf X) : Prop :=
  unitizationAddEquiv X ℂ (z.f + z.g) = unitizationEquiv X ℂ z.f + unitizationEquiv X ℂ z.g
noncomputable abbrev JBUnitizedPointSmulOf (z : JBUnitizedPointOf X) : Prop :=
  unitizationLinearEquiv X ℂ ℂ (z.c • z.f) = z.c • unitizationEquiv X ℂ z.f
noncomputable abbrev JBUnitizedPointMulOf (z : JBUnitizedPointOf X) : Prop :=
  unitizationRingEquiv X ℂ (z.f * z.g) = unitizationEquiv X ℂ z.f * unitizationEquiv X ℂ z.g
noncomputable abbrev JBUnitizedPointCommOf (z : JBUnitizedPointOf X) : Prop :=
  unitizationAlgEquiv X ℂ ℂ (algebraMap ℂ _ z.c) = algebraMap ℂ _ z.c
noncomputable abbrev JBUnitizedPointStarOf (z : JBUnitizedPointOf X) : Prop :=
  unitizationStarAlgEquiv X ℂ ℂ (star z.f) = star (unitizationEquiv X ℂ z.f)

end
section
open ZeroAtInftyContinuousMap
structure JBCocompactTransportOf (X : Type) [TopologicalSpace X] where
  x : X
  f : ZeroAtInftyContinuousMap X ℝ
  g : ZeroAtInftyContinuousMap X ℝ
  u : CocompactMap X X
  v : CocompactMap X X
  c : ℝ
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBCocompactTransportValueOf (z : JBCocompactTransportOf X) : ℝ :=
  z.f.comp z.u z.x
noncomputable abbrev JBCocompactTransportBaseOf (z : JBCocompactTransportOf X) : ℝ :=
  z.f (z.u z.x)
noncomputable abbrev JBCocompactTransportIdOf (z : JBCocompactTransportOf X) : Prop :=
  z.f.comp (CocompactMap.id X) = z.f
noncomputable abbrev JBCocompactTransportCompOf (z : JBCocompactTransportOf X) : Prop :=
  (z.f.comp z.u).comp z.v = z.f.comp (z.u.comp z.v)
noncomputable abbrev JBCocompactTransportAddOf (z : JBCocompactTransportOf X) : Prop :=
  compAddMonoidHom z.u (z.f + z.g) = z.f.comp z.u + z.g.comp z.u
noncomputable abbrev JBCocompactTransportSmulOf (z : JBCocompactTransportOf X) : Prop :=
  compLinearMap (R := ℝ) z.u (z.c • z.f) = z.c • z.f.comp z.u
noncomputable abbrev JBCocompactTransportMulOf (z : JBCocompactTransportOf X) : Prop :=
  compMulHom z.u (z.f * z.g) = z.f.comp z.u * z.g.comp z.u
noncomputable abbrev JBCocompactTransportAlgOf (z : JBCocompactTransportOf X) : Prop :=
  compNonUnitalAlgHom (R := ℝ) z.u z.f = z.f.comp z.u

end
section
abbrev JBComplexCauchyOf := CauSeq ℂ (‖·‖)
noncomputable abbrev JBComplexCauchyValueOf (z : JBComplexCauchyOf) : ℝ :=
  CauSeq.lim (Complex.cauSeqRe z)
noncomputable abbrev JBComplexCauchyBaseOf (z : JBComplexCauchyOf) : ℝ :=
  (CauSeq.lim z).re
noncomputable abbrev JBComplexCauchyImagOf (z : JBComplexCauchyOf) : ℝ :=
  CauSeq.lim (Complex.cauSeqIm z)
noncomputable abbrev JBComplexCauchyOtherOf (z : JBComplexCauchyOf) : ℝ :=
  (CauSeq.lim z).im
noncomputable abbrev JBComplexCauchyCoordsOf (z : JBComplexCauchyOf) : Prop :=
  z ≈ CauSeq.const (‖·‖) (Complex.limAux z)
noncomputable abbrev JBComplexCauchyNormOf (z : JBComplexCauchyOf) : ℝ :=
  CauSeq.lim (Complex.cauSeqNorm z)
noncomputable abbrev JBComplexCauchyMagOf (z : JBComplexCauchyOf) : ℝ :=
  ‖CauSeq.lim z‖
noncomputable abbrev JBComplexCauchyConjOf (z : JBComplexCauchyOf) : Prop :=
  CauSeq.lim (Complex.cauSeqConj z) = star (CauSeq.lim z)

end
section
structure JBRingTransferOf (R : Type) [Ring R] where
  t : RingTopology R
  s : RingTopology R
  u : Rˣ
  x : R
  f : R → R
variable {R : Type} [Ring R]
noncomputable abbrev JBRingTransferValueOf (z : JBRingTransferOf R) : R :=
  let _ := z.t.toTopologicalSpace
  let _ := z.t.toIsTopologicalRing
  ContinuousAddEquiv.mulLeft z.u z.x
noncomputable abbrev JBRingTransferBaseOf (z : JBRingTransferOf R) : R :=
  (z.u : R) * z.x
noncomputable abbrev JBRingTransferRightOf (z : JBRingTransferOf R) : Prop :=
  let _ := z.t.toTopologicalSpace
  let _ := z.t.toIsTopologicalRing
  ContinuousAddEquiv.mulRight z.u z.x = z.x * (z.u : R)
noncomputable abbrev JBRingTransferCommOf (z : JBRingTransferOf R) : Prop :=
  let _ := z.t.toTopologicalSpace
  let _ := z.t.toIsTopologicalRing
  ContinuousAddEquiv.mulLeft z.u (ContinuousAddEquiv.mulRight z.u z.x) = ContinuousAddEquiv.mulRight z.u (ContinuousAddEquiv.mulLeft z.u z.x)
noncomputable abbrev JBRingTransferCoindOf (z : JBRingTransferOf R) : Prop :=
  let _ := z.t.toTopologicalSpace
  @Continuous R R z.t.toTopologicalSpace (RingTopology.coinduced z.f).toTopologicalSpace z.f
noncomputable abbrev JBRingTransferAddOf (z : JBRingTransferOf R) : Prop :=
  z.t.toAddGroupTopology.toTopologicalSpace = z.t.toTopologicalSpace
noncomputable abbrev JBRingTransferOrderOf (z : JBRingTransferOf R) : Prop :=
  RingTopology.toAddGroupTopology.orderEmbedding z.t ≤ RingTopology.toAddGroupTopology.orderEmbedding z.s ↔ z.t ≤ z.s

end
section
open _root_.Topology
structure JBTestedMapsOf (X : Type) [TopologicalSpace X] where
  I : Type
  Y : I → Type
  [hY : ∀ i, TopologicalSpace (Y i)]
  f : ContinuousMapGeneratedBy Y X X
  g : ContinuousMapGeneratedBy Y X X
  x : X
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBTestedMapsValueOf (z : JBTestedMapsOf X) : X :=
  let _ := z.hY
  z.g.comp z.f z.x
noncomputable abbrev JBTestedMapsBaseOf (z : JBTestedMapsOf X) : X :=
  let _ := z.hY
  z.g (z.f z.x)
noncomputable abbrev JBTestedMapsIdOf (z : JBTestedMapsOf X) : Prop :=
  let _ := z.hY
  (ContinuousMapGeneratedBy.id : ContinuousMapGeneratedBy z.Y X X) z.x = z.x
noncomputable abbrev JBTestedMapsAssocOf (z : JBTestedMapsOf X) : Prop :=
  let _ := z.hY
  (z.f.comp z.g).comp z.f z.x = z.f.comp (z.g.comp z.f) z.x
noncomputable abbrev JBTestedMapsBackOf (z : JBTestedMapsOf X) : Prop :=
  let _ := z.hY
  WithGeneratedByTopology.equivAsContinuousMapGeneratedBy z.Y X (WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy z.Y X z.x) = z.x
noncomputable abbrev JBTestedMapsContinuousOf (z : JBTestedMapsOf X) : Prop :=
  let _ := z.hY
  WithGeneratedByTopology.equivAsContinuousMapGeneratedBy z.Y X (z.f.prop.continuousMap (WithGeneratedByTopology.equivSymmAsContinuousMapGeneratedBy z.Y X z.x)) = z.f z.x
noncomputable abbrev JBTestedMapsFunctorOf (z : JBTestedMapsOf X) : Prop :=
  let _ := z.hY
  (z.g.comp z.f).prop.continuousMap = z.g.prop.continuousMap.comp z.f.prop.continuousMap

end
section
structure JBChartTransitionOf (X : Type) [TopologicalSpace X] where
  p : Pregroupoid X
  e : OpenPartialHomeomorph X X
  u : Set X
  h : IsOpen u
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBChartTransitionValueOf (z : JBChartTransitionOf X) : Set X :=
  (OpenPartialHomeomorph.ofSet z.u z.h).source
noncomputable abbrev JBChartTransitionBaseOf (z : JBChartTransitionOf X) : Set X :=
  z.u
noncomputable abbrev JBChartTransitionRestrOf (z : JBChartTransitionOf X) : Prop :=
  OpenPartialHomeomorph.ofSet z.u z.h ∈ idRestrGroupoid
noncomputable abbrev JBChartTransitionCriterionOf (z : JBChartTransitionOf X) : Prop :=
  ClosedUnderRestriction z.p.groupoid ↔ idRestrGroupoid ≤ z.p.groupoid
noncomputable abbrev JBChartTransitionCheckOf (z : JBChartTransitionOf X) : Prop :=
  z.e ∈ z.p.groupoid ↔ z.p.property z.e z.e.source ∧ z.p.property z.e.symm z.e.target
noncomputable abbrev JBChartTransitionMinOf (z : JBChartTransitionOf X) : Prop :=
  idGroupoid X ≤ z.p.groupoid
noncomputable abbrev JBChartTransitionMaxOf (z : JBChartTransitionOf X) : Prop :=
  z.p.groupoid ≤ continuousGroupoid X
noncomputable abbrev JBChartTransitionFullOf (z : JBChartTransitionOf X) : Prop :=
  z.e ∈ (continuousPregroupoid X).groupoid ↔ z.e ∈ continuousGroupoid X

end
section
structure JBUrysohnStepOf (X : Type) [TopologicalSpace X] where
  P : Set X → Set X → Prop
  c : Urysohns.CU P
  x : X
  n : ℕ
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBUrysohnStepValueOf (z : JBUrysohnStepOf X) : ℝ :=
  z.c.lim z.x
noncomputable abbrev JBUrysohnStepBaseOf (z : JBUrysohnStepOf X) : ℝ :=
  midpoint ℝ (z.c.left.lim z.x) (z.c.right.lim z.x)
noncomputable abbrev JBUrysohnStepNestedOf (z : JBUrysohnStepOf X) : Prop :=
  z.c.left.U ⊆ z.c.right.C
noncomputable abbrev JBUrysohnStepNextOf (z : JBUrysohnStepOf X) : Prop :=
  z.c.approx (z.n+1) z.x = midpoint ℝ (z.c.left.approx z.n z.x) (z.c.right.approx z.n z.x)
noncomputable abbrev JBUrysohnStepMonotoneOf (z : JBUrysohnStepOf X) : Prop :=
  z.c.approx z.n z.x ≤ z.c.approx (z.n+1) z.x
noncomputable abbrev JBUrysohnStepBoundOf (z : JBUrysohnStepOf X) : Prop :=
  z.c.approx z.n z.x ≤ z.c.lim z.x
noncomputable abbrev JBUrysohnStepRangeOf (z : JBUrysohnStepOf X) : Prop :=
  z.c.lim z.x ∈ Set.Icc (0 : ℝ) 1
noncomputable abbrev JBUrysohnStepContinuousOf (z : JBUrysohnStepOf X) : Prop :=
  Continuous z.c.lim

end
section
structure JBRCLikeCoordinatesOf (K : Type) [RCLike K] where
  f : CauSeq K norm
  n : ℕ
variable {K : Type} [RCLike K]
noncomputable abbrev JBRCLikeCoordinatesValueOf (z : JBRCLikeCoordinatesOf K) : ℝ :=
  RCLike.cauSeqRe z.f z.n
noncomputable abbrev JBRCLikeCoordinatesBaseOf (z : JBRCLikeCoordinatesOf K) : ℝ :=
  RCLike.reCLM (z.f z.n)
noncomputable abbrev JBRCLikeCoordinatesImagOf (z : JBRCLikeCoordinatesOf K) : ℝ :=
  RCLike.cauSeqIm z.f z.n
noncomputable abbrev JBRCLikeCoordinatesOtherOf (z : JBRCLikeCoordinatesOf K) : ℝ :=
  RCLike.imCLM (z.f z.n)
noncomputable abbrev JBRCLikeCoordinatesRebuildOf (z : JBRCLikeCoordinatesOf K) : Prop :=
  (RCLike.reCLM (z.f z.n) : K) + (RCLike.imCLM (z.f z.n) : K) * RCLike.I = z.f z.n
noncomputable abbrev JBRCLikeCoordinatesRealBoundOf (z : JBRCLikeCoordinatesOf K) : Prop :=
  |RCLike.cauSeqRe z.f z.n| ≤ ‖z.f z.n‖
noncomputable abbrev JBRCLikeCoordinatesImagBoundOf (z : JBRCLikeCoordinatesOf K) : Prop :=
  |RCLike.cauSeqIm z.f z.n| ≤ ‖z.f z.n‖

end
section
open scoped RealInnerProductSpace
structure JBDenseGraphOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  T : E →ₗ.[ℝ] E
  S : E →ₗ.[ℝ] E
  dense : Dense (T.domain : Set E)
  closed : T.IsClosed
  adj : T.IsFormalAdjoint S
  x : T.domain
  y : T.adjointDomain
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBDenseGraphValueOf (z : JBDenseGraphOf E) : ℝ :=
  z.T.adjointDomainMkCLMExtend z.y (z.x : E)
noncomputable abbrev JBDenseGraphBaseOf (z : JBDenseGraphOf E) : ℝ :=
  z.T.adjointDomainMkCLM z.y z.x
noncomputable abbrev JBDenseGraphInnerOf (z : JBDenseGraphOf E) : Prop :=
  z.T.adjointDomainMkCLM z.y z.x = ⟪(z.y : E), z.T z.x⟫
noncomputable abbrev JBDenseGraphSymmOf (z : JBDenseGraphOf E) : Prop :=
  z.S.IsFormalAdjoint z.T
noncomputable abbrev JBDenseGraphClosedOf (z : JBDenseGraphOf E) : Prop :=
  IsClosed (z.T.graph : Set (E × E))
noncomputable abbrev JBDenseGraphClosableOf (z : JBDenseGraphOf E) : Prop :=
  z.T.IsClosable
noncomputable abbrev JBDenseGraphCoreOf (z : JBDenseGraphOf E) : Prop :=
  z.T.closure.HasCore z.T.domain

end
section
structure JBOpenCompositionOf (A : Type) [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A] where
  f : ContinuousAddMonoidHom A A
  g : ContinuousAddMonoidHom A A
  u : ContinuousMonoidHom (Multiplicative A) (Multiplicative A)
  v : ContinuousMonoidHom (Multiplicative A) (Multiplicative A)
  x : A
variable {A : Type} [TopologicalSpace A] [AddCommGroup A] [IsTopologicalAddGroup A]
noncomputable abbrev JBOpenCompositionValueOf (z : JBOpenCompositionOf A) : A :=
  ContinuousAddMonoidHom.compLeft A z.f z.g z.x
noncomputable abbrev JBOpenCompositionBaseOf (z : JBOpenCompositionOf A) : A :=
  ContinuousAddMonoidHom.compRight A z.g z.f z.x
noncomputable abbrev JBOpenCompositionAddOf (z : JBOpenCompositionOf A) : Prop :=
  ContinuousAddMonoidHom.compLeft A z.f (z.f + z.g) = z.f.comp z.f + z.g.comp z.f
noncomputable abbrev JBOpenCompositionPostOf (z : JBOpenCompositionOf A) : Prop :=
  ContinuousAddMonoidHom.compRight A z.g (z.f + z.g) = z.g.comp z.f + z.g.comp z.g
noncomputable abbrev JBOpenCompositionMulPreOf (z : JBOpenCompositionOf A) : A :=
  (ContinuousMonoidHom.compLeft (Multiplicative A) z.u z.v (Multiplicative.ofAdd z.x)).toAdd
noncomputable abbrev JBOpenCompositionMulBaseOf (z : JBOpenCompositionOf A) : A :=
  (ContinuousMonoidHom.compRight (Multiplicative A) z.v z.u (Multiplicative.ofAdd z.x)).toAdd
noncomputable abbrev JBOpenCompositionMulOf (z : JBOpenCompositionOf A) : Prop :=
  ContinuousMonoidHom.compLeft (Multiplicative A) z.u (z.u * z.v) = z.u.comp z.u * z.v.comp z.u
noncomputable abbrev JBOpenCompositionPostMulOf (z : JBOpenCompositionOf A) : Prop :=
  ContinuousMonoidHom.compRight (Multiplicative A) z.v (z.u * z.v) = z.v.comp z.u * z.v.comp z.v

end
section GroupObjectMultiplicationMaps
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory MonObj
structure JFGrpObjMuMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  X : Grp C
  Y : Grp C
  f : X.X ⟶ Y.X
  u : η ≫ f = η
  m : μ ≫ f = (f ⊗ₘ f) ≫ μ
abbrev JFGrpObjMuMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrpObjMuMpQData C
open Classical in
noncomputable abbrev JFGrpObjMuMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrpObjMuMpQInputOf C) : letI := S.c; S.X.X ⟶ S.Y.X := letI := S.c; (Grp.homMk'' (A := S.X) (B := S.Y) S.f S.u S.m).hom.hom
open Classical in
noncomputable abbrev JFGrpObjMuMpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrpObjMuMpQInputOf C) : letI := S.c; S.X.X ⟶ S.Y.X := S.f
end GroupObjectMultiplicationMaps
section StrongTransformationIdentityCells
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Bicategory
structure JFStrTrIdCeQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : LaxFunctor C D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFStrTrIdCeQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStrTrIdCeQData C
open Classical in
noncomputable abbrev JFStrTrIdCeQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStrTrIdCeQInputOf C) : Prop := letI := S.d; (Lax.StrongTrans.id S.F).naturality S.f = (λ_ (S.F.map S.f)) ≪≫ (ρ_ (S.F.map S.f)).symm
end StrongTransformationIdentityCells
section LeftAdjointSquareInterchange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftAdjSqIntQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  F : C
  G : C
  X : C
  Y : C
  Z : C
  g₁ : A ⟶ E
  g₂ : E ⟶ X
  h₁ : B ⟶ F
  h₂ : F ⟶ Y
  k₁ : D ⟶ G
  k₂ : G ⟶ Z
  l₁ : A ⟶ B
  l₂ : B ⟶ D
  l₃ : E ⟶ F
  l₄ : F ⟶ G
  l₅ : X ⟶ Y
  l₆ : Y ⟶ Z
  a : g₁ ≫ l₃ ⟶ l₁ ≫ h₁
  b : h₁ ≫ l₄ ⟶ l₂ ≫ k₁
  c : g₂ ≫ l₅ ⟶ l₃ ≫ h₂
  d : h₂ ≫ l₆ ⟶ l₄ ≫ k₂
abbrev JFLeftAdjSqIntQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeftAdjSqIntQData C
open Classical in
noncomputable abbrev JFLeftAdjSqIntQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeftAdjSqIntQInputOf C) : Prop := Bicategory.leftAdjointSquare.comp S.a S.b S.c S.d = Bicategory.leftAdjointSquare.hcomp (Bicategory.leftAdjointSquare.vcomp S.a S.c) (Bicategory.leftAdjointSquare.vcomp S.b S.d)
end LeftAdjointSquareInterchange
section RightAdjointSquareInterchange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightAdjSqIntQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  F : C
  G : C
  X : C
  Y : C
  Z : C
  g₁ : A ⟶ E
  g₂ : E ⟶ X
  h₁ : B ⟶ F
  h₂ : F ⟶ Y
  k₁ : D ⟶ G
  k₂ : G ⟶ Z
  r₁ : B ⟶ A
  r₂ : D ⟶ B
  r₃ : F ⟶ E
  r₄ : G ⟶ F
  r₅ : Y ⟶ X
  r₆ : Z ⟶ Y
  a : r₁ ≫ g₁ ⟶ h₁ ≫ r₃
  b : r₂ ≫ h₁ ⟶ k₁ ≫ r₄
  c : r₃ ≫ g₂ ⟶ h₂ ≫ r₅
  d : r₄ ≫ h₂ ⟶ k₂ ≫ r₆
abbrev JFRightAdjSqIntQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRightAdjSqIntQData C
open Classical in
noncomputable abbrev JFRightAdjSqIntQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRightAdjSqIntQInputOf C) : Prop := Bicategory.rightAdjointSquare.comp S.a S.b S.c S.d = Bicategory.rightAdjointSquare.hcomp (Bicategory.rightAdjointSquare.vcomp S.a S.c) (Bicategory.rightAdjointSquare.vcomp S.b S.d)
end RightAdjointSquareInterchange
section WidePullbackReindexedLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWidPbReLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  X : C
  Y : I → C
  f : ∀ i, Y i ⟶ X
  s : WidePullbackCone f
  e : J ≃ I
  j : J
abbrev JFWidPbReLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWidPbReLegQData C
open Classical in
noncomputable abbrev JFWidPbReLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWidPbReLegQInputOf C) : S.s.pt ⟶ S.Y (S.e S.j) := (S.s.reindex S.e).π S.j
open Classical in
noncomputable abbrev JFWidPbReLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWidPbReLegQInputOf C) : S.s.pt ⟶ S.Y (S.e S.j) := S.s.π (S.e S.j)
end WidePullbackReindexedLegs
section CombinedPullbackProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPbProjQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
  G : J ⥤ C
  H : J ⥤ C
  f : F ⟶ H
  g : G ⟶ H
  t : ∀ i, PullbackCone (f.app i) (g.app i)
  h : ∀ i, IsLimit (t i)
  i : J
abbrev JFCoPbProjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPbProjQData C
open Classical in
noncomputable abbrev JFCoPbProjQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPbProjQInputOf C) : Prop := letI := S.j; let c := PullbackCone.combine S.f S.g S.t S.h; c.fst.app S.i = (S.t S.i).fst ∧ c.snd.app S.i = (S.t S.i).snd
end CombinedPullbackProjections
section KaroubiBiconeInjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKarBicInjQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [h : HasFiniteBiproducts C]
  J : Type
  [j : Finite J]
  F : J → Idempotents.Karoubi C
  i : J
abbrev JFKarBicInjQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKarBicInjQData C
open Classical in
noncomputable abbrev JFKarBicInjQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarBicInjQInputOf C) : letI := S.p; letI := S.h; letI := S.j; (S.F S.i).X ⟶ biproduct (fun j => (S.F j).X) := letI := S.p; letI := S.h; letI := S.j; ((Idempotents.Karoubi.Biproducts.bicone S.F).ι S.i).f
open Classical in
noncomputable abbrev JFKarBicInjQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKarBicInjQInputOf C) : letI := S.p; letI := S.h; letI := S.j; (S.F S.i).X ⟶ biproduct (fun j => (S.F j).X) := letI := S.p; letI := S.h; letI := S.j; biproduct.ι (fun j => (S.F j).X) S.i ≫ biproduct.map (fun j => (S.F j).p)
end KaroubiBiconeInjections
section MultiforkLiftLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMuForkLfLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : MulticospanShape.{0,0}
  I : MulticospanIndex J C
  t : Multifork I
  h : IsLimit t
  X : C
  f : ∀ a, X ⟶ I.left a
  w : ∀ b, f (J.fst b) ≫ I.fst b = f (J.snd b) ≫ I.snd b
  i : J.L
abbrev JFMuForkLfLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMuForkLfLegQData C
open Classical in
noncomputable abbrev JFMuForkLfLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuForkLfLegQInputOf C) : S.X ⟶ S.I.left S.i := Multifork.IsLimit.lift S.h S.f S.w ≫ S.t.ι S.i
open Classical in
noncomputable abbrev JFMuForkLfLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuForkLfLegQInputOf C) : S.X ⟶ S.I.left S.i := S.f S.i
end MultiforkLiftLegs
section MulticoforkOrderLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMuCoOrdLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  I : MultispanIndex (.prod J) C
  t : Multicofork I
  i : J
abbrev JFMuCoOrdLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMuCoOrdLegQData C
open Classical in
noncomputable abbrev JFMuCoOrdLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuCoOrdLegQInputOf C) : S.I.right S.i ⟶ S.t.pt := letI := S.l; S.t.toLinearOrder.π S.i
open Classical in
noncomputable abbrev JFMuCoOrdLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMuCoOrdLegQInputOf C) : S.I.right S.i ⟶ S.t.pt := S.t.π S.i
end MulticoforkOrderLegs
section ProjectiveComparisonQuotient
open CategoryTheory CategoryTheory.Limits Opposite
structure JFProjCpQuQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  [r : HasProjectiveResolutions C]
  X : C
  P : ProjectiveResolution X
abbrev JFProjCpQuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFProjCpQuQData C
open Classical in
noncomputable abbrev JFProjCpQuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFProjCpQuQInputOf C) : Prop := letI := S.a; letI := S.r; S.P.iso.hom = (HomotopyCategory.quotient C (ComplexShape.down ℕ)).map (ProjectiveResolution.homotopyEquiv (projectiveResolution S.X) S.P).hom
end ProjectiveComparisonQuotient
section LeftDerivedHomotopyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftDerHomCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : Abelian C]
  [r : HasProjectiveResolutions C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [b : Abelian D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.Additive]
  [g : G.Additive]
  t : F ⟶ G
  X : C
  P : ProjectiveResolution X
abbrev JFLeftDerHomCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftDerHomCpQData C
open Classical in
noncomputable abbrev JFLeftDerHomCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftDerHomCpQInputOf C) : Prop := letI := S.c; letI := S.r; letI := S.d; letI := S.b; letI := S.f; letI := S.g; (NatTrans.leftDerivedToHomotopyCategory S.t).app S.X = (S.P.isoLeftDerivedToHomotopyCategoryObj S.F).hom ≫ (HomotopyCategory.quotient _ _).map ((NatTrans.mapHomologicalComplex S.t _).app S.P.complex) ≫ (S.P.isoLeftDerivedToHomotopyCategoryObj S.G).inv
end LeftDerivedHomotopyComponents
section RightDerivedHomotopyComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightDerHomCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : Abelian C]
  [r : HasInjectiveResolutions C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [b : Abelian D]
  F : C ⥤ D
  G : C ⥤ D
  [f : F.Additive]
  [g : G.Additive]
  t : F ⟶ G
  X : C
  P : InjectiveResolution X
abbrev JFRightDerHomCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightDerHomCpQData C
open Classical in
noncomputable abbrev JFRightDerHomCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightDerHomCpQInputOf C) : Prop := letI := S.c; letI := S.r; letI := S.d; letI := S.b; letI := S.f; letI := S.g; (NatTrans.rightDerivedToHomotopyCategory S.t).app S.X = (S.P.isoRightDerivedToHomotopyCategoryObj S.F).hom ≫ (HomotopyCategory.quotient _ _).map ((NatTrans.mapHomologicalComplex S.t _).app S.P.cocomplex) ≫ (S.P.isoRightDerivedToHomotopyCategoryObj S.G).inv
end RightDerivedHomotopyComponents
section MonadAlgebraIsoRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonAlgIsoRecQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Monad C
  A : Monad.Algebra T
  B : Monad.Algebra T
  e : A.A ≅ B.A
  w : (T : C ⥤ C).map e.hom ≫ B.a = A.a ≫ e.hom
abbrev JFMonAlgIsoRecQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonAlgIsoRecQData C
open Classical in
noncomputable abbrev JFMonAlgIsoRecQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonAlgIsoRecQInputOf C) : S.A.A ⟶ S.B.A := (Monad.Algebra.isoMk (A := S.A) (B := S.B) S.e S.w).hom.f
open Classical in
noncomputable abbrev JFMonAlgIsoRecQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonAlgIsoRecQInputOf C) : S.A.A ⟶ S.B.A := S.e.hom
end MonadAlgebraIsoRecovery
section MonoOverFactorInvariance
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonOvFacInvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  P : MonoOver Y
  Q : MonoOver Y
  e : P ≅ Q
abbrev JFMonOvFacInvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonOvFacInvQData C
open Classical in
noncomputable abbrev JFMonOvFacInvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonOvFacInvQInputOf C) : Prop := S.P.Factors S.f ↔ S.Q.Factors S.f
end MonoOverFactorInvariance
section InducedSubobjectEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIndSubEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  e : C ≌ D
  X : C
  P : MonoOver X
abbrev JFIndSubEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIndSubEqQData C
open Classical in
noncomputable abbrev JFIndSubEqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIndSubEqQInputOf C) : Prop := letI := S.d; let t := MonoOver.congr S.X S.e; (Subobject.lowerEquivalence t).functor.obj ((toThinSkeleton _).obj S.P) = (toThinSkeleton _).obj (t.functor.obj S.P)
end InducedSubobjectEquivalence
section MonadicUnitCoforkLeg
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonUnitCoLegQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  A : a.toMonad.Algebra
  [h : HasCoequalizer (F.map A.a) (a.counit.app (F.obj A.A))]
abbrev JFMonUnitCoLegQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonUnitCoLegQData C
open Classical in
noncomputable abbrev JFMonUnitCoLegQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonUnitCoLegQInputOf C) : letI := S.d; letI := S.h; S.G.obj (S.F.obj S.A.A) ⟶ S.G.obj (coequalizer (S.F.map S.A.a) (S.a.counit.app (S.F.obj S.A.A))) := letI := S.d; letI := S.h; (Monad.MonadicityInternal.unitCofork S.A).π
open Classical in
noncomputable abbrev JFMonUnitCoLegQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonUnitCoLegQInputOf C) : letI := S.d; letI := S.h; S.G.obj (S.F.obj S.A.A) ⟶ S.G.obj (coequalizer (S.F.map S.A.a) (S.a.counit.app (S.F.obj S.A.A))) := letI := S.d; letI := S.h; S.G.map (coequalizer.π (S.F.map S.A.a) (S.a.counit.app (S.F.obj S.A.A)))
end MonadicUnitCoforkLeg
section PushoutProductRightIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFPushoutProductRightIdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [c : MonoidalClosed C]
  [h : HasPushouts C]
  X : Arrow C
  I : C
  i : IsInitial I
  W : C
abbrev JFPushoutProductRightIdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPushoutProductRightIdCpQData C
open Classical in
noncomputable abbrev JFPushoutProductRightIdCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutProductRightIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; S.X.right ⊗ S.W ⟶ S.X.right ⊗ S.W := letI := S.m; letI := S.c; letI := S.h; (MonoidalCategory.Arrow.PushoutProduct.isInitialIso (W := S.W) S.X S.i).hom.right
open Classical in
noncomputable abbrev JFPushoutProductRightIdCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutProductRightIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; S.X.right ⊗ S.W ⟶ S.X.right ⊗ S.W := letI := S.m; letI := S.c; letI := S.h; 𝟙 (S.X.right ⊗ S.W)
end PushoutProductRightIdentityComponents
section PushoutProductLeftIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFPushoutProductLeftIdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [c : MonoidalClosed C]
  [h : HasPushouts C]
  [b : BraidedCategory C]
  X : Arrow C
  I : C
  i : IsInitial I
  W : C
abbrev JFPushoutProductLeftIdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPushoutProductLeftIdCpQData C
open Classical in
noncomputable abbrev JFPushoutProductLeftIdCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutProductLeftIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; letI := S.b; S.W ⊗ S.X.right ⟶ S.W ⊗ S.X.right := letI := S.m; letI := S.c; letI := S.h; letI := S.b; (MonoidalCategory.Arrow.PushoutProduct.isInitialIso' (W := S.W) S.X S.i).hom.right
open Classical in
noncomputable abbrev JFPushoutProductLeftIdCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPushoutProductLeftIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; letI := S.b; S.W ⊗ S.X.right ⟶ S.W ⊗ S.X.right := letI := S.m; letI := S.c; letI := S.h; letI := S.b; 𝟙 (S.W ⊗ S.X.right)
end PushoutProductLeftIdentityComponents
section PullbackHomRightIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFPullbackHomRightIdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [c : MonoidalClosed C]
  [h : HasPullbacks C]
  X : Arrow C
  I : C
  i : IsTerminal I
  W : C
abbrev JFPullbackHomRightIdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullbackHomRightIdCpQData C
open Classical in
noncomputable abbrev JFPullbackHomRightIdCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackHomRightIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; (ihom S.X.right).obj S.W ⟶ (ihom S.X.right).obj S.W := letI := S.m; letI := S.c; letI := S.h; (MonoidalCategory.Arrow.PullbackHom.isTerminalIso (W := S.W) S.X S.i).hom.left
open Classical in
noncomputable abbrev JFPullbackHomRightIdCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackHomRightIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; (ihom S.X.right).obj S.W ⟶ (ihom S.X.right).obj S.W := letI := S.m; letI := S.c; letI := S.h; 𝟙 ((ihom S.X.right).obj S.W)
end PullbackHomRightIdentityComponents
section PullbackHomLeftIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFPullbackHomLeftIdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [c : MonoidalClosed C]
  [h : HasPullbacks C]
  [b : BraidedCategory C]
  X : Arrow C
  I : C
  i : IsInitial I
  W : C
abbrev JFPullbackHomLeftIdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPullbackHomLeftIdCpQData C
open Classical in
noncomputable abbrev JFPullbackHomLeftIdCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackHomLeftIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; letI := S.b; (ihom S.W).obj S.X.left ⟶ (ihom S.W).obj S.X.left := letI := S.m; letI := S.c; letI := S.h; letI := S.b; (MonoidalCategory.Arrow.PullbackHom.isInitialIso (W := S.W) S.X S.i).hom.left
open Classical in
noncomputable abbrev JFPullbackHomLeftIdCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPullbackHomLeftIdCpQInputOf C) : letI := S.m; letI := S.c; letI := S.h; letI := S.b; (ihom S.W).obj S.X.left ⟶ (ihom S.W).obj S.X.left := letI := S.m; letI := S.c; letI := S.h; letI := S.b; 𝟙 ((ihom S.W).obj S.X.left)
end PullbackHomLeftIdentityComponents
section CanonicalPushoutProductUnitMaps
open CategoryTheory CategoryTheory.Limits Opposite
open MonoidalCategory
structure JFCanPoProdUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : CartesianMonoidalCategory C]
  [c : MonoidalClosed C]
  [h : HasPushouts C]
  X : Arrow C
  I : C
  i : IsInitial I
  T : C
  t : IsTerminal T
abbrev JFCanPoProdUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCanPoProdUnQData C
open Classical in
noncomputable abbrev JFCanPoProdUnQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCanPoProdUnQInputOf C) : letI := S.m; S.X.right ⊗ S.T ⟶ S.X.right := letI := S.m; letI := S.c; letI := S.h; (MonoidalCategory.Arrow.PushoutProduct.isInitialIsTerminalIso S.X S.i S.t).hom.right
open Classical in
noncomputable abbrev JFCanPoProdUnQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCanPoProdUnQInputOf C) : letI := S.m; S.X.right ⊗ S.T ⟶ S.X.right := letI := S.m; letI := S.c; letI := S.h; (MonoidalCategory.Arrow.PushoutProduct.isInitialIsTerminalIso' S.X S.i S.t).hom.right
end CanonicalPushoutProductUnitMaps
section LocalizedTrifunctorTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLocTriFnTrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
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
  C3 : Type
  D3 : Type
  [c3 : Leanify.Types.SmallCategory C3]
  [d3 : Leanify.Types.SmallCategory D3]
  L3 : C3 ⥤ D3
  W3 : MorphismProperty C3
  [a3 : L3.IsLocalization W3]
  [b3 : W3.ContainsIdentities]
  X3 : C3
  F : C1 ⥤ C2 ⥤ C3 ⥤ C
  G : C1 ⥤ C2 ⥤ C3 ⥤ C
  H : D1 ⥤ D2 ⥤ D3 ⥤ C
  K : D1 ⥤ D2 ⥤ D3 ⥤ C
  [r : Localization.Lifting₃ L1 L2 L3 W1 W2 W3 F H]
  [s : Localization.Lifting₃ L1 L2 L3 W1 W2 W3 G K]
  t : F ⟶ G
abbrev JFLocTriFnTrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLocTriFnTrVlQData C
open Classical in
noncomputable abbrev JFLocTriFnTrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLocTriFnTrVlQInputOf C) : Prop := letI := S.c1; letI := S.d1; letI := S.a1; letI := S.b1; letI := S.c2; letI := S.d2; letI := S.a2; letI := S.b2; letI := S.c3; letI := S.d3; letI := S.a3; letI := S.b3; letI := S.r; letI := S.s; (((Localization.lift₃NatTrans S.L1 S.L2 S.L3 S.W1 S.W2 S.W3 S.F S.G S.H S.K S.t).app (S.L1.obj S.X1)).app (S.L2.obj S.X2)).app (S.L3.obj S.X3) = ((((Localization.Lifting₃.iso S.L1 S.L2 S.L3 S.W1 S.W2 S.W3 S.F S.H).hom).app S.X1).app S.X2).app S.X3 ≫ (((S.t).app S.X1).app S.X2).app S.X3 ≫ ((((Localization.Lifting₃.iso S.L1 S.L2 S.L3 S.W1 S.W2 S.W3 S.G S.K).inv).app S.X1).app S.X2).app S.X3
end LocalizedTrifunctorTransformationValues
end Leanify.Types
