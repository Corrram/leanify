import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section ExactObjectPropertyTests
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExObPrTQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : J ⥤ C
abbrev JFExObPrTQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExObPrTQData C
open Classical in
noncomputable abbrev JFExObPrTQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExObPrTQInputOf C) : Prop := letI := S.j; (exactFunctor S.J C S.F ↔ ObjectProperty.preservesFiniteLimits S.F ∧ ObjectProperty.preservesFiniteColimits S.F)
end ExactObjectPropertyTests
section ClassColimitReindexingLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClCoRiLQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  K : Type
  [j : Leanify.Types.SmallCategory J]
  [k : Leanify.Types.SmallCategory K]
  P : ObjectProperty C
  Q : ObjectProperty C
  u : P ≤ Q
  X : C
  A : P.ColimitOfShape J X
  G : K ⥤ J
  [h : G.Final]
  i : K
abbrev JFClCoRiLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClCoRiLQData C
open Classical in
noncomputable abbrev JFClCoRiLQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClCoRiLQInputOf C) : (letI := S.j; letI := S.k; S.A.diag.obj (S.G.obj S.i)) ⟶ S.X := letI := S.j; letI := S.k; letI := S.h; ((S.A.ofLE S.u).reindex S.G).ι.app S.i
open Classical in
noncomputable abbrev JFClCoRiLQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClCoRiLQInputOf C) : (letI := S.j; letI := S.k; S.A.diag.obj (S.G.obj S.i)) ⟶ S.X := letI := S.j; letI := S.k; S.A.ι.app (S.G.obj S.i)
end ClassColimitReindexingLegs
section ClassColimitCanonicalTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClCoCaTQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [j : Leanify.Types.SmallCategory J]
  P : ObjectProperty C
  F : J ⥤ C
  [c : HasColimit F]
  h : ∀ i, P (F.obj i)
  X : C
  e : colimit F ≅ X
  i : J
abbrev JFClCoCaTQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClCoCaTQData C
open Classical in
noncomputable abbrev JFClCoCaTQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClCoCaTQInputOf C) : (letI := S.j; S.F.obj S.i) ⟶ S.X := letI := S.j; letI := S.c; ((ObjectProperty.ColimitOfShape.colimit (P := S.P) S.F S.h).ofIso S.e).ι.app S.i
open Classical in
noncomputable abbrev JFClCoCaTQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClCoCaTQInputOf C) : (letI := S.j; S.F.obj S.i) ⟶ S.X := letI := S.j; letI := S.c; colimit.ι S.F S.i ≫ S.e.hom
end ClassColimitCanonicalTransport
section ProjectiveFactorizationComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFcCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : C
  X : C
  Y : C
  [p : Projective P]
  f : P ⟶ Y
  e : X ⟶ Y
  [h : Epi e]
abbrev JFPrFcCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFcCoQData C
open Classical in
noncomputable abbrev JFPrFcCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFcCoQInputOf C) : S.P ⟶ S.Y := letI := S.p; letI := S.h; Projective.factorThru S.f S.e ≫ S.e
open Classical in
noncomputable abbrev JFPrFcCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFcCoQInputOf C) : S.P ⟶ S.Y := S.f
end ProjectiveFactorizationComposites
section ProjectiveSyzygyComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrSyCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  [h : EnoughProjectives C]
  X : C
  Y : C
  f : X ⟶ Y
  [c : HasKernel f]
abbrev JFPrSyCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrSyCoQData C
open Classical in
noncomputable abbrev JFPrSyCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSyCoQInputOf C) : (letI := S.z; letI := S.h; letI := S.c; Projective.syzygies S.f) ⟶ S.Y := letI := S.z; letI := S.h; letI := S.c; Projective.d S.f ≫ S.f
open Classical in
noncomputable abbrev JFPrSyCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSyCoQInputOf C) : (letI := S.z; letI := S.h; letI := S.c; Projective.syzygies S.f) ⟶ S.Y := letI := S.z; letI := S.h; letI := S.c; 0
end ProjectiveSyzygyComposites
section PrelaxStructureIdentityMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlStIdMQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : PrelaxFunctorStruct C D
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  u : f ⟶ g
abbrev JFPlStIdMQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPlStIdMQData C
open Classical in
noncomputable abbrev JFPlStIdMQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPlStIdMQInputOf C) : Prop := letI := S.d; (PrelaxFunctorStruct.comp (PrelaxFunctorStruct.id C) S.F).map₂ S.u = S.F.map₂ S.u
end PrelaxStructureIdentityMaps
section ProfunctorOppositeEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrOpEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : Profunctor.{0} C D
  X : C
  Y : D
abbrev JFPrOpEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrOpEvQData C
open Classical in
noncomputable abbrev JFPrOpEvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrOpEvQInputOf C) : Prop := letI := S.d; ((Profunctor.op S.P).obj (op S.Y)).obj (op (op S.X)) = (S.P.obj S.X).obj (op S.Y)
end ProfunctorOppositeEvaluation
section ProfunctorUniverseLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrUvLiQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : Profunctor.{0} C D
  X : C
  Y : D
abbrev JFPrUvLiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrUvLiQData C
open Classical in
noncomputable abbrev JFPrUvLiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrUvLiQInputOf C) : Prop := letI := S.d; ((Profunctor.ulift1 S.P).obj S.X).obj (op S.Y) = ((Profunctor.ulift.{1} S.P).obj S.X).obj (op S.Y) ∧ ((Profunctor.ulift1 S.P).obj S.X).obj (op S.Y) = ULift.{1} ((S.P.obj S.X).obj (op S.Y))
end ProfunctorUniverseLifts
section ProfunctorDoubleWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrDoWhVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  D : Type
  [a : Leanify.Types.SmallCategory A]
  [b : Leanify.Types.SmallCategory B]
  [d : Leanify.Types.SmallCategory D]
  P : Profunctor.{0} C D
  F : A ⥤ C
  G : B ⥤ D
  X : A
  Y : B
abbrev JFPrDoWhVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrDoWhVQData C
open Classical in
noncomputable abbrev JFPrDoWhVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrDoWhVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; ((Profunctor.whiskerLeft₂ S.P S.F S.G).obj S.X).obj (op S.Y) = (S.P.obj (S.F.obj S.X)).obj (op (S.G.obj S.Y))
end ProfunctorDoubleWhiskeringValues
section HypercoverIntersectionProjectionMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyInPrMQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : PreZeroHypercover.{0} X
  B : PreZeroHypercover.{0} X
  [h : ∀ i j, HasPullback (A.f i) (B.f j)]
  i : A.I₀
  j : B.I₀
abbrev JFHyInPrMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyInPrMQData C
open Classical in
noncomputable abbrev JFHyInPrMQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyInPrMQInputOf C) : (letI := S.h; pullback (S.A.f S.i) (S.B.f S.j)) ⟶ S.X := letI := S.h; (PreZeroHypercover.interFst S.A S.B).h₀ (S.i, S.j) ≫ S.A.f S.i
open Classical in
noncomputable abbrev JFHyInPrMQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyInPrMQInputOf C) : (letI := S.h; pullback (S.A.f S.i) (S.B.f S.j)) ⟶ S.X := letI := S.h; (PreZeroHypercover.interSnd S.A S.B).h₀ (S.i, S.j) ≫ S.B.f S.j
end HypercoverIntersectionProjectionMaps
section ZeroHypercoverGlueRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZeHyGlRQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  [h : J.toGrothendieck.Subcanonical]
  X : C
  Y : C
  A : J.ZeroHypercover X
  [p : A.HasPullbacks]
  f : ∀ i, A.X i ⟶ Y
  w : ∀ i j, pullback.fst (A.f i) (A.f j) ≫ f i = pullback.snd (A.f i) (A.f j) ≫ f j
  i : A.I₀
abbrev JFZeHyGlRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZeHyGlRQData C
open Classical in
noncomputable abbrev JFZeHyGlRQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHyGlRQInputOf C) : S.A.X S.i ⟶ S.Y := letI := S.h; letI := S.p; S.A.f S.i ≫ S.A.glueMorphisms S.f S.w
open Classical in
noncomputable abbrev JFZeHyGlRQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZeHyGlRQInputOf C) : S.A.X S.i ⟶ S.Y := S.f S.i
end ZeroHypercoverGlueRestrictions
section OneHypercoverGlueRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOnHyGlRQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : J.Subcanonical]
  X : C
  Y : C
  A : J.OneHypercover X
  f : ∀ i, A.X i ⟶ Y
  w : ∀ ⦃i j : A.I₀⦄ (k : A.I₁ i j), A.p₁ k ≫ f i = A.p₂ k ≫ f j
  i : A.I₀
abbrev JFOnHyGlRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOnHyGlRQData C
open Classical in
noncomputable abbrev JFOnHyGlRQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOnHyGlRQInputOf C) : S.A.X S.i ⟶ S.Y := letI := S.h; S.A.f S.i ≫ S.A.glueMorphisms S.f S.w
open Classical in
noncomputable abbrev JFOnHyGlRQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOnHyGlRQInputOf C) : S.A.X S.i ⟶ S.Y := S.f S.i
end OneHypercoverGlueRestrictions
section MonicSliceAdjointRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMnSlAdRQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasPullbacks C]
  X : C
  Y : C
  f : X ⟶ Y
  [h : Mono f]
  A : MonoOver X
  B : MonoOver Y
  g : (MonoOver.map f).obj A ⟶ B
abbrev JFMnSlAdRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMnSlAdRQData C
open Classical in
noncomputable abbrev JFMnSlAdRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnSlAdRQInputOf C) : Prop := letI := S.p; letI := S.h; let e := (MonoOver.mapPullbackAdj S.f).homEquiv S.A S.B; e.symm (e S.g) = S.g
end MonicSliceAdjointRecovery
section SingletonPresieveFamilyRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiPrFaRQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : C
  Y : C
  f : X ⟶ Y
  x : (Presieve.singleton f).FamilyOfElements P
abbrev JFSiPrFaRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiPrFaRQData C
open Classical in
noncomputable abbrev JFSiPrFaRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiPrFaRQInputOf C) : Prop := let e := Presieve.FamilyOfElements.singletonEquiv S.P S.f; e.symm (e S.x) = S.x
end SingletonPresieveFamilyRecovery
section PresieveSectionPullbackCompatibility
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrSePbCQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  [h : (Presieve.ofArrows X f).HasPairwisePullbacks]
  s : P.obj (op B)
abbrev JFPrSePbCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrSePbCQData C
open Classical in
noncomputable abbrev JFPrSePbCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSePbCQInputOf C) : Prop := letI := S.h; Presieve.Arrows.PullbackCompatible S.P S.f (Presieve.Arrows.toCompatible S.P S.f S.s).val
end PresieveSectionPullbackCompatibility
section PresieveFamilyRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFaRsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  I : Type
  X : I → C
  B : C
  f : ∀ i, X i ⟶ B
  x : ∀ i, P.obj (op (X i))
  h : Presieve.Arrows.Compatible P f x
  i : I
abbrev JFPrFaRsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFaRsVQData C
open Classical in
noncomputable abbrev JFPrFaRsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFaRsVQInputOf C) : Prop := S.h.familyOfElements (S.f S.i) (Presieve.ofArrows.mk S.i) = S.x S.i
end PresieveFamilyRestrictionValues
section OrdinaryYonedaCoconeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrYoCcLQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  A : CostructuredArrow yoneda P
abbrev JFOrYoCcLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrYoCcLQData C
open Classical in
noncomputable abbrev JFOrYoCcLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrYoCcLQInputOf C) : Prop := (Presheaf.tautologicalCocone S.P).ι.app S.A = S.A.hom
end OrdinaryYonedaCoconeLegs
section LiftedYonedaCoconeLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiYoCcLQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type 1
  A : CostructuredArrow uliftYoneda.{1} P
abbrev JFLiYoCcLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiYoCcLQData C
open Classical in
noncomputable abbrev JFLiYoCcLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiYoCcLQInputOf C) : Prop := (Presheaf.tautologicalCocone'.{1} S.P).ι.app S.A = S.A.hom
end LiftedYonedaCoconeLegs
section SheafAmalgamationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShAmCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology A
  P : Aᵒᵖ ⥤ C
  h : Presheaf.IsSheaf J P
  X : A
  B : J.Cover X
  E : C
  x : ∀ i : B.Arrow, E ⟶ P.obj (op i.Y)
  w : ∀ ⦃i j : B.Arrow⦄ (r : i.Relation j), x i ≫ P.map r.g₁.op = x j ≫ P.map r.g₂.op
  i : B.Arrow
abbrev JFShAmCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShAmCoQData C
open Classical in
noncomputable abbrev JFShAmCoQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShAmCoQInputOf C) : S.E ⟶ (letI := S.a; S.P.obj (op S.i.Y)) := letI := S.a; S.h.amalgamate S.B S.x S.w ≫ S.P.map S.i.f.op
open Classical in
noncomputable abbrev JFShAmCoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShAmCoQInputOf C) : S.E ⟶ (letI := S.a; S.P.obj (op S.i.Y)) := letI := S.a; S.x S.i
end SheafAmalgamationComponents
section SheafCoveringFamilyRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCvFaRQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  J : GrothendieckTopology A
  P : Aᵒᵖ ⥤ C
  h : Presheaf.IsSheaf J P
  I : Type
  X : I → A
  B : A
  f : ∀ i, X i ⟶ B
  u : Sieve.ofArrows X f ∈ J B
  E : C
  x : ∀ i, E ⟶ P.obj (op (X i))
  w : ∀ ⦃W : A⦄ ⦃i j : I⦄ (r : W ⟶ X i) (s : W ⟶ X j), r ≫ f i = s ≫ f j → x i ≫ P.map r.op = x j ≫ P.map s.op
  i : I
abbrev JFShCvFaRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCvFaRQData C
open Classical in
noncomputable abbrev JFShCvFaRQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCvFaRQInputOf C) : S.E ⟶ (letI := S.a; S.P.obj (op (S.X S.i))) := letI := S.a; S.h.amalgamateOfArrows S.f S.u S.x S.w ≫ S.P.map (S.f S.i).op
open Classical in
noncomputable abbrev JFShCvFaRQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCvFaRQInputOf C) : S.E ⟶ (letI := S.a; S.P.obj (op (S.X S.i))) := letI := S.a; S.x S.i
end SheafCoveringFamilyRestrictions
section ObjectFamilyRestrictionEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFObFaRsEQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  I : Type
  Y : I → C
  x : Presheaf.FamilyOfElementsOnObjects F Y
  h : x.IsCompatible
  X : C
  Z : C
  f : Z ⟶ X
  i : I
  g : Z ⟶ Y i
abbrev JFObFaRsEQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFObFaRsEQData C
open Classical in
noncomputable abbrev JFObFaRsEQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFObFaRsEQInputOf C) : Prop := S.x.familyOfElements S.X S.f ⟨S.i, ⟨S.g⟩⟩ = S.F.map S.g.op (S.x S.i)
end ObjectFamilyRestrictionEvaluation
section GeneratedSubsheafRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGeSuRsQData (C : Type) [Leanify.Types.SmallCategory C] where
  K : Precoverage C
  F : Cᵒᵖ ⥤ Type
  A : ∀ X : C, Set (F.obj (op X))
  X : C
  Y : C
  f : X ⟶ Y
  y : F.obj (op Y)
  h : y ∈ A Y
abbrev JFGeSuRsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGeSuRsQData C
open Classical in
noncomputable abbrev JFGeSuRsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGeSuRsQInputOf C) : Prop := S.F.map S.f.op S.y ∈ (S.K.subsheafify (F := S.F) S.A).obj (op S.X)
end GeneratedSubsheafRestrictions
section InverseCohomologyWitnesses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCoWiQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Cᵒᵖ ⥤ GrpCat.{0}
  I : Type
  U : I → C
  x : PresheafOfGroups.OneCocycle G U
  y : PresheafOfGroups.OneCocycle G U
  a : PresheafOfGroups.ZeroCochain G U
  h : PresheafOfGroups.OneCohomologyRelation x.toOneCochain y.toOneCochain a
abbrev JFInCoWiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCoWiQData C
open Classical in
noncomputable abbrev JFInCoWiQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCoWiQInputOf C) : Prop := PresheafOfGroups.OneCocycle.IsCohomologous S.y S.x ∧ PresheafOfGroups.OneCohomologyRelation S.y.toOneCochain S.x.toOneCochain S.a⁻¹
end InverseCohomologyWitnesses
section ReindexedEqualityTransportNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReEqTrNQData (C : Type) where
  D : C → Type
  [d : ∀ i, CategoryTheory.Category.{0} (D i)]
  J : Type
  f : J → C
  i : J
  j : J
  h : i = j
  X : D (f i)
  Y : D (f i)
  g : X ⟶ Y
abbrev JFReEqTrNQInputOf (C : Type) := JFReEqTrNQData C
open Classical in
noncomputable abbrev JFReEqTrNQLawOf {C : Type} (S : JFReEqTrNQInputOf C) : Prop := letI := S.d; let e := (CategoryTheory.Pi.eqToEquivalenceFunctorIso S.D S.f S.h).hom; (CategoryTheory.Pi.eqToEquivalence S.D (congrArg S.f S.h)).functor.map S.g ≫ e.app S.Y = e.app S.X ≫ (CategoryTheory.Pi.eqToEquivalence (fun j => S.D (S.f j)) S.h).functor.map S.g
end ReindexedEqualityTransportNaturality
section FiberBinaryProductElementRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiPrElRQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : PreGaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  X : C
  Y : C
  x : F.obj X
  y : F.obj Y
abbrev JFFiPrElRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiPrElRQData C
open Classical in
noncomputable abbrev JFFiPrElRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiPrElRQInputOf C) : Prop := letI := S.p; letI := S.h; S.F.map Limits.prod.fst ((PreGaloisCategory.fiberBinaryProductEquiv S.F S.X S.Y).symm (S.x, S.y)) = S.x
end FiberBinaryProductElementRecovery
section FiberPullbackElementRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiPbElRQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : PreGaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  x : F.obj X
  y : F.obj Y
  w : F.map f x = F.map g y
abbrev JFFiPbElRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiPbElRQData C
open Classical in
noncomputable abbrev JFFiPbElRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiPbElRQInputOf C) : Prop := letI := S.p; letI := S.h; S.F.map (pullback.fst S.f S.g) ((PreGaloisCategory.fiberPullbackEquiv S.F S.f S.g).symm ⟨(S.x, S.y), S.w⟩) = S.x
end FiberPullbackElementRecovery
section FiberEqualizerElementRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiEqElRQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : PreGaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  x : F.obj X
  w : F.map f x = F.map g x
abbrev JFFiEqElRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiEqElRQData C
open Classical in
noncomputable abbrev JFFiEqElRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiEqElRQInputOf C) : Prop := letI := S.p; letI := S.h; S.F.map (equalizer.ι S.f S.g) ((PreGaloisCategory.fiberEqualizerEquiv S.F S.f S.g).symm ⟨S.x, S.w⟩) = S.x
end FiberEqualizerElementRecovery
section GaloisSystemAutomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaSyAuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  f : Aut F
abbrev JFGaSyAuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaSyAuVQData C
open Classical in
noncomputable abbrev JFGaSyAuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaSyAuVQInputOf C) : Prop := letI := S.p; letI := S.h; (PreGaloisCategory.autMulEquivAutGalois S.F S.f).unop = PreGaloisCategory.endEquivAutGalois S.F (Aut.toEnd S.F S.f) ∧ PreGaloisCategory.autMulEquivAutGalois S.F S.f = PreGaloisCategory.endMulEquivAutGalois S.F (Aut.toEnd S.F S.f)
end GaloisSystemAutomorphismValues
section GaloisAutomorphismProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaAuPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : GaloisCategory C]
  X : C
  Y : C
  [h : PreGaloisCategory.IsConnected X]
  [k : PreGaloisCategory.IsGalois Y]
  f : X ⟶ Y
  a : Aut X
  b : Aut X
abbrev JFGaAuPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaAuPrQData C
open Classical in
noncomputable abbrev JFGaAuPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaAuPrQInputOf C) : Prop := letI := S.p; letI := S.h; letI := S.k; let m := PreGaloisCategory.autMapHom S.f; m (S.a * S.b) = m S.a * m S.b
end GaloisAutomorphismProducts
section GaloisFiberSectionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaFiSeRQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  f : CategoryTheory.End F
abbrev JFGaFiSeRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaFiSeRQData C
open Classical in
noncomputable abbrev JFGaFiSeRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaFiSeRQInputOf C) : Prop := letI := S.p; letI := S.h; let e := PreGaloisCategory.endEquivSectionsFibers S.F; e.symm (e S.f) = S.f
end GaloisFiberSectionRecovery

section
open scoped ENNReal NNReal
structure JBHolderSeriesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  i : I
  T : I → E →L[ℝ] E
  B : I → E →L[ℝ] E →L[ℝ] ℝ
  K : ℝ≥0
  ht : ∀ j, ‖T j‖ ≤ (K : ℝ)
  hb : ∀ j, ‖B j‖ ≤ (K : ℝ)
  x : lp (fun _ : I => E) 2
  y : lp (fun _ : I => E) 2
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBHolderSeriesValueOf (z : JBHolderSeriesOf E) : ℝ :=
  lp.dualPairing (E := fun _ : z.I => E) (F := fun _ : z.I => E) 2 2 z.B z.hb z.x z.y
noncomputable abbrev JBHolderSeriesSumOf (z : JBHolderSeriesOf E) : ℝ :=
  ∑' j, z.B j (z.x j) (z.y j)
noncomputable abbrev JBHolderSeriesDualOf (z : JBHolderSeriesOf E) : Prop :=
  ‖lp.dualPairing (E := fun _ : z.I => E) (F := fun _ : z.I => E) 2 2 z.B z.hb‖ ≤ (z.K : ℝ)
noncomputable abbrev JBHolderSeriesOperatorOf (z : JBHolderSeriesOf E) : Prop :=
  ‖lp.mapCLM (E := fun _ : z.I => E) (F := fun _ : z.I => E) 2 z.T z.K.2 z.ht‖ ≤ (z.K : ℝ)
noncomputable abbrev JBHolderSeriesPointOf (z : JBHolderSeriesOf E) : Prop :=
  lp.holder (E := fun _ : z.I => E) (F := fun _ : z.I => E) (G := fun _ : z.I => ℝ) 1 z.B z.hb z.x z.y z.i = z.B z.i (z.x z.i) (z.y z.i)
noncomputable abbrev JBHolderSeriesBilinOf (z : JBHolderSeriesOf E) : Prop :=
  lp.holderL (E := fun _ : z.I => E) (F := fun _ : z.I => E) (G := fun _ : z.I => ℝ) 1 z.B z.hb z.x z.y = lp.holderₗ (E := fun _ : z.I => E) (F := fun _ : z.I => E) (G := fun _ : z.I => ℝ) 1 z.B z.hb z.x z.y
noncomputable abbrev JBHolderSeriesBoundOf (z : JBHolderSeriesOf E) : Prop :=
  ‖lp.holderL (E := fun _ : z.I => E) (F := fun _ : z.I => E) (G := fun _ : z.I => ℝ) (p := 2) (q := 2) 1 z.B z.hb‖ ≤ (z.K : ℝ)

end
section
structure JBQuarterBasisOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [dim : Fact (Module.finrank ℝ E = 2)]
  o : Orientation ℝ E (Fin 2)
  x : E
  y : E
  h : x ≠ 0
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBQuarterBasisValueOf (z : JBQuarterBasisOf E) : ℝ :=
  let _ := z.dim
  z.o.areaForm' z.x z.y
noncomputable abbrev JBQuarterBasisBaseOf (z : JBQuarterBasisOf E) : ℝ :=
  let _ := z.dim
  z.o.areaForm z.x z.y
noncomputable abbrev JBQuarterBasisInnerOf (z : JBQuarterBasisOf E) : Prop :=
  let _ := z.dim
  Inner.inner ℝ (z.o.rightAngleRotationAux₁ z.x) z.y = z.o.areaForm z.x z.y
noncomputable abbrev JBQuarterBasisIsoOf (z : JBQuarterBasisOf E) : Prop :=
  let _ := z.dim
  ‖z.o.rightAngleRotationAux₂ z.x‖ = ‖z.x‖
noncomputable abbrev JBQuarterBasisBasisOf (z : JBQuarterBasisOf E) : Prop :=
  let _ := z.dim
  z.o.basisRightAngleRotation z.x z.h 0 = z.x
noncomputable abbrev JBQuarterBasisRotationOf (z : JBQuarterBasisOf E) : Prop :=
  let _ := z.dim
  z.o.basisRightAngleRotation z.x z.h 1 = z.o.rightAngleRotation z.x

end
section
open FixedDetMatrices
structure JBModularPivotOf where
  m : ℤ
  hm : m ≠ 0
  A : FixedDetMatrix (Fin 2) ℤ m
  h : A.1 1 0 ≠ 0

noncomputable def JBModularTerminal {m : ℤ} (A : FixedDetMatrix (Fin 2) ℤ m) :
    {B : FixedDetMatrix (Fin 2) ℤ m // B.1 1 0 = 0} :=
  reduce_rec (C := fun _ => {B : FixedDetMatrix (Fin 2) ℤ m // B.1 1 0 = 0})
    (fun B h => ⟨B,h⟩) (fun _ _ B => B) A
noncomputable abbrev JBModularPivotValueOf (z : JBModularPivotOf) : ℝ :=
  ((reduce z.A).1.det : ℝ)
noncomputable abbrev JBModularPivotBaseOf (z : JBModularPivotOf) : ℝ :=
  (z.m : ℝ)
noncomputable abbrev JBModularPivotStepOf (z : JBModularPivotOf) : Prop :=
  reduce (reduceStep z.A) = reduce z.A
noncomputable abbrev JBModularPivotStopOf (z : JBModularPivotOf) : Prop :=
  (JBModularTerminal z.A).1.1 1 0 = 0
noncomputable abbrev JBModularPivotRepsOf (z : JBModularPivotOf) : Prop :=
  reduce z.A ∈ reps z.m
noncomputable abbrev JBModularPivotPositiveOf (z : JBModularPivotOf) : Prop :=
  0 < (reduce z.A).1 0 0

end
section
structure JBSymTensorTestOf (K : Type) [Field K] where
  I : Type
  e : Equiv.Perm I
  E : Type
  [add : AddCommGroup E]
  [modu : Module K E]
  f : I → E
  a : K
  φ : SymmetricPower K I E →ₗ[K] K
variable {K : Type} [Field K]
noncomputable abbrev JBSymTensorTestValueOf (z : JBSymTensorTestOf K) : K :=
  let _ := z.add
  let _ := z.modu
  z.φ (z.a • SymmetricPower.tprod K z.f)
noncomputable abbrev JBSymTensorTestBaseOf (z : JBSymTensorTestOf K) : K :=
  let _ := z.add
  let _ := z.modu
  z.a * z.φ (SymmetricPower.tprod K z.f)
noncomputable abbrev JBSymTensorTestPermOf (z : JBSymTensorTestOf K) : Prop :=
  let _ := z.add
  let _ := z.modu
  SymmetricPower.Rel K z.I z.E (PiTensorProduct.tprod K z.f) (PiTensorProduct.tprod K (fun i => z.f (z.e i)))
noncomputable abbrev JBSymTensorTestEqOf (z : JBSymTensorTestOf K) : Prop :=
  let _ := z.add
  let _ := z.modu
  SymmetricPower.tprod K (fun i => z.f (z.e i)) = SymmetricPower.tprod K z.f
noncomputable abbrev JBSymTensorTestActionOf (z : JBSymTensorTestOf K) : Prop :=
  let _ := z.add
  let _ := z.modu
  SymmetricPower.smul' z.I z.E z.a (SymmetricPower.tprod K z.f) = z.a • SymmetricPower.tprod K z.f
noncomputable abbrev JBSymTensorTestRangeOf (z : JBSymTensorTestOf K) : Prop :=
  let _ := z.add
  let _ := z.modu
  LinearMap.range (SymmetricPower.mk K z.I z.E) = ⊤

end
section
structure JBTensorDualDistribOf (K : Type) [Field K] where
  I : Type
  [fi : Fintype I]
  J : I → Type
  [fj : ∀ i, Finite (J i)]
  E : I → Type
  [add : ∀ i, AddCommGroup (E i)]
  [modu : ∀ i, Module K (E i)]
  b : ∀ i, Module.Basis (J i) K (E i)
  f : ∀ i, Module.Dual K (E i)
  x : ∀ i, E i
variable {K : Type} [Field K]
noncomputable abbrev JBTensorDualDistribValueOf (z : JBTensorDualDistribOf K) : K :=
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  PiTensorProduct.dualDistrib (PiTensorProduct.tprod K z.f) (PiTensorProduct.tprod K z.x)
noncomputable abbrev JBTensorDualDistribBaseOf (z : JBTensorDualDistribOf K) : K :=
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  ∏ i, z.f i (z.x i)
noncomputable abbrev JBTensorDualDistribForwardOf (z : JBTensorDualDistribOf K) : Prop :=
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  let _ := z.fj
  PiTensorProduct.dualDistribEquivOfBasis z.b (PiTensorProduct.tprod K z.f) = PiTensorProduct.dualDistrib (PiTensorProduct.tprod K z.f)
noncomputable abbrev JBTensorDualDistribCanonicalOf (z : JBTensorDualDistribOf K) : Prop :=
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  let _ := z.fj
  let _ : ∀ i, Module.Finite K (z.E i) := fun i => Module.Finite.of_basis (z.b i)
  PiTensorProduct.dualDistribEquiv (PiTensorProduct.tprod K z.f) = PiTensorProduct.dualDistribEquivOfBasis z.b (PiTensorProduct.tprod K z.f)
noncomputable abbrev JBTensorDualDistribLeftOf (z : JBTensorDualDistribOf K) : Prop :=
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  let _ := z.fj
  PiTensorProduct.dualDistrib.comp (PiTensorProduct.dualDistribInvOfBasis z.b) = LinearMap.id
noncomputable abbrev JBTensorDualDistribRightOf (z : JBTensorDualDistribOf K) : Prop :=
  let _ := z.fi
  let _ := z.add
  let _ := z.modu
  let _ := z.fj
  (PiTensorProduct.dualDistribInvOfBasis z.b).comp PiTensorProduct.dualDistrib = LinearMap.id

end
section
structure JBLinearBasesOf (R : Type) [CommRing R] where
  I : Type
  i : I
  [ne : Nonempty I]
  B : I → AddSubgroup R
  h : RingSubgroupsBasis B
  M : Type
  [ag : AddCommGroup M]
  [mo : Module R M]
  F : I → Submodule R M
  s : h.toRingFilterBasis.SubmodulesBasis F
variable {R : Type} [CommRing R]
noncomputable abbrev JBLinearBasesValueOf (z : JBLinearBasesOf R) : Set R :=
  let _ := z.ne
  let _ := z.h.topology
  (z.h.openAddSubgroup z.i : Set R)
noncomputable abbrev JBLinearBasesBaseOf (z : JBLinearBasesOf R) : Set R :=
  (z.B z.i : Set R)
noncomputable abbrev JBLinearBasesZeroOf (z : JBLinearBasesOf R) : Prop :=
  let _ := z.ne
  (z.B z.i : Set R) ∈ z.h.toRingFilterBasis.toAddGroupFilterBasis
noncomputable abbrev JBLinearBasesFilterOf (z : JBLinearBasesOf R) : Prop :=
  let _ := z.ne
  let _ := z.ag
  let _ := z.mo
  let _ := z.h.toRingFilterBasis.topology
  let H := z.h.toRingFilterBasis.submodulesBasisIsBasis z.s
  z.h.toRingFilterBasis.moduleFilterBasis z.s = H.toModuleFilterBasis
noncomputable abbrev JBLinearBasesSubgroupOf (z : JBLinearBasesOf R) : Prop :=
  let _ := z.ne
  let _ := z.ag
  let _ := z.mo
  let _ := z.h.toRingFilterBasis.topology
  let H := z.h.toRingFilterBasis.submodulesBasisIsBasis z.s
  let _ := H.topology
  (H.openAddSubgroup z.i : Set z.M) = (z.F z.i : Set z.M)
noncomputable abbrev JBLinearBasesMemberOf (z : JBLinearBasesOf R) : Prop :=
  let _ := z.ne
  let _ := z.ag
  let _ := z.mo
  let _ := z.h.toRingFilterBasis.topology
  (z.F z.i : Set z.M) ∈ (z.h.toRingFilterBasis.moduleFilterBasis z.s).toAddGroupFilterBasis

end
section
structure JBBlockSeriesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : FormalMultilinearSeries ℝ E E
  q : FormalMultilinearSeries ℝ E E
  n : ℕ
  v : Fin n → E
  a : Composition n
  b : Composition a.length
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBlockSeriesValueOf (z : JBBlockSeriesOf E) : E :=
  z.q.compAlongComposition z.p z.a z.v
noncomputable abbrev JBBlockSeriesBaseOf (z : JBBlockSeriesOf E) : E :=
  z.q z.a.length (z.p.applyComposition z.a z.v)
noncomputable abbrev JBBlockSeriesMultilinearOf (z : JBBlockSeriesOf E) : Prop :=
  z.q.compAlongComposition z.p z.a = (z.q z.a.length).compAlongComposition z.p z.a
noncomputable abbrev JBBlockSeriesRemoveOf (z : JBBlockSeriesOf E) : Prop :=
  z.p.removeZero.applyComposition z.a = z.p.applyComposition z.a
noncomputable abbrev JBBlockSeriesGatherOf (z : JBBlockSeriesOf E) : Prop :=
  (Composition.sigmaEquivSigmaPi z.n ⟨z.a,z.b⟩).1 = z.a.gather z.b
noncomputable abbrev JBBlockSeriesRefineOf (z : JBBlockSeriesOf E) : Prop :=
  (Composition.sigmaEquivSigmaPi z.n).symm ⟨z.a.gather z.b, z.a.sigmaCompositionAux z.b⟩ = ⟨z.a,z.b⟩

end
section
structure JBAngleMotionOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [dim : Fact (Module.finrank ℝ E = 2)]
  [ori : Module.Oriented ℝ E (Fin 2)]
  θ : Real.Angle
  x : E
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBAngleMotionValueOf (z : JBAngleMotionOf E) : E :=
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  o.rotationAux z.θ z.x
noncomputable abbrev JBAngleMotionBaseOf (z : JBAngleMotionOf E) : E :=
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  o.rotation z.θ z.x
noncomputable abbrev JBAngleMotionTrigOf (z : JBAngleMotionOf E) : Prop :=
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  o.rotationAux z.θ z.x = Real.Angle.cos z.θ • z.x + Real.Angle.sin z.θ • o.rightAngleRotation z.x
noncomputable abbrev JBAngleMotionNormOf (z : JBAngleMotionOf E) : Prop :=
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  ‖o.rotation z.θ z.x‖ = ‖z.x‖
noncomputable abbrev JBAngleMotionInverseOf (z : JBAngleMotionOf E) : Prop :=
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  (o.rotation z.θ).symm = o.rotation (-z.θ)
noncomputable abbrev JBAngleMotionOrientationOf (z : JBAngleMotionOf E) : Prop :=
  let _ := z.dim
  let _ := z.ori
  let o : Orientation ℝ E (Fin 2) := EuclideanGeometry.o
  (-o).rotation z.θ = o.rotation (-z.θ)

end
section
open Affine.Simplex Affine.Simplex.PointsWithCircumcenterIndex
structure JBMongeFaceOf where
  n : ℕ
  i : Fin (n + 3)
  j : Fin (n + 3)
  h : i ≠ j
noncomputable abbrev JBMongeFaceValueOf (z : JBMongeFaceOf) : ℝ :=
  mongePointWeightsWithCircumcenter z.n circumcenterIndex
noncomputable abbrev JBMongeFaceBaseOf (z : JBMongeFaceOf) : ℝ :=
  mongePointVSubFaceCentroidWeightsWithCircumcenter z.i z.j circumcenterIndex
noncomputable abbrev JBMongeFaceSumOf (z : JBMongeFaceOf) : Prop :=
  ∑ i, mongePointWeightsWithCircumcenter z.n i = 1
noncomputable abbrev JBMongeFaceVerticesOf (z : JBMongeFaceOf) : Prop :=
  mongePointWeightsWithCircumcenter z.n (pointIndex z.i) = mongePointWeightsWithCircumcenter z.n (pointIndex z.j)
noncomputable abbrev JBMongeFaceDiffOf (z : JBMongeFaceOf) : Prop :=
  mongePointVSubFaceCentroidWeightsWithCircumcenter z.i z.j = mongePointWeightsWithCircumcenter z.n - centroidWeightsWithCircumcenter {z.i, z.j}ᶜ
noncomputable abbrev JBMongeFaceZeroOf (z : JBMongeFaceOf) : Prop :=
  ∑ i, mongePointVSubFaceCentroidWeightsWithCircumcenter z.i z.j i = 0

end
section
open EuclideanGeometry
structure JBAffineNormalOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  s : AffineSubspace ℝ E
  [project : s.direction.HasOrthogonalProjection]
  q : E
  hq : q ∈ s
  p : E
  hp : p ∉ s
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBAffineNormalValueOf (z : JBAffineNormalOf E) : ℝ :=
  let _ : Nonempty z.s := ⟨⟨z.q, z.hq⟩⟩
  let _ := z.project
  z.s.signedInfDist z.p z.p
noncomputable abbrev JBAffineNormalBaseOf (z : JBAffineNormalOf E) : ℝ :=
  let _ : Nonempty z.s := ⟨⟨z.q, z.hq⟩⟩
  let _ := z.project
  ‖z.p -ᵥ (orthogonalProjection z.s z.p : E)‖
noncomputable abbrev JBAffineNormalPosOf (z : JBAffineNormalOf E) : Prop :=
  let _ : Nonempty z.s := ⟨⟨z.q, z.hq⟩⟩
  let _ := z.project
  0 ≤ z.s.signedInfDist z.p z.p
noncomputable abbrev JBAffineNormalZeroOf (z : JBAffineNormalOf E) : Prop :=
  let _ : Nonempty z.s := ⟨⟨z.q, z.hq⟩⟩
  let _ := z.project
  z.s.signedInfDist z.p z.q = 0
noncomputable abbrev JBAffineNormalNormalOf (z : JBAffineNormalOf E) : Prop :=
  let _ : Nonempty z.s := ⟨⟨z.q, z.hq⟩⟩
  let _ := z.project
  z.s.signedInfDist z.p = signedDist (z.p -ᵥ (orthogonalProjection z.s z.p : E)) z.q

end
section
structure JBSimplicialTestOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  s : Set E
  hs : s.Finite
  hi : LinearIndepOn ℝ id s
  C : PointedCone ℝ E
  h : PointedCone.hull ℝ s = C
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSimplicialTestValueOf (z : JBSimplicialTestOf E) : Set E :=
  (z.C : Set E)
noncomputable abbrev JBSimplicialTestBaseOf (z : JBSimplicialTestOf E) : Set E :=
  (PointedCone.hull ℝ z.s : Set E)
noncomputable abbrev JBSimplicialTestGeneratorsOf (z : JBSimplicialTestOf E) : Prop :=
  z.s ⊆ PointedCone.hull ℝ z.s
noncomputable abbrev JBSimplicialTestSimplicialOf (z : JBSimplicialTestOf E) : Prop :=
  (PointedCone.hull ℝ z.s).IsSimplicial
noncomputable abbrev JBSimplicialTestCriterionOf (z : JBSimplicialTestOf E) : Prop :=
  z.C.IsSimplicial
noncomputable abbrev JBSimplicialTestContainOf (z : JBSimplicialTestOf E) : Prop :=
  (PointedCone.hull ℝ z.s : Set E) ⊆ Submodule.span ℝ z.s

end
section
open Bundle FiberBundle Function NormedSpace VectorField
open scoped Manifold ContDiff RealInnerProductSpace
noncomputable abbrev JBMetricCompatTM {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {M : Type} [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℝ, E) 2 M]
    [RiemannianBundle (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) 1 E (fun (x : M) ↦ TangentSpace 𝓘(ℝ, E) x)]
    (D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : M → Type)) : Prop :=
  D.IsMetricCompatible (M := M) (V := TangentSpace 𝓘(ℝ, E))
structure JBLeviMetricOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  D : CovariantDerivative 𝓘(ℝ, E) E (TangentSpace 𝓘(ℝ, E) : E → Type)
  h : D.IsLeviCivitaConnection
  x : E
  v : TangentSpace 𝓘(ℝ, E) x
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBLeviMetricValueOf (z : JBLeviMetricOf E) : E :=
  let _ := z.fd
  z.D.torsion z.x z.v z.v
noncomputable abbrev JBLeviMetricZeroOf (z : JBLeviMetricOf E) : E :=
  (0 : TangentSpace 𝓘(ℝ, E) z.x)
noncomputable abbrev JBLeviMetricTorsionOf (z : JBLeviMetricOf E) : Prop :=
  let _ := z.fd
  z.D.torsion = 0
noncomputable abbrev JBLeviMetricMetricOf (z : JBLeviMetricOf E) : Prop :=
  let _ := z.fd
  JBMetricCompatTM z.D
noncomputable abbrev JBLeviMetricIffOf (z : JBLeviMetricOf E) : Prop :=
  let _ := z.fd
  z.D.IsLeviCivitaConnection ↔ JBMetricCompatTM z.D ∧ z.D.torsion = 0

end
section
open scoped Manifold
structure JBIntervalTangentOf where
  a : ℝ
  b : ℝ
  [h : Fact (a < b)]
  x : Set.Icc a b
  r : ℝ
noncomputable abbrev JBIntervalTangentValueOf (z : JBIntervalTangentOf) : ℝ :=
  let _ := z.h
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc z.a z.b → ℝ) z.x (z.r • oneTangentSpaceIcc z.x)
noncomputable abbrev JBIntervalTangentScalarOf (z : JBIntervalTangentOf) : ℝ :=
  z.r
noncomputable abbrev JBIntervalTangentOneOf (z : JBIntervalTangentOf) : Prop :=
  let _ := z.h
  (1 : TangentSpace (𝓡∂ 1) z.x) = oneTangentSpaceIcc z.x
noncomputable abbrev JBIntervalTangentIncludeOf (z : JBIntervalTangentOf) : Prop :=
  let _ := z.h
  mfderiv (𝓡∂ 1) 𝓘(ℝ) (Subtype.val : Set.Icc z.a z.b → ℝ) z.x (oneTangentSpaceIcc z.x) = 1
noncomputable abbrev JBIntervalTangentProjectOf (z : JBIntervalTangentOf) : Prop :=
  let _ := z.h
  mfderiv[Set.Icc z.a z.b] (Set.projIcc z.a z.b z.h.out.le) z.x.val 1 = 1

end
section
open scoped Manifold ContDiff
structure JBBundleTransitionsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  Z : VectorBundleCore ℝ E E I
  [r : Z.IsContMDiff 𝓘(ℝ, E) 1]
  P : VectorPrebundle ℝ E (fun _ : E => E)
  [s : P.IsContMDiff 𝓘(ℝ, E) 1]
  i : I
  j : I
  x : E
  v : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBundleTransitionsValueOf (z : JBBundleTransitionsOf E) : E :=
  z.Z.coordChange (z.Z.indexAt z.x) (z.Z.indexAt z.x) z.x z.v
noncomputable abbrev JBBundleTransitionsVectorOf (z : JBBundleTransitionsOf E) : E :=
  z.v
noncomputable abbrev JBBundleTransitionsCoreOf (z : JBBundleTransitionsOf E) : Prop :=
  let _ := z.r
  ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) 1 (z.Z.coordChange z.i z.j) (z.Z.baseSet z.i ∩ z.Z.baseSet z.j)
noncomputable abbrev JBBundleTransitionsPreOf (z : JBBundleTransitionsOf E) : Prop :=
  let _ := z.s
  let h := z.P.pretrivialization_mem_atlas z.x
  ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E) 1 (z.P.contMDiffCoordChange 1 𝓘(ℝ, E) h h) ((z.P.pretrivializationAt z.x).baseSet ∩ (z.P.pretrivializationAt z.x).baseSet)
noncomputable abbrev JBBundleTransitionsZeroOf (z : JBBundleTransitionsOf E) : Prop :=
  let _ := z.s
  let h := z.P.pretrivialization_mem_atlas z.x
  z.P.contMDiffCoordChange 1 𝓘(ℝ, E) h h z.x 0 = 0

end
section
open scoped Manifold ContDiff
structure JBLocalPushOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  X : ContMDiffSection 𝓘(ℝ, E) E 1 (TangentSpace 𝓘(ℝ, E) : E → Type)
  Y : ContMDiffSection 𝓘(ℝ, E) E 1 (TangentSpace 𝓘(ℝ, E) : E → Type)
  e : OpenPartialHomeomorph E E
  h : e.MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, E)
  x : E
  hx : x ∈ e.source
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBLocalPushValueOf (z : JBLocalPushOf E) : E :=
  ContMDiffSection.coeAddHom 𝓘(ℝ, E) E 1 (TangentSpace 𝓘(ℝ, E) : E → Type) z.X z.x
noncomputable abbrev JBLocalPushBaseOf (z : JBLocalPushOf E) : E :=
  z.X z.x
noncomputable abbrev JBLocalPushAddOf (z : JBLocalPushOf E) : Prop :=
  ContMDiffSection.coeAddHom 𝓘(ℝ, E) E 1 (TangentSpace 𝓘(ℝ, E) : E → Type) (z.X + z.Y) z.x = z.X z.x + z.Y z.x
noncomputable abbrev JBLocalPushPushOf (z : JBLocalPushOf E) : Prop :=
  (z.h.mfderiv z.hx).symm ((z.h.mfderiv z.hx) (z.X z.x)) = z.X z.x
noncomputable abbrev JBLocalPushLinearOf (z : JBLocalPushOf E) : Prop :=
  (z.h.mfderiv z.hx) (z.X z.x + z.Y z.x) = (z.h.mfderiv z.hx) (z.X z.x) + (z.h.mfderiv z.hx) (z.Y z.x)
noncomputable abbrev JBLocalPushDerivativeOf (z : JBLocalPushOf E) : Prop :=
  (z.h.mfderiv z.hx) (z.X z.x) = mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) z.e z.x (z.X z.x)

end
section
structure JBAtlasTransportOf (E : Type) [TopologicalSpace E] where
  M : Type
  c : ChartedSpaceCore E M
  e : PartialEquiv M E
  h : e ∈ c.atlas
  x : M
  hx : x ∈ e.source
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAtlasTransportValueOf (z : JBAtlasTransportOf E) : E :=
  let _ := z.c.toTopologicalSpace
  (z.c.openPartialHomeomorph z.e z.h) z.x
noncomputable abbrev JBAtlasTransportBaseOf (z : JBAtlasTransportOf E) : E :=
  z.e z.x
noncomputable abbrev JBAtlasTransportSourceOf (z : JBAtlasTransportOf E) : Prop :=
  let _ := z.c.toTopologicalSpace
  IsOpen z.e.source
noncomputable abbrev JBAtlasTransportTargetOf (z : JBAtlasTransportOf E) : Prop :=
  let _ := z.c.toTopologicalSpace
  IsOpen (z.c.openPartialHomeomorph z.e z.h).target
noncomputable abbrev JBAtlasTransportInverseOf (z : JBAtlasTransportOf E) : Prop :=
  let _ := z.c.toTopologicalSpace
  (z.c.openPartialHomeomorph z.e z.h).symm (z.e z.x) = z.x
noncomputable abbrev JBAtlasTransportContinuousOf (z : JBAtlasTransportOf E) : Prop :=
  let _ := z.c.toTopologicalSpace
  ContinuousOn z.e z.e.source

end
section
structure JBInvariantSheafOf (E : Type) [TopologicalSpace E] where
  M : Type
  [t : TopologicalSpace M]
  [c : ChartedSpace E M]
  G : StructureGroupoid E
  H : StructureGroupoid E
  P : (E → E) → Set E → E → Prop
  h : StructureGroupoid.LocalInvariantProp G H P
  U : TopologicalSpace.Opens (TopCat.of M)
  f : (h.sheaf M E).obj.obj (Opposite.op U)
  x : U
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBInvariantSheafValueOf (z : JBInvariantSheafOf E) : E :=
  let _ := z.t
  let _ := z.c
  z.f z.x
noncomputable abbrev JBInvariantSheafBaseOf (z : JBInvariantSheafOf E) : E :=
  let _ := z.t
  let _ := z.c
  z.f.1 z.x
noncomputable abbrev JBInvariantSheafSectionOf (z : JBInvariantSheafOf E) : Prop :=
  let _ := z.t
  let _ := z.c
  ChartedSpace.LiftProp z.P z.f.1
noncomputable abbrev JBInvariantSheafAtOf (z : JBInvariantSheafOf E) : Prop :=
  let _ := z.t
  let _ := z.c
  ChartedSpace.LiftPropAt z.P z.f.1 z.x
noncomputable abbrev JBInvariantSheafContinuousOf (z : JBInvariantSheafOf E) : Prop :=
  let _ := z.t
  let _ := z.c
  Continuous z.f.1

end
section
structure JBRootPairMetricOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  [fi : Fintype I]
  N : Type
  [ag : AddCommGroup N]
  [mo : Module ℝ N]
  P : RootPairing I ℝ E N
  x : P.rootSpan ℝ
  y : P.rootSpan ℝ
  i : I
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRootPairMetricValueOf (z : JBRootPairMetricOf E) : ℝ :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  (z.P.posRootForm ℝ).posForm z.x z.y
noncomputable abbrev JBRootPairMetricBaseOf (z : JBRootPairMetricOf E) : ℝ :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  z.P.RootFormIn ℝ z.x z.y
noncomputable abbrev JBRootPairMetricSymmetryOf (z : JBRootPairMetricOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  LinearMap.IsSymm (z.P.RootFormIn ℝ)
noncomputable abbrev JBRootPairMetricPositiveOf (z : JBRootPairMetricOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  0 < (z.P.posRootForm ℝ).rootLength z.i
noncomputable abbrev JBRootPairMetricPolarOf (z : JBRootPairMetricOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  ∀ x : z.P.corootSpan ℝ, z.P.CoPolarizationIn ℝ x = z.P.CoPolarization x
noncomputable abbrev JBRootPairMetricForgetOf (z : JBRootPairMetricOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  (z.P.posRootForm ℝ).toInvariantForm.form = z.P.RootForm

end
section
structure JBWeylRootActionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  N : Type
  [ag : AddCommGroup N]
  [mo : Module ℝ N]
  P : RootPairing I ℝ E N
  i : I
  g : P.weylGroup
  h : P.weylGroup.op
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWeylRootActionValueOf (z : JBWeylRootActionOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  z.P.weylGroupRootRep z.g (z.P.root z.i)
noncomputable abbrev JBWeylRootActionBaseOf (z : JBWeylRootActionOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  z.P.root (z.P.weylGroupToPerm z.g z.i)
noncomputable abbrev JBWeylRootActionReflectionOf (z : JBWeylRootActionOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  ∀ x : E, RootPairing.weylGroup.ofIdx z.P z.i • x = RootPairing.Equiv.reflection z.P z.i • x
noncomputable abbrev JBWeylRootActionRootOf (z : JBWeylRootActionOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  ∀ x : E, z.P.weylGroupRootRep z.g x = z.g • x
noncomputable abbrev JBWeylRootActionCorootOf (z : JBWeylRootActionOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  ∀ y : z.N, z.P.weylGroupCorootRep z.h y = z.h • y
noncomputable abbrev JBWeylRootActionZeroOf (z : JBWeylRootActionOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  z.P.weylGroupCorootRep z.h 0 = 0

end
section
structure JBWeylTransportOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  N : Type
  [ag : AddCommGroup N]
  [mo : Module ℝ N]
  P : RootPairing I ℝ E N
  i : I
  j : I
  e : Equiv.Perm I
  f : E ≃ₗ[ℝ] E
  g : N ≃ₗ[ℝ] N
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBWeylTransportValueOf (z : JBWeylTransportOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  (z.P.map z.e z.f z.g).root z.i
noncomputable abbrev JBWeylTransportImageOf (z : JBWeylTransportOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  z.f (z.P.root (z.e.symm z.i))
noncomputable abbrev JBWeylTransportCorootOf (z : JBWeylTransportOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  (z.P.map z.e z.f z.g).coroot z.i = z.g (z.P.coroot (z.e.symm z.i))
noncomputable abbrev JBWeylTransportDualityOf (z : JBWeylTransportOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  RootPairing.flipEquiv z.I ℝ E z.N z.P.flip = z.P
noncomputable abbrev JBWeylTransportFlipOf (z : JBWeylTransportOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  z.P.flip.coxeterWeight z.i z.j = z.P.coxeterWeight z.i z.j
noncomputable abbrev JBWeylTransportSymmetryOf (z : JBWeylTransportOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  z.P.coxeterWeight z.i z.j = z.P.coxeterWeight z.j z.i

end
section
structure JBRootDualityOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  [fi : Fintype I]
  N : Type
  [ag : AddCommGroup N]
  [mo : Module ℝ N]
  P : RootPairing I ℝ E N
  [rs : P.IsRootSystem]
  x : E
  y : E
  i : I
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRootDualityValueOf (z : JBRootDualityOf E) : ℝ :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  z.P.toInvariantForm.form z.x z.y
noncomputable abbrev JBRootDualityBaseOf (z : JBRootDualityOf E) : ℝ :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  z.P.RootForm z.x z.y
noncomputable abbrev JBRootDualityNonzeroOf (z : JBRootDualityOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  z.P.RootForm (z.P.root z.i) (z.P.root z.i) ≠ 0
noncomputable abbrev JBRootDualityForwardOf (z : JBRootDualityOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  z.P.PolarizationEquiv z.x = z.P.Polarization z.x
noncomputable abbrev JBRootDualityReverseOf (z : JBRootDualityOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  z.P.PolarizationEquiv.symm (z.P.PolarizationEquiv z.x) = z.x
noncomputable abbrev JBRootDualityCorootOf (z : JBRootDualityOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  z.P.coroot z.i = (2 / z.P.RootForm (z.P.root z.i) (z.P.root z.i)) • z.P.PolarizationEquiv (z.P.root z.i)

end
section RestrictedYonedaCounitRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRyCoErQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  t : CostructuredArrow yoneda A
  x : F.obj (op t)
abbrev JFRyCoErQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRyCoErQData C
open Classical in
noncomputable abbrev JFRyCoErQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRyCoErQInputOf C) : Prop := OverPresheafAux.counitBackward S.F S.t ((OverPresheafAux.counitAuxAux S.F S.t).hom S.x) = S.x
end RestrictedYonedaCounitRecovery
section YonedaCollectionUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoCoUnCQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : Cᵒᵖ ⥤ Type
  f : F ⟶ A
  X : C
abbrev JFYoCoUnCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoCoUnCQData C
open Classical in
noncomputable abbrev JFYoCoUnCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCoUnCQInputOf C) : Prop := (OverPresheafAux.unitAuxAux S.f).hom.app (op S.X) = (OverPresheafAux.unitAuxAuxAux S.f S.X).hom
end YonedaCollectionUnitComponents
section YonedaCollectionNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoCoFnNQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  G : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  η : F ⟶ G
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFYoCoFnNQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoCoFnNQData C
open Classical in
noncomputable abbrev JFYoCoFnNQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCoFnNQInputOf C) : Prop := let T := OverPresheafAux.yonedaCollectionFunctor S.A; (T.obj S.F).map S.f.op ≫ (T.map S.η).app (op S.X) = (T.map S.η).app (op S.Y) ≫ (T.obj S.G).map S.f.op
end YonedaCollectionNaturality
section YonedaCollectionCounitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoCoCoCQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
abbrev JFYoCoCoCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoCoCoCQData C
open Classical in
noncomputable abbrev JFYoCoCoCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoCoCoCQInputOf C) : Prop := (OverPresheafAux.counit S.A).hom.app S.F = (OverPresheafAux.counitAux S.F).inv
end YonedaCollectionCounitComponents
section OverArrowsInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOvArInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  s : CostructuredArrow yoneda A
  t : CostructuredArrow yoneda A
  f : t ⟶ s
abbrev JFOvArInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOvArInVQData C
open Classical in
noncomputable abbrev JFOvArInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOvArInVQInputOf C) : Prop := (OverPresheafAux.OverArrows.costructuredArrowIso S.s S.t).inv S.f = OverPresheafAux.OverArrows.yonedaArrow S.f.left S.f.w
end OverArrowsInverseValues
section DoubleYonedaComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDoYoCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  s : CostructuredArrow yoneda A
  t : CostructuredArrow yoneda A
abbrev JFDoYoCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDoYoCpVQData C
open Classical in
noncomputable abbrev JFDoYoCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDoYoCpVQInputOf C) : Prop := ((OverPresheafAux.toOverYonedaCompRestrictedYoneda S.A).hom.app S.s).app (op S.t) = (OverPresheafAux.OverArrows.costructuredArrowIso S.s S.t).hom
end DoubleYonedaComponents
section PointedGaloisColimitIdentity
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoGaCoIQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
abbrev JFPoGaCoIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoGaCoIQData C
open Classical in
noncomputable abbrev JFPoGaCoIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoGaCoIQInputOf C) : Prop := letI := S.p; letI := S.h; (PreGaloisCategory.PointedGaloisObject.isColimit S.F).desc (PreGaloisCategory.PointedGaloisObject.cocone S.F) = 𝟙 _
end PointedGaloisColimitIdentity
section GaloisFiberAutomorphismComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGaFiAuCQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  A : PreGaloisCategory.PointedGaloisObject F
abbrev JFGaFiAuCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGaFiAuCQData C
open Classical in
noncomputable abbrev JFGaFiAuCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGaFiAuCQInputOf C) : Prop := letI := S.p; letI := S.h; let i := (PreGaloisCategory.autIsoFibers S.F).app S.A; i.inv ≫ i.hom = 𝟙 _
end GaloisFiberAutomorphismComponents
section WhiskeredGaloisAutomorphismProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWhGaAuPQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ FintypeCat.{0}
  G : FintypeCat.{0} ⥤ FintypeCat.{0}
  h : G.FullyFaithful
  a : Aut F
  b : Aut F
abbrev JFWhGaAuPQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWhGaAuPQData C
open Classical in
noncomputable abbrev JFWhGaAuPQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWhGaAuPQInputOf C) : Prop := let e := PreGaloisCategory.autEquivAutWhiskerRight S.F S.h; e (S.a * S.b) = e S.a * e S.b
end WhiskeredGaloisAutomorphismProducts
section ChosenFiberProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChFiPrPQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : GaloisCategory C]
  X : C
  Y : C
abbrev JFChFiPrPQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChFiPrPQData C
open Classical in
noncomputable abbrev JFChFiPrPQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChFiPrPQInputOf C) : Prop := letI := S.p; PreservesLimit (pair S.X S.Y) (GaloisCategory.getFiberFunctor C)
end ChosenFiberProducts
section ProjectiveSelfAugmentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrSeAuIQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroObject C]
  [m : HasZeroMorphisms C]
  X : C
  [h : Projective X]
abbrev JFPrSeAuIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrSeAuIQData C
open Classical in
noncomputable abbrev JFPrSeAuIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSeAuIQInputOf C) : Prop := letI := S.z; letI := S.m; letI := S.h; (ProjectiveResolution.self S.X).π = 𝟙 _
end ProjectiveSelfAugmentations
section FundamentalGroupHomeomorphismProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuGpHoPQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  [h : PreGaloisCategory.FiberFunctor F]
  G : Type
  [g : Group G]
  [a : ∀ X, MulAction G (F.obj X)]
  [t : TopologicalSpace G]
  [u : IsTopologicalGroup G]
  [k : CompactSpace G]
  [j : PreGaloisCategory.IsFundamentalGroup F G]
  x : G
  y : G
abbrev JFFuGpHoPQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuGpHoPQData C
open Classical in
noncomputable abbrev JFFuGpHoPQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuGpHoPQInputOf C) : Prop := letI := S.p; letI := S.h; letI := S.g; letI := S.a; letI := S.t; letI := S.u; letI := S.k; letI := S.j; let e := PreGaloisCategory.toAutMulEquiv S.F S.G; PreGaloisCategory.toAutHomeo S.F S.G (S.x * S.y) = e S.x * e S.y
end FundamentalGroupHomeomorphismProducts
section LaxPseudoCompositionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxPsCoIQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Bicategory.{0, 0} D]
  F : LaxFunctor C D
  h : F.PseudoCore
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFLxPsCoIQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxPsCoIQData C
open Classical in
noncomputable abbrev JFLxPsCoIQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxPsCoIQInputOf C) : Prop := letI := S.d; ((Pseudofunctor.mkOfLax S.F S.h).mapComp S.f S.g).inv = S.F.mapComp S.f S.g
end LaxPseudoCompositionRecovery
section OplaxPseudoCompositionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOlPsCoHQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Bicategory.{0, 0} D]
  F : OplaxFunctor C D
  h : F.PseudoCore
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFOlPsCoHQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOlPsCoHQData C
open Classical in
noncomputable abbrev JFOlPsCoHQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOlPsCoHQInputOf C) : Prop := letI := S.d; ((Pseudofunctor.mkOfOplax S.F S.h).mapComp S.f S.g).hom = S.F.mapComp S.f S.g
end OplaxPseudoCompositionRecovery
section IdentityPseudofunctorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIdPsCpIQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFIdPsCpIQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFIdPsCpIQData C
open Classical in
noncomputable abbrev JFIdPsCpIQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFIdPsCpIQInputOf C) : Prop := ((Pseudofunctor.id C).mapComp S.f S.g).hom = 𝟙 (S.f ≫ S.g)
end IdentityPseudofunctorComparisons
section PseudofunctorGrothendieckProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsGrFoBQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete C) Cat.{0, 0}
  X : Pseudofunctor.Grothendieck F
  Y : Pseudofunctor.Grothendieck F
  f : X ⟶ Y
abbrev JFPsGrFoBQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsGrFoBQData C
open Classical in
noncomputable abbrev JFPsGrFoBQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsGrFoBQInputOf C) : Prop := (Pseudofunctor.Grothendieck.forget S.F).map S.f = S.f.base
end PseudofunctorGrothendieckProjections
section PseudofunctorHomSectionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsHoSeRQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0, 0}
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
  f : M ⟶ N
abbrev JFPsHoSeRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsHoSeRQData C
open Classical in
noncomputable abbrev JFPsHoSeRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsHoSeRQInputOf C) : Prop := let e := S.F.presheafHomObjHomEquiv (M := S.M) (N := S.N); e.symm (e S.f) = S.f
end PseudofunctorHomSectionRecovery
section RestrictedPseudofunctorConstraints
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRePsCpIQData (C : Type) [Leanify.Types.SmallBicategory C] where
  F : Pseudofunctor C Cat.{0, 0}
  P : F.ObjectProperty
  [h : P.IsClosedUnderMapObj]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFRePsCpIQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRePsCpIQData C
open Classical in
noncomputable abbrev JFRePsCpIQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRePsCpIQInputOf C) : Prop := letI := S.h; let i := S.P.mapComp S.f S.g; i.hom ≫ i.inv = 𝟙 _
end RestrictedPseudofunctorConstraints
section PseudofunctorFiberInvariance
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsFiInvQData (C : Type) [Leanify.Types.SmallBicategory C] where
  F : Pseudofunctor C Cat.{0, 0}
  P : F.ObjectProperty
  [h : Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms P]
  X : C
  M : F.obj X
  N : F.obj X
  i : M ≅ N
abbrev JFPsFiInvQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsFiInvQData C
open Classical in
noncomputable abbrev JFPsFiInvQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsFiInvQInputOf C) : Prop := Pseudofunctor.ObjectProperty.IsClosedUnderIsomorphisms S.P ∧ (S.P.prop S.X S.M ↔ S.P.prop S.X S.N)
end PseudofunctorFiberInvariance
section PseudofunctorStrictSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsStSqCQData (C : Type) [Leanify.Types.SmallBicategory C] where
  [h : Bicategory.Strict C]
  D : Type
  [d : Bicategory.{0,0} D]
  F : Pseudofunctor C D
  W : C
  X : C
  Y : C
  Z : C
  t : W ⟶ X
  l : W ⟶ Y
  r : X ⟶ Z
  b : Y ⟶ Z
  sq : CommSq t l r b
abbrev JFPsStSqCQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsStSqCQData C
open Classical in
noncomputable abbrev JFPsStSqCQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsStSqCQInputOf C) : Prop := letI := S.h; letI := S.d; let i := S.F.isoMapOfCommSq S.sq; i.hom ≫ i.inv = 𝟙 _
end PseudofunctorStrictSquares
section StrongModificationComponents
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
open scoped CategoryTheory.Pseudofunctor.StrongTrans
structure JFStMoCoIQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Bicategory.{0,0} D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  η : F ⟶ G
  θ : F ⟶ G
  e : ∀ a, η.app a ≅ θ.app a
  w : ∀ {a b} (f : a ⟶ b), F.map f ◁ (e b).hom ≫ (θ.naturality f).hom = (η.naturality f).hom ≫ (e a).hom ▷ G.map f
  X : C
abbrev JFStMoCoIQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFStMoCoIQData C
open Classical in
noncomputable abbrev JFStMoCoIQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFStMoCoIQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.isoMk (η := S.η) (θ := S.θ) S.e S.w).inv.as.app S.X = (S.e S.X).inv
end StrongModificationComponents
section DescentCoalgebraInverseComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeCoInCQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) (Bicategory.Adj Cat.{0,0})
  I : Type
  T : C
  X : I → C
  f : ∀ i, X i ⟶ T
  A : F.DescentDataAsCoalgebra f
  B : F.DescentDataAsCoalgebra f
  e : ∀ i, A.obj i ≅ B.obj i
  w : ∀ i j, A.hom i j ≫ (F.map (f i).op.toLoc).l.toFunctor.map ((F.map (f j).op.toLoc).r.toFunctor.map (e j).hom) = (e i).hom ≫ B.hom i j
  i : I
abbrev JFDeCoInCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeCoInCQData C
open Classical in
noncomputable abbrev JFDeCoInCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeCoInCQInputOf C) : Prop := (Pseudofunctor.DescentDataAsCoalgebra.isoMk (D₁ := S.A) (D₂ := S.B) S.e S.w).inv.hom S.i = (S.e S.i).inv
end DescentCoalgebraInverseComponents
section QuotientLiftComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuLiCoMQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  r : HomRel C
  h : ∀ (x y : C) (f g : x ⟶ y), r f g → F.map f = F.map g
  X : C
abbrev JFQuLiCoMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuLiCoMQData C
open Classical in
noncomputable abbrev JFQuLiCoMQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuLiCoMQInputOf C) : Prop := letI := S.d; (CategoryTheory.Quotient.lift.isLift S.r S.F S.h).hom.app S.X = 𝟙 (S.F.obj S.X)
end QuotientLiftComparisons
section ShiftedQuotientLiftComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShQuLiCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  r : HomRel C
  h : ∀ (x y : C) (f g : x ⟶ y), r f g → F.map f = F.map g
  A : Type
  [a : AddMonoid A]
  [b : HasShift C A]
  [c : HasShift D A]
  [i : r.IsCompatibleWithShift A]
  [j : F.CommShift A]
  t : A
  X : C
abbrev JFShQuLiCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShQuLiCQData C
open Classical in
noncomputable abbrev JFShQuLiCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShQuLiCQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; letI := S.c; letI := S.i; letI := S.j; (CategoryTheory.Quotient.LiftCommShift.iso S.F S.r S.h S.t).hom.app ((CategoryTheory.Quotient.functor S.r).obj S.X) = (CategoryTheory.Quotient.lift S.r S.F S.h).map (((CategoryTheory.Quotient.functor S.r).commShiftIso S.t).inv.app S.X) ≫ (S.F.commShiftIso S.t).hom.app S.X
end ShiftedQuotientLiftComparisons
section RegularFrobeniusFactorisations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReFrFaCQData (C : Type) [Leanify.Types.SmallCategory C] where
  [r : Regular C]
  X : C
  Y : C
  f : X ⟶ Y
  A : Subobject X
  B : Subobject Y
abbrev JFReFrFaCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReFrFaCQData C
open Classical in
noncomputable abbrev JFReFrFaCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReFrFaCQInputOf C) : Prop := letI := S.r; let m := Regular.frobeniusStrongEpiMonoFactorisation S.f S.A S.B; m.e ≫ m.m = (S.A ⊓ (Subobject.pullback S.f).obj S.B).arrow ≫ S.f
end RegularFrobeniusFactorisations
section BiproductSumRightUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiSuRuIQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  [b : HasBinaryBiproducts C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFBiSuRuIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiSuRuIQData C
open Classical in
noncomputable abbrev JFBiSuRuIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiSuRuIQInputOf C) : Prop := letI := S.z; letI := S.b; SemiadditiveOfBinaryBiproducts.rightAdd S.X S.Y S.f 0 = S.f
end BiproductSumRightUnits
section SieveFamilyFactorisations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiFaFaCQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : C
  Y : I → C
  f : ∀ i, Y i ⟶ X
  W : C
  g : W ⟶ X
  h : Sieve.ofArrows Y f g
abbrev JFSiFaFaCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiFaFaCQData C
open Classical in
noncomputable abbrev JFSiFaFaCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiFaFaCQInputOf C) : Prop := Sieve.ofArrows.h S.h ≫ S.f (Sieve.ofArrows.i S.h) = S.g
end SieveFamilyFactorisations
section SieveFamilyGeneration
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiFaGeIQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  X : C
  Y : I → C
  f : ∀ i, Y i ⟶ X
abbrev JFSiFaGeIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiFaGeIQData C
open Classical in
noncomputable abbrev JFSiFaGeIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiFaGeIQInputOf C) : Prop := Sieve.generate (Presieve.ofArrows S.Y S.f) = Sieve.generateFamily S.Y S.f
end SieveFamilyGeneration
section SheafifiedCoconeNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCoNaIQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasWeakSheafify J D]
  K : Type
  [k : Leanify.Types.SmallCategory K]
  F : K ⥤ Sheaf J D
  E : Cocone (F ⋙ sheafToPresheaf J D)
  X : K
  Y : K
  f : X ⟶ Y
abbrev JFShCoNaIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCoNaIQData C
open Classical in
noncomputable abbrev JFShCoNaIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCoNaIQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.k; let c := Sheaf.sheafifyCocone (F := S.F) S.E; S.F.map S.f ≫ c.ι.app S.Y = c.ι.app S.X
end SheafifiedCoconeNaturality
section FreeYonedaSheafRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrYoShRQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasWeakSheafify J D]
  [c : HasCoproducts.{0} D]
  X : C
  M : D
  F : Sheaf J D
  f : Sheaf.freeYoneda J X M ⟶ F
abbrev JFFrYoShRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrYoShRQData C
open Classical in
noncomputable abbrev JFFrYoShRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrYoShRQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.c; let e := Sheaf.freeYonedaHomEquiv (X := S.X) (M := S.M) (F := S.F); e.symm (e S.f) = S.f
end FreeYonedaSheafRecovery
section GlobalSectionConeLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeCoLQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasWeakSheafify J D]
  [g : HasGlobalSectionsFunctor J D]
  F : Sheaf J D
  E : Cone F.obj
  X : C
abbrev JFGlSeCoLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeCoLQData C
open Classical in
noncomputable abbrev JFGlSeCoLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeCoLQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.g; S.F.isLimitConeΓ.lift S.E ≫ S.F.coneΓ.π.app (op S.X) = S.E.π.app (op S.X)
end GlobalSectionConeLiftValues
section DegreeZeroSheafCohomologySums
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeZeShCQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [p : HasSheafify J AddCommGrpCat.{0}]
  [q : HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  F : Sheaf J AddCommGrpCat.{0}
  T : C
  t : IsTerminal T
  x : Sheaf.H F 0
  y : Sheaf.H F 0
abbrev JFDeZeShCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeZeShCQData C
open Classical in
noncomputable abbrev JFDeZeShCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeZeShCQInputOf C) : Prop := letI := S.p; letI := S.q; let e := Sheaf.H.equiv₀ S.F S.t; e (S.x + S.y) = e S.x + e S.y
end DegreeZeroSheafCohomologySums
section SheafLongSequenceIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShLoSeIQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [p : HasSheafify J AddCommGrpCat.{0}]
  [q : HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  S : ShortComplex (Sheaf J AddCommGrpCat.{0})
  h : S.ShortExact
  n : ℕ
abbrev JFShLoSeIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShLoSeIQData C
open Classical in
noncomputable abbrev JFShLoSeIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLoSeIQInputOf C) : Prop := letI := S.p; letI := S.q; Sheaf.H.longSequenceHom S.n (S.n + 1) S.h S.h (𝟙 S.S) rfl = 𝟙 _
end SheafLongSequenceIdentities
section StructuredArrowUniversalFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStArUnFQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  A : StructuredArrow X F
  h : A.IsUniversal
  B : StructuredArrow X F
abbrev JFStArUnFQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStArUnFQData C
open Classical in
noncomputable abbrev JFStArUnFQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArUnFQInputOf C) : Prop := letI := S.d; S.A.hom ≫ S.F.map (S.h.desc S.B) = S.B.hom
end StructuredArrowUniversalFactors
section StructuredArrowEtaComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStArEtCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  A : StructuredArrow X F
abbrev JFStArEtCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStArEtCQData C
open Classical in
noncomputable abbrev JFStArEtCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArEtCQInputOf C) : Prop := letI := S.d; (StructuredArrow.eta S.A).hom.right = 𝟙 S.A.right
end StructuredArrowEtaComponents
section SubgroupoidProjectionArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuGrPrAQData (C : Type) [Leanify.Types.SmallGroupoid C] where
  G : Subgroupoid C
  X : G.objs
  Y : G.objs
  f : X ⟶ Y
abbrev JFSuGrPrAQInputOf (C : Type) [Leanify.Types.SmallGroupoid C] := JFSuGrPrAQData C
open Classical in
noncomputable abbrev JFSuGrPrAQLawOf {C : Type} [Leanify.Types.SmallGroupoid C] (S : JFSuGrPrAQInputOf C) : Prop := S.G.hom.map S.f = S.f.val
end SubgroupoidProjectionArrows
section SubobjectImageComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuImCoFQData (C : Type) [Leanify.Types.SmallCategory C] where
  [i : HasImages C]
  X : C
  Y : C
  f : X ⟶ Y
  A : Subobject X
abbrev JFSuImCoFQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuImCoFQData C
open Classical in
noncomputable abbrev JFSuImCoFQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuImCoFQInputOf C) : Prop := letI := S.i; let m := (Subobject.imageFactorisation S.f S.A).F; m.e ≫ m.m = S.A.arrow ≫ S.f
end SubobjectImageComposites
section ThinSkeletonBifunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkBiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D ⥤ E
  X : C
  Y : D
abbrev JFThSkBiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkBiVQData C
open Classical in
noncomputable abbrev JFThSkBiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkBiVQInputOf C) : Prop := letI := S.d; letI := S.e; (ThinSkeleton.map₂Functor S.F (ThinSkeleton.mk S.X)).obj (ThinSkeleton.mk S.Y) = ThinSkeleton.mk ((S.F.obj S.X).obj S.Y)
end ThinSkeletonBifunctorValues
section SumNaturalIsoLeftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuNaIsLQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⊕ D ⥤ E
  G : C ⊕ D ⥤ E
  a : CategoryTheory.Sum.inl_ C D ⋙ F ≅ CategoryTheory.Sum.inl_ C D ⋙ G
  b : CategoryTheory.Sum.inr_ C D ⋙ F ≅ CategoryTheory.Sum.inr_ C D ⋙ G
  X : C
abbrev JFSuNaIsLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuNaIsLQData C
open Classical in
noncomputable abbrev JFSuNaIsLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuNaIsLQInputOf C) : Prop := letI := S.d; letI := S.e; (CategoryTheory.Sum.natIsoOfWhiskerLeftInlInr S.a S.b).hom.app (.inl S.X) = S.a.hom.app S.X
end SumNaturalIsoLeftValues
section SpanIsomorphismInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpIsInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  L : MorphismProperty C
  R : MorphismProperty C
  X : C
  Y : C
  A : CategoryTheory.Span L R X Y
  B : CategoryTheory.Span L R X Y
  e : A.apex ≅ B.apex
  l : e.hom ≫ B.l = A.l
  r : e.hom ≫ B.r = A.r
abbrev JFSpIsInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpIsInVQData C
open Classical in
noncomputable abbrev JFSpIsInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpIsInVQInputOf C) : Prop := (CategoryTheory.Span.mkIso (S := S.A) (S' := S.B) S.e S.l S.r).inv.hom = S.e.inv
end SpanIsomorphismInverseValues
section WithInitialLiftCoconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdInLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  M : ∀ X, Z ⟶ F.obj X
  h : ∀ X Y (f : X ⟶ Y), M X ≫ F.map f = M Y
  X : C
abbrev JFAdInLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdInLiVQData C
open Classical in
noncomputable abbrev JFAdInLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdInLiVQInputOf C) : Prop := letI := S.d; let a := WithInitial.inclLift S.F S.M S.h; let b := WithInitial.liftStar S.F S.M S.h; let T := WithInitial.lift S.F S.M S.h; b.inv ≫ T.map (WithInitial.homTo S.X) ≫ a.hom.app S.X = S.M S.X
end WithInitialLiftCoconeValues
section WithInitialIdentityConstraint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdInIdCQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFAdInIdCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdInIdCQData C
open Classical in
noncomputable abbrev JFAdInIdCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdInIdCQInputOf C) : Prop := ((WithInitial.pseudofunctor.mapId (Cat.of C)).hom.toNatTrans.app (WithInitial.of S.X)) = (WithInitial.mapId C).hom.app (WithInitial.of S.X)
end WithInitialIdentityConstraint
section WithInitialCompositionConstraint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdInCoCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : D ⥤ E
  X : C
abbrev JFAdInCoCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdInCoCQData C
open Classical in
noncomputable abbrev JFAdInCoCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdInCoCQInputOf C) : Prop := letI := S.d; letI := S.e; ((WithInitial.pseudofunctor.mapComp S.F.toCatHom S.G.toCatHom).hom.toNatTrans.app (WithInitial.of S.X)) = (WithInitial.mapComp S.F S.G).hom.app (WithInitial.of S.X)
end WithInitialCompositionConstraint
section WithTerminalLiftCoconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdTeLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Z : D
  M : ∀ X, F.obj X ⟶ Z
  h : ∀ X Y (f : X ⟶ Y), F.map f ≫ M Y = M X
  X : C
abbrev JFAdTeLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdTeLiVQData C
open Classical in
noncomputable abbrev JFAdTeLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdTeLiVQInputOf C) : Prop := letI := S.d; let a := WithTerminal.inclLift S.F S.M S.h; let b := WithTerminal.liftStar S.F S.M S.h; let T := WithTerminal.lift S.F S.M S.h; a.inv.app S.X ≫ T.map (WithTerminal.homFrom S.X) ≫ b.hom = S.M S.X
end WithTerminalLiftCoconeValues
section WithTerminalIdentityConstraint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdTeIdCQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFAdTeIdCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdTeIdCQData C
open Classical in
noncomputable abbrev JFAdTeIdCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdTeIdCQInputOf C) : Prop := ((WithTerminal.pseudofunctor.mapId (Cat.of C)).hom.toNatTrans.app (WithTerminal.of S.X)) = (WithTerminal.mapId C).hom.app (WithTerminal.of S.X)
end WithTerminalIdentityConstraint
section WithTerminalCompositionConstraint
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdTeCoCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : D ⥤ E
  X : C
abbrev JFAdTeCoCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdTeCoCQData C
open Classical in
noncomputable abbrev JFAdTeCoCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdTeCoCQInputOf C) : Prop := letI := S.d; letI := S.e; ((WithTerminal.pseudofunctor.mapComp S.F.toCatHom S.G.toCatHom).hom.toNatTrans.app (WithTerminal.of S.X)) = (WithTerminal.mapComp S.F S.G).hom.app (WithTerminal.of S.X)
end WithTerminalCompositionConstraint
section SquareWhiskerTopComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqWhTopCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  X : C
  T' : C ⥤ D
  f : T' ⟶ T
abbrev JFSqWhTopCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqWhTopCQData C
open Classical in
noncomputable abbrev JFSqWhTopCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqWhTopCQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; (S.w.whiskerTop S.f).natTrans.app S.X = S.R.map (S.f.app S.X) ≫ S.w.natTrans.app S.X
end SquareWhiskerTopComponents
section SquareWhiskerBottomComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqWhBottomCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  X : C
  B' : E ⥤ A
  f : B ⟶ B'
abbrev JFSqWhBottomCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqWhBottomCQData C
open Classical in
noncomputable abbrev JFSqWhBottomCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqWhBottomCQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; (S.w.whiskerBottom S.f).natTrans.app S.X = S.w.natTrans.app S.X ≫ S.f.app (S.L.obj S.X)
end SquareWhiskerBottomComponents
section OctahedralTriangleComposites
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFOcTrCoMQConeOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFHShConeOf C) : Prop := S.o.triangleMorphism₁.hom₃ ≫ S.o.triangleMorphism₂.hom₃ = 0
open Classical in
noncomputable abbrev JFOcTrCoMQFibreOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFHShFibreOf C) : Prop := S.o.triangleMorphism₁.hom₁ ≫ S.o.triangleMorphism₂.hom₁ = 0
end OctahedralTriangleComposites
section SpectralTriangleMiddleMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpTrMiMQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [a : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [t : Pretriangulated C]
  I : Type
  [i : Leanify.Types.SmallCategory I]
  T : Triangulated.SpectralObject C I
  X : I
  Y : I
  Z : I
  X' : I
  Y' : I
  Z' : I
  f : X ⟶ Y
  g : Y ⟶ Z
  f' : X' ⟶ Y'
  g' : Y' ⟶ Z'
  φ : ComposableArrows.mk₂ f g ⟶ ComposableArrows.mk₂ f' g'
abbrev JFSpTrMiMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpTrMiMQData C
open Classical in
noncomputable abbrev JFSpTrMiMQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpTrMiMQInputOf C) : Prop := letI := S.p; letI := S.z; letI := S.s; letI := S.a; letI := S.t; letI := S.i; (S.T.mapTriangle S.φ).hom₂ = S.T.ω₁.map ((ComposableArrows.functorArrows S.I 0 2 2).map S.φ)
end SpectralTriangleMiddleMaps
section ExtendedTruncationGEToGEGE
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExTrGEToGEGEQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [ad : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [t : Pretriangulated C]
  [k : IsTriangulated C]
  T : Triangulated.TStructure C
  a : EInt
  b : EInt
  h : a ≤ b
abbrev JFExTrGEToGEGEQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExTrGEToGEGEQData C
open Classical in
noncomputable abbrev JFExTrGEToGEGEQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExTrGEToGEGEQInputOf C) : Prop := letI := S.p; letI := S.z; letI := S.s; letI := S.ad; letI := S.t; letI := S.k; IsIso (S.T.eTruncGEToGEGE S.a S.b)
end ExtendedTruncationGEToGEGE
section ExtendedTruncationLTLTToLT
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExTrLTLTToLTQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [z : HasZeroObject C]
  [s : HasShift C ℤ]
  [ad : ∀ n : ℤ, (shiftFunctor C n).Additive]
  [t : Pretriangulated C]
  [k : IsTriangulated C]
  T : Triangulated.TStructure C
  a : EInt
  b : EInt
  h : b ≤ a
abbrev JFExTrLTLTToLTQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExTrLTLTToLTQData C
open Classical in
noncomputable abbrev JFExTrLTLTToLTQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExTrLTLTToLTQInputOf C) : Prop := letI := S.p; letI := S.z; letI := S.s; letI := S.ad; letI := S.t; letI := S.k; IsIso (S.T.eTruncLTLTToLT S.a S.b)
end ExtendedTruncationLTLTToLT
section KernelOpComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKeOpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFKeOpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKeOpCoVQData C
open Classical in
noncomputable abbrev JFKeOpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKeOpCoVQInputOf C) : Prop := letI := S.a; (kernelOpOp S.f).hom = (kernelOpUnop S.f).op.inv
end KernelOpComparisonValues
section KernelUnopComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFKeUnCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
abbrev JFKeUnCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFKeUnCoVQData C
open Classical in
noncomputable abbrev JFKeUnCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFKeUnCoVQInputOf C) : Prop := letI := S.a; (kernelUnopUnop S.f).hom = (kernelUnopOp S.f).unop.inv
end KernelUnopComparisonValues
section CokernelUnopComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoUnCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : Cᵒᵖ
  Y : Cᵒᵖ
  f : X ⟶ Y
abbrev JFCoUnCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoUnCoVQData C
open Classical in
noncomputable abbrev JFCoUnCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoUnCoVQInputOf C) : Prop := letI := S.a; (cokernelUnopOp S.f).hom = (kernelOpUnop S.f.unop).op.hom
end CokernelUnopComparisonValues
section CokernelOpComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoOpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFCoOpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoOpCoVQData C
open Classical in
noncomputable abbrev JFCoOpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoOpCoVQInputOf C) : Prop := letI := S.a; (cokernelOpUnop S.f).hom = (kernelUnopOp S.f.op).unop.hom
end CokernelOpComparisonValues
section InverseIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInIsReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  [h : IsIso f]
abbrev JFInIsReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInIsReVQData C
open Classical in
noncomputable abbrev JFInIsReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInIsReVQInputOf C) : Prop := letI := S.h; (asIso' S.f).inv = S.f
end InverseIsomorphismValues
section ProductFunctorCounitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFnCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : C
  F : C ⥤ D × E
abbrev JFPrFnCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFnCoVQData C
open Classical in
noncomputable abbrev JFPrFnCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFnCoVQInputOf C) : Prop := letI := S.d; letI := S.e; ((functorProdFunctorEquivCounitIso C S.D S.E).hom.app S.F).app S.X = (CategoryTheory.prod.etaIso (S.F.obj S.X)).hom
end ProductFunctorCounitComponents
section ProductFunctorUnitComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFnUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : C
  F : C ⥤ D
  G : C ⥤ E
abbrev JFPrFnUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFnUnVQData C
open Classical in
noncomputable abbrev JFPrFnUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFnUnVQInputOf C) : Prop := letI := S.d; letI := S.e; ((functorProdFunctorEquivUnitIso C S.D S.E).hom.app (S.F, S.G)).1.app S.X = 𝟙 (S.F.obj S.X)
end ProductFunctorUnitComponents
section ConstantPresheafCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPrCtVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Cᵒᵖ ⥤ D
  T : C
  t : IsTerminal T
  X : C
abbrev JFCoPrCtVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPrCtVQData C
open Classical in
noncomputable abbrev JFCoPrCtVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPrCtVQInputOf C) : Prop := letI := S.d; ((constantPresheafAdj S.D S.t).counit.app S.F).app (op S.X) = S.F.map (S.t.from S.X).op
end ConstantPresheafCounitValues
section ConstantSheafCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoShCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  U : D ⥤ E
  [p : HasWeakSheafify J D]
  [q : HasWeakSheafify J E]
  [u : J.PreservesSheafification U]
  [v : J.HasSheafCompose U]
  X : D
abbrev JFCoShCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoShCpVQData C
open Classical in
noncomputable abbrev JFCoShCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoShCpVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.p; letI := S.q; letI := S.u; letI := S.v; let i := (constantCommuteCompose S.J S.U).app S.X; i.hom ≫ i.inv = 𝟙 _
end ConstantSheafCompositionValues
section AbelianCompositeKernelExactness
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbCoKeEQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFAbCoKeEQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbCoKeEQData C
open Classical in
noncomputable abbrev JFAbCoKeEQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbCoKeEQInputOf C) : Prop := letI := S.a; (kernelCokernelCompSequence S.f S.g).Exact
end AbelianCompositeKernelExactness
section WideInductionUnderlyingArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiInUnAQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  F : I → C
  P : MorphismProperty C
  [p : P.IsMultiplicative]
  X : InducedWideCategory C F P
  Y : InducedWideCategory C F P
  f : X ⟶ Y
abbrev JFWiInUnAQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiInUnAQData C
open Classical in
noncomputable abbrev JFWiInUnAQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiInUnAQInputOf C) : Prop := letI := S.p; (wideInducedFunctor S.F S.P).map S.f = S.f.1
end WideInductionUnderlyingArrows
section LiftedYonedaMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiYoMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLiYoMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiYoMaVQData C
open Classical in
noncomputable abbrev JFLiYoMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiYoMaVQInputOf C) : Prop := letI := S.d; (uliftYonedaMap.{0} S.F S.Y).app (op S.X) (ULift.up S.f) = ULift.up (S.F.map S.f)
end LiftedYonedaMapValues
section CartesianComonoidComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaCoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  A : Comon C
abbrev JFCaCoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaCoCoVQData C
open Classical in
noncomputable abbrev JFCaCoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaCoCoVQInputOf C) : Prop := letI := S.c; (isoCartesianComon S.A).hom.hom = 𝟙 S.A.X
end CartesianComonoidComparisonValues
section EnrichedOppositeForgetRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnOpFoRQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [e : EnrichedCategory C D]
  X : ForgetEnrichment C Dᵒᵖ
  Y : ForgetEnrichment C Dᵒᵖ
  f : X ⟶ Y
abbrev JFEnOpFoRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnOpFoRQData C
open Classical in
noncomputable abbrev JFEnOpFoRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnOpFoRQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.e; (forgetEnrichmentOppositeEquivalence.inverse C S.D).map ((forgetEnrichmentOppositeEquivalence.functor C S.D).map S.f) = S.f
end EnrichedOppositeForgetRecovery
section EnrichedCoyonedaArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnCyArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [e : EnrichedOrdinaryCategory C D]
  X : D
  Y : D
  Z : D
  f : Y ⟶ Z
abbrev JFEnCyArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnCyArVQData C
open Classical in
noncomputable abbrev JFEnCyArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnCyArVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; (eCoyoneda C S.X).map S.f = eHomWhiskerLeft C S.X S.f
end EnrichedCoyonedaArrowValues
section EnrichedTransformationRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnTrReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  D : Type
  [d : EnrichedCategory C D]
  E : Type
  [e : EnrichedCategory C E]
  F : EnrichedFunctor C D E
  G : EnrichedFunctor C D E
  X : C
  Y : C
  f : X ⟶ Y
  σ : (enrichedNatTransYoneda F G).obj (op Y)
  A : D
abbrev JFEnTrReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnTrReVQData C
open Classical in
noncomputable abbrev JFEnTrReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnTrReVQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.d; letI := S.e; ((enrichedNatTransYoneda S.F S.G).map S.f.op S.σ).app S.A = S.f ≫ S.σ.app S.A
end EnrichedTransformationRestrictions
section SheafYonedaComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShYoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  X : Sheaf J D
  Y : Sheaf J D
abbrev JFShYoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShYoCoVQData C
open Classical in
noncomputable abbrev JFShYoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYoCoVQInputOf C) : Prop := letI := S.d; (sheafToPresheafCompYonedaCompWhiskeringLeftSheafToPresheaf.app S.X).app (op S.Y) = Sheaf.homEquiv.symm.toIso
end SheafYonedaComparisonValues
section SieveClosureTopologyRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiClToRQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
abbrev JFSiClToRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiClToRQData C
open Classical in
noncomputable abbrev JFSiClToRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiClToRQInputOf C) : Prop := topologyOfClosureOperator S.J.closureOperator (fun _ _ => S.J.pullback_close) = S.J
end SieveClosureTopologyRecovery
section WideSubcategoryArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWiSuArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  [p : P.IsMultiplicative]
  X : WideSubcategory P
  Y : WideSubcategory P
  f : X ⟶ Y
abbrev JFWiSuArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWiSuArVQData C
open Classical in
noncomputable abbrev JFWiSuArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWiSuArVQInputOf C) : Prop := letI := S.p; (wideSubcategoryInclusion S.P).map S.f = S.f.1
end WideSubcategoryArrowValues
section DownwardSquarePrecompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDoSqPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ A
  B : E ⥤ A
  w : TwoSquare T L R B
  X : D
  Y : E
  g : R.obj X ⟶ B.obj Y
  Z : D
  f : Z ⟶ X
  P : w.CostructuredArrowDownwards g
abbrev JFDoSqPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDoSqPrVQData C
open Classical in
noncomputable abbrev JFDoSqPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDoSqPrVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; ((S.w.costructuredArrowDownwardsPrecomp S.g (S.R.map S.f ≫ S.g) S.f rfl).obj S.P).left.hom = S.f ≫ S.P.left.hom
end DownwardSquarePrecompositionValues
section SetEndomorphismProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeEnPrMQInputOf where
  X : Type
  f : Function.End X
  g : Function.End X
open Classical in
noncomputable abbrev JFSeEnPrMQLawOf (S : JFSeEnPrMQInputOf) : Prop := let e := TypeCat.endEquiv S.X; e (S.f * S.g) = e S.f * e S.g
end SetEndomorphismProducts
section FiniteActionQuotientProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiAcQuPQInputOf where
  G : Type
  [g : Group G]
  H : Subgroup G
  N : Subgroup G
  [n : Fintype (G ⧸ N)]
  [h : Fintype (G ⧸ H)]
  w : N ≤ H
  x : G
open Classical in
noncomputable abbrev JFFiAcQuPQLawOf (S : JFFiAcQuPQInputOf) : Prop := letI := S.g; letI := S.n; letI := S.h; (Action.FintypeCat.quotientToQuotientOfLE S.H S.N S.w).hom ⟦S.x⟧ = ⟦S.x⟧
end FiniteActionQuotientProjections
section FiniteActionQuotientEndomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiAcQuEQInputOf where
  G : Type
  [g : Group G]
  H : Subgroup G
  N : Subgroup G
  [n : Fintype (G ⧸ N)]
  [k : N.Normal]
  x : H
open Classical in
noncomputable abbrev JFFiAcQuEQLawOf (S : JFFiAcQuEQInputOf) : Prop := letI := S.g; letI := S.n; letI := S.k; Action.FintypeCat.quotientToEndHom S.H S.N ⟦S.x⟧ = Action.FintypeCat.toEndHom S.N S.x.val
end FiniteActionQuotientEndomorphisms
section RestrictionActionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReAcUnIQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  X : Action C G
abbrev JFReAcUnIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReAcUnIQData C
open Classical in
noncomputable abbrev JFReAcUnIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReAcUnIQInputOf C) : Prop := letI := S.g; ((Action.resId (G := S.G) C).hom.app S.X).hom = 𝟙 S.X.V
end RestrictionActionUnits
section RestrictionActionProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReAcPrIQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  H : Type
  [h : Monoid H]
  K : Type
  [k : Monoid K]
  f : G →* H
  l : H →* K
  X : Action C K
abbrev JFReAcPrIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReAcPrIQData C
open Classical in
noncomputable abbrev JFReAcPrIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReAcPrIQInputOf C) : Prop := letI := S.g; letI := S.h; letI := S.k; ((Action.resComp C S.f S.l).hom.app S.X).hom = 𝟙 S.X.V
end RestrictionActionProducts
section RestrictionActionEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReAcEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  H : Type
  [h : Monoid H]
  e : G ≃* H
  X : Action C H
  x : G
abbrev JFReAcEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReAcEqVQData C
open Classical in
noncomputable abbrev JFReAcEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReAcEqVQInputOf C) : Prop := letI := S.g; letI := S.h; ((Action.resEquiv C S.e).functor.obj S.X).ρ S.x = S.X.ρ (S.e S.x)
end RestrictionActionEquivalenceValues
section GroupActionAutomorphismInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrAcAuIQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Group G]
  X : Action C G
  x : G
abbrev JFGrAcAuIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrAcAuIQData C
open Classical in
noncomputable abbrev JFGrAcAuIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrAcAuIQInputOf C) : Prop := letI := S.g; (S.X.ρAut S.x).inv = S.X.ρ (S.x⁻¹)
end GroupActionAutomorphismInverses
section ActionFunctorCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcFnCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  X : Action C G
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  H : D ⥤ E
abbrev JFAcFnCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcFnCoVQData C
open Classical in
noncomputable abbrev JFAcFnCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcFnCoVQInputOf C) : Prop := letI := S.g; letI := S.d; letI := S.e; ((Functor.mapActionComp S.G S.F S.H).hom.app S.X).hom = 𝟙 (S.H.obj (S.F.obj S.X.V))
end ActionFunctorCompositionValues
section ActionFunctorCongruenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcFnCgVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  X : Action C G
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  H : C ⥤ D
  e : F ≅ H
abbrev JFAcFnCgVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcFnCgVQData C
open Classical in
noncomputable abbrev JFAcFnCgVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcFnCgVQInputOf C) : Prop := letI := S.g; letI := S.d; ((Functor.mapActionCongr S.G S.e).hom.app S.X).hom = S.e.hom.app S.X.V
end ActionFunctorCongruenceValues
section MapActionUnderlyingUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaAcUnDrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  X : Action C G
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : C ≌ D
abbrev JFMaAcUnDrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaAcUnDrVQData C
open Classical in
noncomputable abbrev JFMaAcUnDrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaAcUnDrVQInputOf C) : Prop := letI := S.g; letI := S.d; ((Equivalence.mapAction S.G S.E).unitIso.hom.app S.X).hom = S.E.unitIso.hom.app S.X.V
end MapActionUnderlyingUnitValues
section GroupoidActionUncurryingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrAcUnCuVQInputOf where
  G : Type
  [g : Group G]
  X : Type
  [a : MulAction G X]
  H : Type
  [k : Group H]
  F : ActionCategory G X ⥤ SingleObj H
  x : X
  u : G
open Classical in
noncomputable abbrev JFGrAcUnCuVQLawOf (S : JFGrAcUnCuVQInputOf) : Prop := letI := S.g; letI := S.a; letI := S.k; let f := ActionCategory.homOfPair S.x S.u; (ActionCategory.uncurry (ActionCategory.curry S.F) (fun _ => rfl)).map f = S.F.map f
end GroupoidActionUncurryingValues
section ActionStabilizerProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcStPrVQInputOf where
  G : Type
  [g : Monoid G]
  X : Type
  [a : MulAction G X]
  x : X
  u : MulAction.stabilizerSubmonoid G x
open Classical in
noncomputable abbrev JFAcStPrVQLawOf (S : JFAcStPrVQInputOf) : Prop := letI := S.g; letI := S.a; (ActionCategory.π S.G S.X).map (ActionCategory.stabilizerIsoEnd S.G S.x S.u) = (S.u.val : S.G)
end ActionStabilizerProjectionValues
section SubgroupEndomorphismProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuEnPrVQInputOf where
  G : Type
  [g : Group G]
  H : Subgroup G
  a : CategoryTheory.End (ActionCategory.objEquiv G (G ⧸ H) ↑(1 : G))
  b : CategoryTheory.End (ActionCategory.objEquiv G (G ⧸ H) ↑(1 : G))
open Classical in
noncomputable abbrev JFSuEnPrVQLawOf (S : JFSuEnPrVQInputOf) : Prop := letI := S.g; let e := ActionCategory.endMulEquivSubgroup S.H; e (S.a * S.b) = e S.a * e S.b
end SubgroupEndomorphismProducts
section FiberLiftInducedFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiLiInFQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : D ⥤ C
  [h : HasFibers.{0,0,0,0,0,0} p]
  X : C
  Y : C
  f : X ⟶ Y
  A : D
  B : HasFibers.Fib p X
  B' : HasFibers.Fib p X
  ψ : (HasFibers.ι (p := p) X).obj B' ⟶ A
  [k : Functor.IsCartesian p f ψ]
  φ : (HasFibers.ι (p := p) X).obj B ⟶ A
  [l : Functor.IsHomLift p f φ]
abbrev JFFiLiInFQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiLiInFQData C
open Classical in
noncomputable abbrev JFFiLiInFQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiLiInFQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.k; letI := S.l; (HasFibers.ι (p := S.p) S.X).map (HasFibers.inducedMap S.f S.ψ S.φ) ≫ S.ψ = S.φ
end FiberLiftInducedFactors
section ActionCompositionUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcCoUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  X : Action C G
  Y : Action C G
  Z : Action C G
  a : X ⟶ Y
  b : Y ⟶ Z
abbrev JFAcCoUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcCoUnVQData C
open Classical in
noncomputable abbrev JFAcCoUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcCoUnVQInputOf C) : Prop := letI := S.g; (Action.Hom.comp S.a S.b).hom = S.a.hom ≫ S.b.hom
end ActionCompositionUnderlyingValues
section ActionEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcEvFoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  X : Action C G
abbrev JFAcEvFoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcEvFoVQData C
open Classical in
noncomputable abbrev JFAcEvFoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcEvFoVQInputOf C) : Prop := letI := S.g; (Action.functorCategoryEquivalenceCompEvaluation C S.G).hom.app S.X = 𝟙 S.X.V
end ActionEvaluationValues
section ActionAuxiliaryFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcAuFnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  X : Action C G
  x : G
abbrev JFAcAuFnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcAuFnVQData C
open Classical in
noncomputable abbrev JFAcAuFnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcAuFnVQInputOf C) : Prop := letI := S.g; ((Action.abelianAux (V := C) (G := S.G)).functor.obj S.X).map (SingleObj.toEnd S.G S.x) = S.X.ρ S.x
end ActionAuxiliaryFunctorValues
section TrivialActionCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrAcCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFTrAcCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrAcCoVQData C
open Classical in
noncomputable abbrev JFTrAcCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrAcCoVQInputOf C) : Prop := (Action.actionPUnitEquivalence.{0,0,0} (V := C)).counitIso.hom.app S.X = 𝟙 S.X
end TrivialActionCounitValues
section TensorUnitActionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeUnAcVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Monoid G]
  [m : MonoidalCategory C]
  X : C
  i : MonoidalCategory.tensorUnit C ≅ X
abbrev JFTeUnAcVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeUnAcVQData C
open Classical in
noncomputable abbrev JFTeUnAcVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeUnAcVQInputOf C) : Prop := letI := S.g; letI := S.m; (Action.tensorUnitIso (G := S.G) S.i).hom.hom = S.i.hom
end TensorUnitActionValues
section DiagonalActionSingleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiAcSiVQInputOf where
  G : Type
  [g : Monoid G]
  x : (Action.diagonal G 1).V
open Classical in
noncomputable abbrev JFDiAcSiVQLawOf (S : JFDiAcSiVQInputOf) : Prop := letI := S.g; (Action.diagonalOneIsoLeftRegular S.G).hom.hom S.x = S.x 0
end DiagonalActionSingleValues
section ContinuousRestrictionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtReCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  TC : C → Type
  [l1 : ∀ X Y, FunLike (FC X Y) (TC X) (TC Y)]
  [c1 : ConcreteCategory C FC]
  [t1 : HasForget₂ C TopCat.{0}]
  G : Type
  [g : Monoid G]
  [u : TopologicalSpace G]
  H : Type
  [h : Monoid H]
  [v : TopologicalSpace H]
  a : G →ₜ* H
  b : G →ₜ* H
  w : a = b
  X : ContAction C H
abbrev JFCtReCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtReCoVQData C
open Classical in
noncomputable abbrev JFCtReCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtReCoVQInputOf C) : Prop := letI := S.l1; letI := S.c1; letI := S.t1; letI := S.g; letI := S.u; letI := S.h; letI := S.v; ((ContAction.resCongr C S.a S.b S.w).hom.app S.X).hom.hom = 𝟙 S.X.obj.V
end ContinuousRestrictionComparisons
section ContinuousRestrictionCompositions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtReCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  TC : C → Type
  [l1 : ∀ X Y, FunLike (FC X Y) (TC X) (TC Y)]
  [c1 : ConcreteCategory C FC]
  [t1 : HasForget₂ C TopCat.{0}]
  G : Type
  [g : Monoid G]
  [u : TopologicalSpace G]
  H : Type
  [h : Monoid H]
  [v : TopologicalSpace H]
  K : Type
  [k : Monoid K]
  [w : TopologicalSpace K]
  a : G →ₜ* H
  b : H →ₜ* K
  X : ContAction C K
abbrev JFCtReCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtReCpVQData C
open Classical in
noncomputable abbrev JFCtReCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtReCpVQInputOf C) : Prop := letI := S.l1; letI := S.c1; letI := S.t1; letI := S.g; letI := S.u; letI := S.h; letI := S.v; letI := S.k; letI := S.w; ((ContAction.resComp C S.a S.b).hom.app S.X).hom.hom = 𝟙 S.X.obj.V
end ContinuousRestrictionCompositions
section ContinuousRestrictionEquivalences
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtReEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  TC : C → Type
  [l1 : ∀ X Y, FunLike (FC X Y) (TC X) (TC Y)]
  [c1 : ConcreteCategory C FC]
  [t1 : HasForget₂ C TopCat.{0}]
  G : Type
  [g : Monoid G]
  [u : TopologicalSpace G]
  H : Type
  [h : Monoid H]
  [v : TopologicalSpace H]
  e : G ≃ₜ* H
  X : ContAction C H
  x : G
abbrev JFCtReEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtReEqVQData C
open Classical in
noncomputable abbrev JFCtReEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtReEqVQInputOf C) : Prop := letI := S.l1; letI := S.c1; letI := S.t1; letI := S.g; letI := S.u; letI := S.h; letI := S.v; ((ContAction.resEquiv C S.e).functor.obj S.X).obj.ρ S.x = S.X.obj.ρ (S.e S.x)
end ContinuousRestrictionEquivalences
section ContinuousActionFunctorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtAcFnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  TC : C → Type
  [l1 : ∀ X Y, FunLike (FC X Y) (TC X) (TC Y)]
  [c1 : ConcreteCategory C FC]
  [t1 : HasForget₂ C TopCat.{0}]
  G : Type
  [g : Monoid G]
  [u : TopologicalSpace G]
  X : ContAction C G
  D : Type
  [d : Leanify.Types.SmallCategory D]
  FD : D → D → Type
  TD : D → Type
  [l2 : ∀ X Y, FunLike (FD X Y) (TD X) (TD Y)]
  [c2 : ConcreteCategory D FD]
  [t2 : HasForget₂ D TopCat.{0}]
  F : C ⥤ D
  H : C ⥤ D
  e : F ≅ H
  p : ∀ Y : ContAction C G, ((F.mapAction G).obj Y.obj).IsContinuous
  q : ∀ Y : ContAction C G, ((H.mapAction G).obj Y.obj).IsContinuous
abbrev JFCtAcFnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtAcFnVQData C
open Classical in
noncomputable abbrev JFCtAcFnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtAcFnVQInputOf C) : Prop := letI := S.l1; letI := S.c1; letI := S.t1; letI := S.g; letI := S.u; letI := S.d; letI := S.l2; letI := S.c2; letI := S.t2; ((Functor.mapContActionCongr S.G S.e S.p S.q).hom.app S.X).hom.hom = S.e.hom.app S.X.obj.V
end ContinuousActionFunctorComparisons
section ContinuousActionFunctorProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtAcFnPQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  TC : C → Type
  [l1 : ∀ X Y, FunLike (FC X Y) (TC X) (TC Y)]
  [c1 : ConcreteCategory C FC]
  [t1 : HasForget₂ C TopCat.{0}]
  G : Type
  [g : Monoid G]
  [u : TopologicalSpace G]
  X : ContAction C G
  D : Type
  [d : Leanify.Types.SmallCategory D]
  FD : D → D → Type
  TD : D → Type
  [l2 : ∀ X Y, FunLike (FD X Y) (TD X) (TD Y)]
  [c2 : ConcreteCategory D FD]
  [t2 : HasForget₂ D TopCat.{0}]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  FE : E → E → Type
  TE : E → Type
  [l3 : ∀ X Y, FunLike (FE X Y) (TE X) (TE Y)]
  [c3 : ConcreteCategory E FE]
  [t3 : HasForget₂ E TopCat.{0}]
  F : C ⥤ D
  H : D ⥤ E
  p : ∀ Y : ContAction C G, ((F.mapAction G).obj Y.obj).IsContinuous
  q : ∀ Y : ContAction D G, ((H.mapAction G).obj Y.obj).IsContinuous
abbrev JFCtAcFnPQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtAcFnPQData C
open Classical in
noncomputable abbrev JFCtAcFnPQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtAcFnPQInputOf C) : Prop := letI := S.l1; letI := S.c1; letI := S.t1; letI := S.g; letI := S.u; letI := S.d; letI := S.l2; letI := S.c2; letI := S.t2; letI := S.e; letI := S.l3; letI := S.c3; letI := S.t3; ((Functor.mapContActionComp S.G S.F S.p S.H S.q).hom.app S.X).hom.hom = 𝟙 (S.H.obj (S.F.obj S.X.obj.V))
end ContinuousActionFunctorProducts
section ContinuousActionEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtAcEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  FC : C → C → Type
  TC : C → Type
  [l1 : ∀ X Y, FunLike (FC X Y) (TC X) (TC Y)]
  [c1 : ConcreteCategory C FC]
  [t1 : HasForget₂ C TopCat.{0}]
  G : Type
  [g : Monoid G]
  [u : TopologicalSpace G]
  X : ContAction C G
  D : Type
  [d : Leanify.Types.SmallCategory D]
  FD : D → D → Type
  TD : D → Type
  [l2 : ∀ X Y, FunLike (FD X Y) (TD X) (TD Y)]
  [c2 : ConcreteCategory D FD]
  [t2 : HasForget₂ D TopCat.{0}]
  E : C ≌ D
  p : ∀ Y : ContAction C G, ((E.functor.mapAction G).obj Y.obj).IsContinuous
  q : ∀ Y : ContAction D G, ((E.inverse.mapAction G).obj Y.obj).IsContinuous
  x : G
abbrev JFCtAcEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtAcEqVQData C
open Classical in
noncomputable abbrev JFCtAcEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtAcEqVQInputOf C) : Prop := letI := S.l1; letI := S.c1; letI := S.t1; letI := S.g; letI := S.u; letI := S.d; letI := S.l2; letI := S.c2; letI := S.t2; ((Equivalence.mapContAction S.G S.E S.p S.q).functor.obj S.X).obj.ρ S.x = S.E.functor.map (S.X.obj.ρ S.x)
end ContinuousActionEquivalenceValues
section AbelianCoimageProjectionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbCoPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFAbCoPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbCoPrVQData C
open Classical in
noncomputable abbrev JFAbCoPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbCoPrVQInputOf C) : Prop := letI := S.a; factorThruImage S.f ≫ (Abelian.coimageIsoImage' S.f).inv = cokernel.π (kernel.ι S.f)
end AbelianCoimageProjectionComparisons
section AbelianImageInclusionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbImInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFAbImInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbImInVQData C
open Classical in
noncomputable abbrev JFAbImInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbImInVQInputOf C) : Prop := letI := S.a; (Abelian.imageIsoImage S.f).hom ≫ Limits.image.ι S.f = kernel.ι (cokernel.π S.f)
end AbelianImageInclusionComparisons
section AbelianSubobjectOrderReversal
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAbSuOrRQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Abelian C]
  X : C
  U : Subobject X
  V : Subobject X
abbrev JFAbSuOrRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAbSuOrRQData C
open Classical in
noncomputable abbrev JFAbSuOrRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAbSuOrRQInputOf C) : Prop := letI := S.a; let e := Abelian.subobjectIsoSubobjectOp S.X; OrderDual.ofDual (e S.V) ≤ OrderDual.ofDual (e S.U) ↔ S.U ≤ S.V
end AbelianSubobjectOrderReversal
section BimoduleInverseComparisons
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFBiMoInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Mon C
  B : Mon C
  P : Bimod A B
  Q : Bimod A B
  e : P.X ≅ Q.X
  l : P.actLeft ≫ e.hom = (A.X ◁ e.hom) ≫ Q.actLeft
  r : P.actRight ≫ e.hom = (e.hom ▷ B.X) ≫ Q.actRight
abbrev JFBiMoInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiMoInVQData C
open Classical in
noncomputable abbrev JFBiMoInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiMoInVQInputOf C) : Prop := letI := S.m; (Bimod.isoOfIso (P := S.P) (Q := S.Q) S.e S.l S.r).inv.hom = S.e.inv
end BimoduleInverseComparisons
section BimoduleUnitorComparisons
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.MonoidalCategory
structure JFBiMoUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  A : Mon C
  B : Mon C
  P : Bimod A B
  [h : HasCoequalizers C]
  [l : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [r : ∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
abbrev JFBiMoUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiMoUnVQData C
open Classical in
noncomputable abbrev JFBiMoUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiMoUnVQInputOf C) : Prop := letI := S.m; letI := S.h; letI := S.l; letI := S.r; let e := Bimod.leftUnitorBimod S.P ≪≫ (Bimod.rightUnitorBimod S.P).symm; e.hom ≫ e.inv = 𝟙 _
end BimoduleUnitorComparisons
section LeftExactAdditiveMorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExAdMoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [b : HasBinaryBiproducts C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [p : Preadditive D]
  [q : HasZeroObject D]
  F : C ⥤ₗ D
  G : C ⥤ₗ D
  η : F ⟶ G
abbrev JFLeExAdMoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeExAdMoVQData C
open Classical in
noncomputable abbrev JFLeExAdMoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeExAdMoVQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.b; letI := S.d; letI := S.p; letI := S.q; ((AdditiveFunctor.ofLeftExact C S.D).map S.η).hom = S.η.hom
end LeftExactAdditiveMorphismValues
section RightExactAdditiveMorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiExAdMoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [b : HasBinaryBiproducts C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [p : Preadditive D]
  [q : HasZeroObject D]
  F : C ⥤ᵣ D
  G : C ⥤ᵣ D
  η : F ⟶ G
abbrev JFRiExAdMoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiExAdMoVQData C
open Classical in
noncomputable abbrev JFRiExAdMoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiExAdMoVQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.b; letI := S.d; letI := S.p; letI := S.q; ((AdditiveFunctor.ofRightExact C S.D).map S.η).hom = S.η.hom
end RightExactAdditiveMorphismValues
section ExactAdditiveMorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExAdMoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : Preadditive C]
  [z : HasZeroObject C]
  [b : HasBinaryBiproducts C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [p : Preadditive D]
  [q : HasZeroObject D]
  F : C ⥤ₑ D
  G : C ⥤ₑ D
  η : F ⟶ G
abbrev JFExAdMoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExAdMoVQData C
open Classical in
noncomputable abbrev JFExAdMoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExAdMoVQInputOf C) : Prop := letI := S.a; letI := S.z; letI := S.b; letI := S.d; letI := S.p; letI := S.q; ((AdditiveFunctor.ofExact C S.D).map S.η).hom = S.η.hom
end ExactAdditiveMorphismValues
section YonedaAdjunctionTransposes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoAdTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  X : C
  Y : D
  u : X ⟶ G.obj Y
abbrev JFYoAdTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoAdTrVQData C
open Classical in
noncomputable abbrev JFYoAdTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoAdTrVQInputOf C) : Prop := letI := S.d; (S.h.compYonedaIso.hom.app S.Y).app (op S.X) S.u = (S.h.homEquiv S.X S.Y).symm S.u
end YonedaAdjunctionTransposes
section CoyonedaAdjunctionTransposes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoYoAdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  X : C
  Y : D
  u : F.obj X ⟶ Y
abbrev JFCoYoAdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoYoAdVQData C
open Classical in
noncomputable abbrev JFCoYoAdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoYoAdVQInputOf C) : Prop := letI := S.d; (S.h.compCoyonedaIso.hom.app (op S.X)).app S.Y S.u = S.h.homEquiv S.X S.Y S.u
end CoyonedaAdjunctionTransposes
section LiftedCoyonedaAdjunctionTransposes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiCoAdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  X : C
  Y : D
  u : F.obj X ⟶ Y
abbrev JFLiCoAdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiCoAdVQData C
open Classical in
noncomputable abbrev JFLiCoAdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiCoAdVQInputOf C) : Prop := letI := S.d; ((Adjunction.compUliftCoyonedaIso.{0,0,0,0,0} S.h).hom.app (op S.X)).app S.Y (ULift.up S.u) = ULift.up (S.h.homEquiv S.X S.Y S.u)
end LiftedCoyonedaAdjunctionTransposes
section LeftHomsetTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeHoTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  i : F ≅ G
  X : C
  Y : D
  u : F.obj X ⟶ Y
abbrev JFLeHoTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeHoTrVQData C
open Classical in
noncomputable abbrev JFLeHoTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeHoTrVQInputOf C) : Prop := letI := S.d; Adjunction.equivHomsetLeftOfNatIso (X := S.X) (Y := S.Y) S.i S.u = S.i.inv.app S.X ≫ S.u
end LeftHomsetTransportValues
section RightHomsetTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiHoTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : C ⥤ D
  i : F ≅ G
  X : C
  Y : D
  u : Y ⟶ F.obj X
abbrev JFRiHoTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiHoTrVQData C
open Classical in
noncomputable abbrev JFRiHoTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiHoTrVQInputOf C) : Prop := letI := S.d; Adjunction.equivHomsetRightOfNatIso S.i S.u = S.u ≫ S.i.hom.app S.X
end RightHomsetTransportValues
section AdjunctionFromTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdFrTrCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : Adjunction.CoreUnitCounit F G
  X : C
abbrev JFAdFrTrCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdFrTrCQData C
open Classical in
noncomputable abbrev JFAdFrTrCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdFrTrCQInputOf C) : Prop := letI := S.d; let a := Adjunction.mkOfUnitCounit S.h; S.F.map (a.unit.app S.X) ≫ a.counit.app (S.F.obj S.X) = 𝟙 _
end AdjunctionFromTriangles
section ChosenAdjunctionTriangles
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChAdTrCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : D ⥤ C
  [h : G.IsRightAdjoint]
  Y : D
abbrev JFChAdTrCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChAdTrCQData C
open Classical in
noncomputable abbrev JFChAdTrCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChAdTrCQInputOf C) : Prop := letI := S.d; letI := S.h; let a := Adjunction.ofIsRightAdjoint S.G; a.unit.app (S.G.obj S.Y) ≫ S.G.map (a.counit.app S.Y) = 𝟙 _
end ChosenAdjunctionTriangles
section ConstructedLeftAdjointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoLeAdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C → D
  G : D ⥤ C
  e : ∀ X Y, (F X ⟶ Y) ≃ (X ⟶ G.obj Y)
  h : ∀ X Y Z g f, e X Z (f ≫ g) = e X Y f ≫ G.map g
  X : C
abbrev JFCoLeAdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoLeAdVQData C
open Classical in
noncomputable abbrev JFCoLeAdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoLeAdVQInputOf C) : Prop := letI := S.d; (Adjunction.adjunctionOfEquivLeft S.e S.h).unit.app S.X = S.e S.X (S.F S.X) (𝟙 _)
end ConstructedLeftAdjointValues
section ConstructedRightAdjointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoRiAdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D → C
  e : ∀ X Y, (F.obj X ⟶ Y) ≃ (X ⟶ G Y)
  h : ∀ X Z Y f g, e X Y (F.map f ≫ g) = f ≫ e Z Y g
  Y : D
abbrev JFCoRiAdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoRiAdVQData C
open Classical in
noncomputable abbrev JFCoRiAdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoRiAdVQInputOf C) : Prop := letI := S.d; (Adjunction.adjunctionOfEquivRight S.e S.h).counit.app S.Y = (S.e (S.G S.Y) S.Y).symm (𝟙 _)
end ConstructedRightAdjointValues
section ComonadAdjunctionComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoAdCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Comonad C
  X : C
abbrev JFCoAdCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoAdCoVQData C
open Classical in
noncomputable abbrev JFCoAdCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoAdCoVQInputOf C) : Prop := (Adjunction.adjToComonadIso S.G).hom.app S.X = 𝟙 (S.G.obj S.X)
end ComonadAdjunctionComparisons
section PreadditiveYonedaAdjunctionTransposes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrYoAdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  [p : Preadditive C]
  [q : Preadditive D]
  [k : F.Additive]
  X : C
  Y : D
  u : X ⟶ G.obj Y
abbrev JFPrYoAdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrYoAdVQData C
open Classical in
noncomputable abbrev JFPrYoAdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrYoAdVQInputOf C) : Prop := letI := S.d; letI := S.p; letI := S.q; letI := S.k; (S.h.compPreadditiveYonedaIso.hom.app S.Y).app (op S.X) (ULift.up S.u) = ULift.up ((S.h.homEquiv S.X S.Y).symm S.u)
end PreadditiveYonedaAdjunctionTransposes
section WhiskeredLCounitIsoOfIsIsoUnit
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWhLCounitIsoOfIsIsoUnitQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  [k : IsIso h.unit]
  X : C
abbrev JFWhLCounitIsoOfIsIsoUnitQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWhLCounitIsoOfIsIsoUnitQData C
open Classical in
noncomputable abbrev JFWhLCounitIsoOfIsIsoUnitQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWhLCounitIsoOfIsIsoUnitQInputOf C) : Prop := letI := S.d; letI := S.k; let i := S.h.whiskerLeftLCounitIsoOfIsIsoUnit.app S.X; i.hom ≫ i.inv = 𝟙 _
end WhiskeredLCounitIsoOfIsIsoUnit
section WhiskeredRUnitIsoOfIsIsoCounit
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWhRUnitIsoOfIsIsoCounitQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  [k : IsIso h.counit]
  Y : D
abbrev JFWhRUnitIsoOfIsIsoCounitQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFWhRUnitIsoOfIsIsoCounitQData C
open Classical in
noncomputable abbrev JFWhRUnitIsoOfIsIsoCounitQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFWhRUnitIsoOfIsIsoCounitQInputOf C) : Prop := letI := S.d; letI := S.k; let i := S.h.whiskerLeftRUnitIsoOfIsIsoCounit.app S.Y; i.hom ≫ i.inv = 𝟙 _
end WhiskeredRUnitIsoOfIsIsoCounit
section ContinuousSheafAdjunctionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoShAdUQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  [p : F.IsContinuous J K]
  [q : G.IsContinuous K J]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : Sheaf K E
abbrev JFCoShAdUQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoShAdUQData C
open Classical in
noncomputable abbrev JFCoShAdUQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoShAdUQInputOf C) : Prop := letI := S.d; letI := S.p; letI := S.q; letI := S.e; ((S.h.sheafPushforwardContinuous (E := S.E) S.J S.K).unit.app S.X).hom = (S.h.op.whiskerLeft S.E).unit.app S.X.obj
end ContinuousSheafAdjunctionUnits
section BasedTransformationIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaTrIdCQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : BasedCategory.{0,0} C
  B : BasedCategory.{0,0} C
  F : BasedFunctor A B
abbrev JFBaTrIdCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaTrIdCQData C
open Classical in
noncomputable abbrev JFBaTrIdCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaTrIdCQInputOf C) : Prop := (BasedNatIso.id S.F).hom = BasedNatTrans.id S.F
end BasedTransformationIdentities
section BasedTransformationCompositions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaTrCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : BasedCategory.{0,0} C
  B : BasedCategory.{0,0} C
  F : BasedFunctor A B
  G : BasedFunctor A B
  H : BasedFunctor A B
  u : BasedNatTrans F G
  v : BasedNatTrans G H
  X : A.obj
abbrev JFBaTrCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaTrCpVQData C
open Classical in
noncomputable abbrev JFBaTrCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaTrCpVQInputOf C) : Prop := (BasedNatTrans.comp S.u S.v).toNatTrans.app S.X = S.u.toNatTrans.app S.X ≫ S.v.toNatTrans.app S.X
end BasedTransformationCompositions
section AdjointBicategoryIsoComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdBiIsCQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : Bicategory.Adj C
  B : Bicategory.Adj C
  f : A ⟶ B
  g : A ⟶ B
  e : f ≅ g
abbrev JFAdBiIsCQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFAdBiIsCQData C
open Classical in
noncomputable abbrev JFAdBiIsCQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFAdBiIsCQInputOf C) : Prop := (Bicategory.Adj.lIso S.e).hom = S.e.hom.τl ∧ (Bicategory.Adj.rIso S.e).hom = S.e.inv.τr
end AdjointBicategoryIsoComponents
section AdjointBicategoryWhiskerLeft
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFAdBiWhLeQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : Bicategory.Adj C
  B : Bicategory.Adj C
  f : A ⟶ B
  g : A ⟶ B
  u : f ⟶ g
  D : Bicategory.Adj C
  h : D ⟶ A
abbrev JFAdBiWhLeQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFAdBiWhLeQData C
open Classical in
noncomputable abbrev JFAdBiWhLeQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFAdBiWhLeQInputOf C) : Prop := (Bicategory.Adj.Bicategory.whiskerLeft S.h S.u).τl = S.h.l ◁ S.u.τl
end AdjointBicategoryWhiskerLeft
section AdjointBicategoryWhiskerRight
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFAdBiWhRiQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : Bicategory.Adj C
  B : Bicategory.Adj C
  f : A ⟶ B
  g : A ⟶ B
  u : f ⟶ g
  D : Bicategory.Adj C
  h : B ⟶ D
abbrev JFAdBiWhRiQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFAdBiWhRiQData C
open Classical in
noncomputable abbrev JFAdBiWhRiQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFAdBiWhRiQInputOf C) : Prop := (Bicategory.Adj.Bicategory.whiskerRight S.u S.h).τl = S.u.τl ▷ S.h.l
end AdjointBicategoryWhiskerRight
section LeftExtensionWhiskerMapValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFLeExWhMaVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  P : Bicategory.LeftExtension f g
  Q : Bicategory.LeftExtension f g
  a : P.extension ⟶ Q.extension
  h : P.unit ≫ f ◁ a = Q.unit
  E : C
  t : D ⟶ E
abbrev JFLeExWhMaVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExWhMaVQData C
open Classical in
noncomputable abbrev JFLeExWhMaVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExWhMaVQInputOf C) : Prop := ((Bicategory.LeftExtension.whiskering (f := S.f) (g := S.g) S.t).map (Bicategory.LeftExtension.homMk (s := S.P) (t := S.Q) S.a S.h)).right = S.a ▷ S.t
end LeftExtensionWhiskerMapValues
section LeftExtensionIdentityWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFLeExIdWhVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  P : Bicategory.LeftExtension f g
abbrev JFLeExIdWhVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExIdWhVQData C
open Classical in
noncomputable abbrev JFLeExIdWhVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExIdWhVQInputOf C) : Prop := (Bicategory.LeftExtension.whiskerOfCompIdIsoSelf S.P).hom.right = (ρ_ S.P.extension).hom
end LeftExtensionIdentityWhiskerValues
section LeftExtensionKanUniquenessMaps
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFLeExKaUnMQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  P : Bicategory.LeftExtension f g
  Q : Bicategory.LeftExtension f g
  h : Bicategory.LeftExtension.IsKan P
  k : Bicategory.LeftExtension.IsKan Q
abbrev JFLeExKaUnMQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExKaUnMQData C
open Classical in
noncomputable abbrev JFLeExKaUnMQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExKaUnMQInputOf C) : Prop := let i := Bicategory.LeftExtension.IsKan.uniqueUpToIso S.h S.k; i.hom ≫ i.inv = 𝟙 _
end LeftExtensionKanUniquenessMaps
section LeftLiftWhiskerMapValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFLeLiWhMaVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  P : Bicategory.LeftLift f g
  Q : Bicategory.LeftLift f g
  a : P.lift ⟶ Q.lift
  h : P.unit ≫ a ▷ f = Q.unit
  E : C
  t : E ⟶ D
abbrev JFLeLiWhMaVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiWhMaVQData C
open Classical in
noncomputable abbrev JFLeLiWhMaVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiWhMaVQInputOf C) : Prop := ((Bicategory.LeftLift.whiskering (f := S.f) (g := S.g) S.t).map (Bicategory.LeftLift.homMk (s := S.P) (t := S.Q) S.a S.h)).right = S.t ◁ S.a
end LeftLiftWhiskerMapValues
section LeftLiftIdentityWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFLeLiIdWhVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  P : Bicategory.LeftLift f g
abbrev JFLeLiIdWhVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiIdWhVQData C
open Classical in
noncomputable abbrev JFLeLiIdWhVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiIdWhVQInputOf C) : Prop := (Bicategory.LeftLift.whiskerOfIdCompIsoSelf S.P).hom.right = (λ_ S.P.lift).hom
end LeftLiftIdentityWhiskerValues
section LeftLiftKanUniquenessMaps
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFLeLiKaUnMQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  P : Bicategory.LeftLift f g
  Q : Bicategory.LeftLift f g
  h : Bicategory.LeftLift.IsKan P
  k : Bicategory.LeftLift.IsKan Q
abbrev JFLeLiKaUnMQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiKaUnMQData C
open Classical in
noncomputable abbrev JFLeLiKaUnMQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiKaUnMQInputOf C) : Prop := let i := Bicategory.LeftLift.IsKan.uniqueUpToIso S.h S.k; i.hom ≫ i.inv = 𝟙 _
end LeftLiftKanUniquenessMaps
section RightLiftWhiskerMapValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFRiLiWhMaVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  P : Bicategory.RightLift f g
  Q : Bicategory.RightLift f g
  a : P.lift ⟶ Q.lift
  h : a ▷ f ≫ Q.counit = P.counit
  E : C
  t : E ⟶ D
abbrev JFRiLiWhMaVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiWhMaVQData C
open Classical in
noncomputable abbrev JFRiLiWhMaVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiWhMaVQInputOf C) : Prop := ((Bicategory.RightLift.whiskering (f := S.f) (g := S.g) S.t).map (Bicategory.RightLift.homMk (s := S.P) (t := S.Q) S.a S.h)).left = S.t ◁ S.a
end RightLiftWhiskerMapValues
section RightLiftIdentityWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFRiLiIdWhVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  P : Bicategory.RightLift f g
abbrev JFRiLiIdWhVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiIdWhVQData C
open Classical in
noncomputable abbrev JFRiLiIdWhVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiIdWhVQInputOf C) : Prop := (Bicategory.RightLift.whiskerOfIdCompIsoSelf S.P).hom.left = (λ_ S.P.lift).hom
end RightLiftIdentityWhiskerValues
section RightLiftKanUniquenessMaps
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFRiLiKaUnMQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  P : Bicategory.RightLift f g
  Q : Bicategory.RightLift f g
  h : Bicategory.RightLift.IsKan P
  k : Bicategory.RightLift.IsKan Q
abbrev JFRiLiKaUnMQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiKaUnMQData C
open Classical in
noncomputable abbrev JFRiLiKaUnMQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiKaUnMQInputOf C) : Prop := let i := Bicategory.RightLift.IsKan.uniqueUpToIso S.h S.k; i.hom ≫ i.inv = 𝟙 _
end RightLiftKanUniquenessMaps
section LaxLocallyGroupoidValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLxLoGrVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Bicategory.{0,0} D]
  [k : Bicategory.IsLocallyGroupoid D]
  F : LaxFunctor C D
  X : C
abbrev JFLxLoGrVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLxLoGrVQData C
open Classical in
noncomputable abbrev JFLxLoGrVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLxLoGrVQInputOf C) : Prop := letI := S.d; letI := S.k; ((Bicategory.Pseudofunctor.ofLaxFunctorToLocallyGroupoid S.F).mapIdIso S.X).inv = S.F.mapId S.X
end LaxLocallyGroupoidValues
section OplaxLocallyGroupoidValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpLoGrVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Bicategory.{0,0} D]
  [k : Bicategory.IsLocallyGroupoid D]
  F : OplaxFunctor C D
  X : C
abbrev JFOpLoGrVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpLoGrVQData C
open Classical in
noncomputable abbrev JFOpLoGrVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpLoGrVQInputOf C) : Prop := letI := S.d; letI := S.k; ((Bicategory.Pseudofunctor.ofOplaxFunctorToLocallyGroupoid S.F).mapIdIso S.X).hom = S.F.mapId S.X
end OplaxLocallyGroupoidValues
section InducedBicategoryIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInBiIsVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  I : Type
  F : I → C
  X : Bicategory.InducedBicategory C F
  Y : Bicategory.InducedBicategory C F
  f : X ⟶ Y
  g : X ⟶ Y
  e : f.hom ≅ g.hom
abbrev JFInBiIsVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFInBiIsVQData C
open Classical in
noncomputable abbrev JFInBiIsVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFInBiIsVQInputOf C) : Prop := (Bicategory.InducedBicategory.isoMk (f := S.f) (g := S.g) S.e).inv.hom = S.e.inv
end InducedBicategoryIsoValues
section BicategoryEquivalenceAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiEqAdVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  e : Bicategory.Equivalence A B
abbrev JFBiEqAdVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiEqAdVQData C
open Classical in
noncomputable abbrev JFBiEqAdVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiEqAdVQInputOf C) : Prop := (Bicategory.Equivalence.adj S.e).unit = S.e.unit.hom
end BicategoryEquivalenceAdjunctionValues
section WhiskeredKanExtensionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWhKanExtensionVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : A ⟶ B
  g : A ⟶ D
  h : D ⟶ E
  [p : Bicategory.HasLeftKanExtension f g]
  [q : Bicategory.Lan.CommuteWith f g h]
abbrev JFWhKanExtensionVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFWhKanExtensionVQData C
open Classical in
noncomputable abbrev JFWhKanExtensionVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFWhKanExtensionVQInputOf C) : Prop := letI := S.p; letI := S.q; (Bicategory.Lan.CommuteWith.lanCompIso S.f S.g S.h).hom = (Bicategory.Lan.CommuteWith.lanCompIsoWhisker S.f S.g S.h).hom.right
end WhiskeredKanExtensionValues
section WhiskeredKanLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWhKanLiftVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : B ⟶ A
  g : D ⟶ A
  h : E ⟶ D
  [p : Bicategory.HasLeftKanLift f g]
  [q : Bicategory.LanLift.CommuteWith f g h]
abbrev JFWhKanLiftVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFWhKanLiftVQData C
open Classical in
noncomputable abbrev JFWhKanLiftVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFWhKanLiftVQInputOf C) : Prop := letI := S.p; letI := S.q; (Bicategory.LanLift.CommuteWith.lanLiftCompIso S.f S.g S.h).hom = (Bicategory.LanLift.CommuteWith.lanLiftCompIsoWhisker S.f S.g S.h).hom.right
end WhiskeredKanLiftValues
section RightExtensionCounitValues
open CategoryTheory CategoryTheory.Limits Opposite CategoryTheory.Bicategory
structure JFRiExCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  P : Bicategory.RightExtension f g
  Q : Bicategory.RightExtension f g
  u : P ⟶ Q
abbrev JFRiExCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiExCoVQData C
open Classical in
noncomputable abbrev JFRiExCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiExCoVQInputOf C) : Prop := let a : S.P.extension ⟶ S.Q.extension := S.u.left; S.f ◁ a ≫ S.Q.counit = S.P.counit
end RightExtensionCounitValues
section SpanBicategoryApexInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpBiApIQData (C : Type) [Leanify.Types.SmallCategory C] where
  L : MorphismProperty C
  R : MorphismProperty C
  [l : L.ContainsIdentities]
  [r : R.ContainsIdentities]
  [p : L.HasPullbacksAgainst R]
  [u : L.IsStableUnderBaseChangeAgainst R]
  [v : R.IsStableUnderBaseChangeAgainst L]
  [a : L.IsStableUnderComposition]
  [b : R.IsStableUnderComposition]
  X : CategoryTheory.Span.SpanBicat C L R
  Y : CategoryTheory.Span.SpanBicat C L R
  f : X ⟶ Y
  g : X ⟶ Y
  e : f ≅ g
abbrev JFSpBiApIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpBiApIQData C
open Classical in
noncomputable abbrev JFSpBiApIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpBiApIQInputOf C) : Prop := letI := S.l; letI := S.r; letI := S.p; letI := S.u; letI := S.v; letI := S.a; letI := S.b; (CategoryTheory.Span.SpanBicat.apexIso S.e).inv = S.e.inv.hom
end SpanBicategoryApexInverses
section BicategoryLeftAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiLeftAsVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : A ⟶ B
  g : B ⟶ D
  h : D ⟶ E
abbrev JFBiLeftAsVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiLeftAsVQData C
open Classical in
noncomputable abbrev JFBiLeftAsVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiLeftAsVQInputOf C) : Prop := (Bicategory.associatorNatIsoLeftCat S.A S.g S.h).hom.toNatTrans.app S.f = (Bicategory.associatorNatIsoLeft S.A S.g S.h).hom.app S.f
end BicategoryLeftAssociatorValues
section BicategoryMiddleAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiMiddleAsVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : A ⟶ B
  g : B ⟶ D
  h : D ⟶ E
abbrev JFBiMiddleAsVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiMiddleAsVQData C
open Classical in
noncomputable abbrev JFBiMiddleAsVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiMiddleAsVQInputOf C) : Prop := (Bicategory.associatorNatIsoMiddleCat S.f S.h).hom.toNatTrans.app S.g = (Bicategory.associatorNatIsoMiddle S.f S.h).hom.app S.g
end BicategoryMiddleAssociatorValues
section BicategoryRightAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiRightAsVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : A ⟶ B
  g : B ⟶ D
  h : D ⟶ E
abbrev JFBiRightAsVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiRightAsVQData C
open Classical in
noncomputable abbrev JFBiRightAsVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiRightAsVQInputOf C) : Prop := (Bicategory.associatorNatIsoRightCat S.f S.g S.E).hom.toNatTrans.app S.h = (Bicategory.associatorNatIsoRight S.f S.g S.E).hom.app S.h
end BicategoryRightAssociatorValues
section BicategoryLeftUnitorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBileftUnVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
abbrev JFBileftUnVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBileftUnVQData C
open Classical in
noncomputable abbrev JFBileftUnVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBileftUnVQInputOf C) : Prop := (Bicategory.leftUnitorNatIsoCat S.A S.B).hom.toNatTrans.app S.f = (Bicategory.leftUnitorNatIso S.A S.B).hom.app S.f
end BicategoryLeftUnitorValues
section BicategoryRightUnitorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBirightUnVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
abbrev JFBirightUnVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBirightUnVQData C
open Classical in
noncomputable abbrev JFBirightUnVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBirightUnVQInputOf C) : Prop := (Bicategory.rightUnitorNatIsoCat S.A S.B).hom.toNatTrans.app S.f = (Bicategory.rightUnitorNatIso S.A S.B).hom.app S.f
end BicategoryRightUnitorValues
section OppositeSquareDiagonalRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpSqLiRQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  X : C
  Y : C
  f : A ⟶ X
  i : A ⟶ B
  p : X ⟶ Y
  g : B ⟶ Y
  s : CommSq f i p g
  l : CommSq.LiftStruct s
abbrev JFOpSqLiRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSqLiRQData C
open Classical in
noncomputable abbrev JFOpSqLiRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqLiRQInputOf C) : Prop := CommSq.LiftStruct.unopEquiv S.s.op (CommSq.LiftStruct.opEquiv S.s S.l) = S.l
end OppositeSquareDiagonalRecovery
section UpperUnipotentBiproductInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUpperUnBiIQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [b : HasBinaryBiproducts C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFUpperUnBiIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUpperUnBiIQData C
open Classical in
noncomputable abbrev JFUpperUnBiIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUpperUnBiIQInputOf C) : Prop := letI := S.p; letI := S.b; (Biprod.unipotentUpper S.f).inv = (Biprod.unipotentUpper (-S.f)).hom
end UpperUnipotentBiproductInverses
section LowerUnipotentBiproductInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLowerUnBiIQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  [b : HasBinaryBiproducts C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLowerUnBiIQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLowerUnBiIQData C
open Classical in
noncomputable abbrev JFLowerUnBiIQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLowerUnBiIQInputOf C) : Prop := letI := S.p; letI := S.b; (Biprod.unipotentLower S.f).inv = (Biprod.unipotentLower (-S.f)).hom
end LowerUnipotentBiproductInverses
section ExponentialCategoryFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExCaFnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
abbrev JFExCaFnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExCaFnVQData C
open Classical in
noncomputable abbrev JFExCaFnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExCaFnVQInputOf C) : Prop := letI := S.d; letI := S.e; ((Cat.exp (Cat.of C)).map S.G.toCatHom).toFunctor.obj S.F = S.F ⋙ S.G
end ExponentialCategoryFunctorValues
section StrictCategoryIsoFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStCaIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  e : C ≌ D
  l : ∀ X, e.inverse.obj (e.functor.obj X) = X
  r : ∀ Y, e.functor.obj (e.inverse.obj Y) = Y
  p : ∀ X, e.unitIso.hom.app X = eqToHom (l X).symm
  q : ∀ Y, e.counitIso.hom.app Y = eqToHom (r Y)
abbrev JFStCaIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStCaIsVQData C
open Classical in
noncomputable abbrev JFStCaIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCaIsVQInputOf C) : Prop := letI := S.d; (Cat.isoOfEquiv (C := Cat.of C) (D := Cat.of S.D) S.e S.l S.r S.p S.q).hom.toFunctor = S.e.functor
end StrictCategoryIsoFunctorValues
section FreeReflexiveFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrReFnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  V : Type
  [v : ReflQuiver.{0} V]
  F : V → C
  f : ∀ {X Y : V}, (X ⟶ Y) → (F X ⟶ F Y)
  h : ∀ X : V, f (ReflQuiver.id X) = 𝟙 (F X)
  X : V
abbrev JFFrReFnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrReFnVQData C
open Classical in
noncomputable abbrev JFFrReFnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrReFnVQInputOf C) : Prop := letI := S.v; (Cat.FreeRefl.lift' S.F S.f S.h).obj (Cat.FreeRefl.mk S.X) = S.F S.X
end FreeReflexiveFunctorValues
section FreeQuiverCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrQuCoVQInputOf where
  A : Type
  [a : Quiver.{0} A]
  B : Type
  [b : Quiver.{0} B]
  D : Type
  [d : Quiver.{0} D]
  F : Prefunctor A B
  G : Prefunctor B D
  X : A
open Classical in
noncomputable abbrev JFFrQuCoVQLawOf (S : JFFrQuCoVQInputOf) : Prop := letI := S.a; letI := S.b; letI := S.d; (Cat.freeMapCompIso S.F S.G).hom.app S.X = 𝟙 _
end FreeQuiverCompositionValues
section FreeQuiverIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrQuIdVQInputOf where
  A : Type
  [a : Quiver.{0} A]
  X : A
open Classical in
noncomputable abbrev JFFrQuIdVQLawOf (S : JFFrQuIdVQInputOf) : Prop := letI := S.a; (Cat.freeMapIdIso S.A).hom.app S.X = 𝟙 _
end FreeQuiverIdentityValues
section InternalAdditiveGroupIsoMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdGrInMQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  X : AddGrp C
  Y : AddGrp C
  e : X.X ≅ Y.X
  [h : IsAddMonHom e.hom]
abbrev JFAdGrInMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdGrInMQData C
open Classical in
noncomputable abbrev JFAdGrInMQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdGrInMQInputOf C) : Prop := letI := S.c; letI := S.h; (AddGrp.mkIso (G := S.X) (H := S.Y) S.e (IsAddMonHom.zero_hom S.e.hom) (IsAddMonHom.add_hom S.e.hom)).hom = AddGrp.homMk'' (A := S.X) (B := S.Y) S.e.hom (IsAddMonHom.zero_hom S.e.hom) (IsAddMonHom.add_hom S.e.hom)
end InternalAdditiveGroupIsoMaps
section AddGrpObjectIsoProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdGrObIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  X : C
  Y : C
  [u : AddGrpObj X]
  [v : AddGrpObj Y]
  e : X ≅ Y
  [h : IsAddMonHom e.hom]
abbrev JFAdGrObIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdGrObIsVQData C
open Classical in
noncomputable abbrev JFAdGrObIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdGrObIsVQInputOf C) : Prop := letI := S.c; letI := S.u; letI := S.v; letI := S.h; let i := AddGrp.mkIso' S.e; i.hom ≫ i.inv = 𝟙 _
end AddGrpObjectIsoProducts
section CommGrpObjectIsoProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmGrObIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : CartesianMonoidalCategory C]
  [b : BraidedCategory C]
  X : C
  Y : C
  [u : GrpObj X]
  [v : GrpObj Y]
  [i : IsCommMonObj X]
  [j : IsCommMonObj Y]
  e : X ≅ Y
  [h : IsMonHom e.hom]
abbrev JFCmGrObIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmGrObIsVQData C
open Classical in
noncomputable abbrev JFCmGrObIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmGrObIsVQInputOf C) : Prop := letI := S.c; letI := S.b; letI := S.u; letI := S.v; letI := S.i; letI := S.j; letI := S.h; let i := CommGrp.mkIso' S.e; i.hom ≫ i.inv = 𝟙 _
end CommGrpObjectIsoProducts
section CommMonObjectIsoProducts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmMoObIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [c : MonoidalCategory C]
  [b : BraidedCategory C]
  X : C
  Y : C
  [u : MonObj X]
  [v : MonObj Y]
  [i : IsCommMonObj X]
  [j : IsCommMonObj Y]
  e : X ≅ Y
  [h : IsMonHom e.hom]
abbrev JFCmMoObIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmMoObIsVQData C
open Classical in
noncomputable abbrev JFCmMoObIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmMoObIsVQInputOf C) : Prop := letI := S.c; letI := S.b; letI := S.u; letI := S.v; letI := S.i; letI := S.j; letI := S.h; let i := CommMon.mkIso' S.e; i.hom ≫ i.inv = 𝟙 _
end CommMonObjectIsoProducts
section InternalComonoidComparisonMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCoCoMQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : Comon C
  Y : Comon C
  e : X.X ≅ Y.X
  [h : IsComonHom e.hom]
abbrev JFInCoCoMQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCoCoMQData C
open Classical in
noncomputable abbrev JFInCoCoMQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCoCoMQInputOf C) : Prop := letI := S.m; letI := S.h; Comon.mkIso (M := S.X) (N := S.Y) S.e (IsComonHom.hom_counit S.e.hom) (IsComonHom.hom_comul S.e.hom) = Comon.mkIso' S.e
end InternalComonoidComparisonMaps
section RegularAdditiveModuleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReAdMoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  X : C
  [h : AddMonObj X]
abbrev JFReAdMoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReAdMoVQData C
open Classical in
noncomputable abbrev JFReAdMoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReAdMoVQInputOf C) : Prop := letI := S.m; letI := S.h; (AddMod.forget (D := C) S.X).obj (AddMod.regular S.X) = S.X
end RegularAdditiveModuleValues
section BimonoidUnitUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiMoUnitVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : Bimon C
abbrev JFBiMoUnitVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiMoUnitVQData C
open Classical in
noncomputable abbrev JFBiMoUnitVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiMoUnitVQInputOf C) : Prop := letI := S.m; letI := S.b; (Bimon.equivMonComonUnitIsoApp S.X).hom.hom.hom = 𝟙 S.X.X.X
end BimonoidUnitUnderlyingValues
section BimonoidCounitUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiMoCounitVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  X : Mon (Comon C)
abbrev JFBiMoCounitVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiMoCounitVQData C
open Classical in
noncomputable abbrev JFBiMoCounitVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiMoCounitVQInputOf C) : Prop := letI := S.m; letI := S.b; (Bimon.equivMonComonCounitIsoApp S.X).hom.hom.hom = 𝟙 S.X.X.X
end BimonoidCounitUnderlyingValues
section ComposableZeroInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArzeroInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 0
  G : ComposableArrows C 0
  e0 : F.obj' 0 ≅ G.obj' 0
abbrev JFCoArzeroInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArzeroInVQData C
open Classical in
noncomputable abbrev JFCoArzeroInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArzeroInVQInputOf C) : Prop := (ComposableArrows.isoMk₀ (F := S.F) (G := S.G) S.e0).inv.app 0 = S.e0.inv
end ComposableZeroInverseValues
section ComposableTwoInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArtwoInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 2
  G : ComposableArrows C 2
  e0 : F.obj' 0 ≅ G.obj' 0
  e1 : F.obj' 1 ≅ G.obj' 1
  e2 : F.obj' 2 ≅ G.obj' 2
  h0 : F.map' 0 1 ≫ e1.hom = e0.hom ≫ G.map' 0 1
  h1 : F.map' 1 2 ≫ e2.hom = e1.hom ≫ G.map' 1 2
abbrev JFCoArtwoInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArtwoInVQData C
open Classical in
noncomputable abbrev JFCoArtwoInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArtwoInVQInputOf C) : Prop := (ComposableArrows.isoMk₂ (f := S.F) (g := S.G) S.e0 S.e1 S.e2 S.h0 S.h1).inv.app 2 = S.e2.inv
end ComposableTwoInverseValues
section ComposableThreeInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArthreeInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 3
  G : ComposableArrows C 3
  e0 : F.obj' 0 ≅ G.obj' 0
  e1 : F.obj' 1 ≅ G.obj' 1
  e2 : F.obj' 2 ≅ G.obj' 2
  e3 : F.obj' 3 ≅ G.obj' 3
  h0 : F.map' 0 1 ≫ e1.hom = e0.hom ≫ G.map' 0 1
  h1 : F.map' 1 2 ≫ e2.hom = e1.hom ≫ G.map' 1 2
  h2 : F.map' 2 3 ≫ e3.hom = e2.hom ≫ G.map' 2 3
abbrev JFCoArthreeInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArthreeInVQData C
open Classical in
noncomputable abbrev JFCoArthreeInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArthreeInVQInputOf C) : Prop := (ComposableArrows.isoMk₃ (f := S.F) (g := S.G) S.e0 S.e1 S.e2 S.e3 S.h0 S.h1 S.h2).inv.app 3 = S.e3.inv
end ComposableThreeInverseValues
section ComposableFourInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArfourInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 4
  G : ComposableArrows C 4
  e0 : F.obj' 0 ≅ G.obj' 0
  e1 : F.obj' 1 ≅ G.obj' 1
  e2 : F.obj' 2 ≅ G.obj' 2
  e3 : F.obj' 3 ≅ G.obj' 3
  e4 : F.obj' 4 ≅ G.obj' 4
  h0 : F.map' 0 1 ≫ e1.hom = e0.hom ≫ G.map' 0 1
  h1 : F.map' 1 2 ≫ e2.hom = e1.hom ≫ G.map' 1 2
  h2 : F.map' 2 3 ≫ e3.hom = e2.hom ≫ G.map' 2 3
  h3 : F.map' 3 4 ≫ e4.hom = e3.hom ≫ G.map' 3 4
abbrev JFCoArfourInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArfourInVQData C
open Classical in
noncomputable abbrev JFCoArfourInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArfourInVQInputOf C) : Prop := (ComposableArrows.isoMk₄ (f := S.F) (g := S.G) S.e0 S.e1 S.e2 S.e3 S.e4 S.h0 S.h1 S.h2 S.h3).inv.app 4 = S.e4.inv
end ComposableFourInverseValues
section ComposableFiveInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArfiveInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 5
  G : ComposableArrows C 5
  e0 : F.obj' 0 ≅ G.obj' 0
  e1 : F.obj' 1 ≅ G.obj' 1
  e2 : F.obj' 2 ≅ G.obj' 2
  e3 : F.obj' 3 ≅ G.obj' 3
  e4 : F.obj' 4 ≅ G.obj' 4
  e5 : F.obj' 5 ≅ G.obj' 5
  h0 : F.map' 0 1 ≫ e1.hom = e0.hom ≫ G.map' 0 1
  h1 : F.map' 1 2 ≫ e2.hom = e1.hom ≫ G.map' 1 2
  h2 : F.map' 2 3 ≫ e3.hom = e2.hom ≫ G.map' 2 3
  h3 : F.map' 3 4 ≫ e4.hom = e3.hom ≫ G.map' 3 4
  h4 : F.map' 4 5 ≫ e5.hom = e4.hom ≫ G.map' 4 5
abbrev JFCoArfiveInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArfiveInVQData C
open Classical in
noncomputable abbrev JFCoArfiveInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArfiveInVQInputOf C) : Prop := (ComposableArrows.isoMk₅ (f := S.F) (g := S.G) S.e0 S.e1 S.e2 S.e3 S.e4 S.e5 S.h0 S.h1 S.h2 S.h3 S.h4).inv.app 5 = S.e5.inv
end ComposableFiveInverseValues
section ComposableDiagramInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArGeInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  F : ComposableArrows C n
  G : ComposableArrows C n
  e : ∀ i, F.obj i ≅ G.obj i
  w : ∀ (i : ℕ) (h : i < n), F.map' i (i + 1) ≫ (e _).hom = (e _).hom ≫ G.map' i (i + 1)
  j : Fin (n + 1)
abbrev JFCoArGeInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArGeInVQData C
open Classical in
noncomputable abbrev JFCoArGeInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArGeInVQInputOf C) : Prop := (ComposableArrows.isoMk (F := S.F) (G := S.G) S.e S.w).inv.app S.j = (S.e S.j).inv
end ComposableDiagramInverseValues
section ArrowDiagramRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArDiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 1
abbrev JFArDiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFArDiReVQData C
open Classical in
noncomputable abbrev JFArDiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArDiReVQInputOf C) : Prop := let e := ComposableArrows.arrowEquiv (C := C); e.symm (e S.F) = S.F
end ArrowDiagramRecovery
section ConcreteArrowHomRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArHoRQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C → C → Type
  T : C → Type
  [l : ∀ X Y, FunLike (F X Y) (T X) (T Y)]
  [c : ConcreteCategory C F]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFCoArHoRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArHoRQData C
open Classical in
noncomputable abbrev JFCoArHoRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArHoRQInputOf C) : Prop := letI := S.l; letI := S.c; let e := ConcreteCategory.homEquiv (X := S.X) (Y := S.Y); e.symm (e S.f) = S.f
end ConcreteArrowHomRecovery
section ComponentInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoInHoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  j : ConnectedComponents C
  X : j.Component
  Y : j.Component
  f : X ⟶ Y
abbrev JFCoInHoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoInHoVQData C
open Classical in
noncomputable abbrev JFCoInHoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoInHoVQInputOf C) : Prop := S.j.ι.map S.f = S.f.hom
end ComponentInclusionValues
section CoreIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoIsHoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Core C
  Y : Core C
  i : X.of ≅ Y.of
abbrev JFCoIsHoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoIsHoVQData C
open Classical in
noncomputable abbrev JFCoIsHoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoIsHoVQInputOf C) : Prop := (CategoryTheory.Core.inclusion C).map (CategoryTheory.Core.isoMk (x := S.X) (y := S.Y) S.i).hom = S.i.hom
end CoreIsomorphismValues
section CostructuredSliceComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSlEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : C
  Y : Over X
  Z : CostructuredArrow F Y.left
abbrev JFCoSlEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSlEqVQData C
open Classical in
noncomputable abbrev JFCoSlEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSlEqVQInputOf C) : Prop := letI := S.d; (CostructuredArrow.costructuredArrowToOverEquivalence.functor S.F S.Y).obj ((CostructuredArrow.costructuredArrowToOverEquivalence.inverse S.F S.Y).obj S.Z) = S.Z
end CostructuredSliceComparisonValues
section CoalgebraComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoAlCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  h : F ⊣ G
  X : C
abbrev JFCoAlCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoAlCoVQData C
open Classical in
noncomputable abbrev JFCoAlCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoAlCoVQInputOf C) : Prop := letI := S.d; (Comonad.comparisonForget S.h).hom.app S.X = 𝟙 (S.F.obj S.X)
end CoalgebraComparisonValues
section ComonadNaturalIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoMoNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  U : Comonad C
  i : T ≅ U
  X : C
abbrev JFCoMoNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoMoNaVQData C
open Classical in
noncomputable abbrev JFCoMoNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoMoNaVQInputOf C) : Prop := (ComonadIso.toNatIso S.i).hom.app S.X = S.i.hom.app S.X
end ComonadNaturalIsoValues
section BeckEqualizerIdentityLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBeEqIdLQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  X : Comonad.Coalgebra T
abbrev JFBeEqIdLQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBeEqIdLQData C
open Classical in
noncomputable abbrev JFBeEqIdLQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBeEqIdLQInputOf C) : Prop := (Comonad.beckEqualizer S.X).lift (Comonad.beckFork S.X) = 𝟙 _
end BeckEqualizerIdentityLifts

section
open RootPairing.GeckConstruction
structure JBGeckIndexOf where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  M : Type
  N : Type
  [am : AddCommGroup M]
  [mm : Module ℂ M]
  [an : AddCommGroup N]
  [mn : Module ℂ N]
  P : RootPairing I ℂ M N
  [cr : P.IsCrystallographic]
  b : P.Base
  i : b.support
  j : I
noncomputable abbrev JBGeckIndexValueOf (z : JBGeckIndexOf) : ℂ :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  v z.b z.j (Sum.inr z.j)
noncomputable abbrev JBGeckIndexBaseOf (z : JBGeckIndexOf) : ℂ :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  (1 : Matrix (z.b.support ⊕ z.I) (z.b.support ⊕ z.I) ℂ) (Sum.inr z.j) (Sum.inr z.j)
noncomputable abbrev JBGeckIndexCartanOf (z : JBGeckIndexOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  h z.i ∈ cartanSubalgebra z.b
noncomputable abbrev JBGeckIndexInvolutionOf (z : JBGeckIndexOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  ω z.b * ω z.b = 1
noncomputable abbrev JBGeckIndexConjOf (z : JBGeckIndexOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  ωConj z.b (h z.i) = ω z.b * h z.i * ω z.b
noncomputable abbrev JBGeckIndexAntiOf (z : JBGeckIndexOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  ω z.b * h z.i = -h z.i * ω z.b

end
section
open RootPairing.GeckConstruction
structure JBGeckCartanOf where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  M : Type
  N : Type
  [am : AddCommGroup M]
  [mm : Module ℂ M]
  [an : AddCommGroup N]
  [mn : Module ℂ N]
  P : RootPairing I ℂ M N
  [cr : P.IsCrystallographic]
  [red : P.IsReduced]
  [irr : P.IsIrreducible]
  [rs : P.IsRootSystem]
  b : P.Base
  i : b.support
  j : I
noncomputable abbrev JBGeckCartanValueOf (z : JBGeckCartanOf) : ℂ :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  z.b.cartanMatrixIn ℂ z.i z.i
noncomputable abbrev JBGeckCartanBaseOf (z : JBGeckCartanOf) : ℂ :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  z.P.pairing z.i z.i
noncomputable abbrev JBGeckCartanCartanOf (z : JBGeckCartanOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  (basis z.b).A = z.b.cartanMatrix
noncomputable abbrev JBGeckCartanGeneratorOf (z : JBGeckCartanOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  ((basis z.b).h z.i).val = h z.i
noncomputable abbrev JBGeckCartanIndexOf (z : JBGeckCartanOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  (equivRootSystem z.b).indexEquiv.symm ((equivRootSystem z.b).indexEquiv z.j) = z.j
noncomputable abbrev JBGeckCartanWeightOf (z : JBGeckCartanOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.am
  let _ := z.mm
  let _ := z.an
  let _ := z.mn
  let _ := z.cr
  let _ := z.red
  let _ := z.irr
  let _ := z.rs
  (equivRootSystem z.b).weightEquiv.symm ((equivRootSystem z.b).weightEquiv (z.P.root z.j)) = z.P.root z.j

end
section
open LieAlgebra LieAlgebra.IsKilling
open scoped Classical
structure JBGeckRecoverOf where
  L : Type
  [ring : LieRing L]
  [alg : LieAlgebra ℂ L]
  [fd : FiniteDimensional ℂ L]
  [simple : LieAlgebra.IsSimple ℂ L]
  H : LieSubalgebra ℂ L
  [cartan : H.IsCartanSubalgebra]
  b : (rootSystem H).Base
  x : L
  y : L
  f : Module.Dual ℂ L
noncomputable def JBGeckRecoveredIso (z : JBGeckRecoverOf) :=
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  RootPairing.GeckConstruction.equivLieAlgebra z.H z.b
noncomputable abbrev JBGeckRecoverValueOf (z : JBGeckRecoverOf) : ℂ :=
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  z.f ((Leanify.Types.JBGeckRecoveredIso z).symm ((Leanify.Types.JBGeckRecoveredIso z) z.x))
noncomputable abbrev JBGeckRecoverBaseOf (z : JBGeckRecoverOf) : ℂ :=
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  z.f z.x
noncomputable abbrev JBGeckRecoverReverseOf (z : JBGeckRecoverOf) : Prop :=
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  (Leanify.Types.JBGeckRecoveredIso z).symm ((Leanify.Types.JBGeckRecoveredIso z) z.x) = z.x
noncomputable abbrev JBGeckRecoverAddOf (z : JBGeckRecoverOf) : Prop :=
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  (Leanify.Types.JBGeckRecoveredIso z) (z.x + z.y) = (Leanify.Types.JBGeckRecoveredIso z) z.x + (Leanify.Types.JBGeckRecoveredIso z) z.y
noncomputable abbrev JBGeckRecoverBracketOf (z : JBGeckRecoverOf) : Prop :=
  let _ := z.ring
  let _ := z.alg
  let _ := z.fd
  let _ := z.simple
  let _ := z.cartan
  (Leanify.Types.JBGeckRecoveredIso z) ⁅z.x, z.y⁆ = ⁅(Leanify.Types.JBGeckRecoveredIso z) z.x, (Leanify.Types.JBGeckRecoveredIso z) z.y⁆

end
section
structure JBRootRationalOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  N : Type
  [ag : AddCommGroup N]
  [mo : Module ℝ N]
  P : RootPairing I ℝ E N
  [ba : P.IsBalanced]
  [cr : P.IsCrystallographic]
  i : I
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRootRationalValueOf (z : JBRootRationalOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ba
  let _ := z.cr
  (z.P.restrictScalarsRat.root z.i).val
noncomputable abbrev JBRootRationalBaseOf (z : JBRootRationalOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ba
  let _ := z.cr
  z.P.root z.i
noncomputable abbrev JBRootRationalCorootOf (z : JBRootRationalOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ba
  let _ := z.cr
  (z.P.restrictScalarsRat.coroot z.i).val = z.P.coroot z.i
noncomputable abbrev JBRootRationalRestrictOf (z : JBRootRationalOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ba
  let _ := z.cr
  let _ : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  let _ : Module ℚ z.N := Module.compHom z.N (algebraMap ℚ ℝ)
  z.P.restrictScalarsRat = z.P.restrictScalars ℚ
noncomputable abbrev JBRootRationalGeneralOf (z : JBRootRationalOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ba
  let _ := z.cr
  let _ : Module ℚ E := Module.compHom E (algebraMap ℚ ℝ)
  let _ : Module ℚ z.N := Module.compHom z.N (algebraMap ℚ ℝ)
  let _ := RootPairing.IsValuedIn.trans z.P ℚ ℤ
  z.P.restrictScalars ℚ = z.P.restrictScalars' ℚ

end
section
structure JBRootAssemblyOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  [fi : Finite I]
  N : Type
  [ag : AddCommGroup N]
  [mo : Module ℝ N]
  p : E →ₗ[ℝ] N →ₗ[ℝ] ℝ
  [perf : p.IsPerfPair]
  r : I ↪ E
  c : I ↪ N
  hp : ∀ i, p (r i) (c i) = 2
  hr : ∀ i, Set.MapsTo (Module.preReflection (r i) (p.flip (c i))) (Set.range r) (Set.range r)
  hc : ∀ i, Set.MapsTo (Module.preReflection (c i) (p (r i))) (Set.range c) (Set.range c)
  hs : Submodule.span ℝ (Set.range r) = ⊤
  hi : ∀ i j, ∃ d : ℤ, (d : ℝ) = p (r i) (c j)
  i : I
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRootAssemblyValueOf (z : JBRootAssemblyOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.perf
  let _ := z.fi
  (RootPairing.mk' z.p z.r z.c z.hp z.hr z.hc).root z.i
noncomputable abbrev JBRootAssemblyBaseOf (z : JBRootAssemblyOf E) : E :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.perf
  let _ := z.fi
  (RootPairing.mk'' z.p z.r z.c z.hp z.hr z.hs).root z.i
noncomputable abbrev JBRootAssemblyCorootOf (z : JBRootAssemblyOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.perf
  let _ := z.fi
  (RootPairing.mk' z.p z.r z.c z.hp z.hr z.hc).coroot = (RootPairing.mk'' z.p z.r z.c z.hp z.hr z.hs).coroot
noncomputable abbrev JBRootAssemblyPairOf (z : JBRootAssemblyOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.perf
  let _ := z.fi
  (RootPairing.mk'' z.p z.r z.c z.hp z.hr z.hs).toLinearMap = z.p
noncomputable abbrev JBRootAssemblySystemOf (z : JBRootAssemblyOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.perf
  let _ := z.fi
  (RootPairing.mk'' z.p z.r z.c z.hp z.hr z.hs).IsRootSystem

end
section
structure JBReflectivePairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [reflex : Module.IsReflexive ℝ E]
  B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  nd : LinearMap.Nondegenerate B
  sy : LinearMap.IsSymm B
  two : IsRegular (2 : ℝ)
  x : E
  h : LinearMap.IsReflective B x
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBReflectivePairValueOf (z : JBReflectivePairOf E) : ℝ :=
  let _ := z.reflex
  (RootPairing.ofBilinear z.B z.nd z.sy z.two).coroot (⟨z.x, z.h⟩ : {x : E | LinearMap.IsReflective z.B x}) z.y
noncomputable abbrev JBReflectivePairFunctionalOf (z : JBReflectivePairOf E) : ℝ :=
  LinearMap.IsReflective.coroot z.B z.h z.y
noncomputable abbrev JBReflectivePairRootOf (z : JBReflectivePairOf E) : Prop :=
  let _ := z.reflex
  (RootPairing.ofBilinear z.B z.nd z.sy z.two).root (⟨z.x, z.h⟩ : {x : E | LinearMap.IsReflective z.B x}) = z.x
noncomputable abbrev JBReflectivePairNormalizeOf (z : JBReflectivePairOf E) : Prop :=
  let _ := z.reflex
  (RootPairing.ofBilinear z.B z.nd z.sy z.two).coroot (⟨z.x, z.h⟩ : {x : E | LinearMap.IsReflective z.B x}) z.x = 2
noncomputable abbrev JBReflectivePairEquationOf (z : JBReflectivePairOf E) : Prop :=
  let _ := z.reflex
  z.B z.x z.x * (RootPairing.ofBilinear z.B z.nd z.sy z.two).coroot (⟨z.x, z.h⟩ : {x : E | LinearMap.IsReflective z.B x}) z.y = 2 * z.B z.x z.y

end
section
structure JBRootBaseTestOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  [fi : Finite I]
  N : Type
  [ag : AddCommGroup N]
  [mo : Module ℝ N]
  P : RootPairing I ℝ E N
  [rs : P.IsRootSystem]
  [cr : P.IsCrystallographic]
  [red : P.IsReduced]
  s : Set I
  li : LinearIndepOn ℝ P.root s
  hs : ∀ i, P.root i ∈ AddSubmonoid.closure (P.root '' s) ∨ -P.root i ∈ AddSubmonoid.closure (P.root '' s)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRootBaseTestValueOf (z : JBRootBaseTestOf E) : Set E :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  z.P.root '' (↑(RootPairing.Base.mk' z.P z.s z.li z.hs).support : Set z.I)
noncomputable abbrev JBRootBaseTestBaseOf (z : JBRootBaseTestOf E) : Set E :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  z.P.root '' z.s
noncomputable abbrev JBRootBaseTestIndependentOf (z : JBRootBaseTestOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  LinearIndepOn ℝ z.P.root (↑(RootPairing.Base.mk' z.P z.s z.li z.hs).support : Set z.I)
noncomputable abbrev JBRootBaseTestDualOf (z : JBRootBaseTestOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  LinearIndepOn ℝ z.P.coroot (↑(RootPairing.Base.mk' z.P z.s z.li z.hs).support : Set z.I)
noncomputable abbrev JBRootBaseTestGenerateOf (z : JBRootBaseTestOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.fi
  let _ := z.rs
  let _ := z.cr
  let _ := z.red
  ∀ i, z.P.coroot i ∈ AddSubmonoid.closure (z.P.coroot '' (↑(RootPairing.Base.mk' z.P z.s z.li z.hs).support : Set z.I)) ∨ -z.P.coroot i ∈ AddSubmonoid.closure (z.P.coroot '' (↑(RootPairing.Base.mk' z.P z.s z.li z.hs).support : Set z.I))

end
section
open scoped TensorProduct
structure JBTensorFormsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  B : LinearMap.BilinForm ℝ E
  C : LinearMap.BilinForm ℝ E
  x : E
  y : E
  u : E
  v : E
  a : ℂ
  b : ℂ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTensorFormsValueOf (z : JBTensorFormsOf E) : ℝ :=
  LinearMap.BilinForm.tmul z.B z.C (z.x ⊗ₜ[ℝ] z.y) (z.u ⊗ₜ[ℝ] z.v)
noncomputable abbrev JBTensorFormsProductOf (z : JBTensorFormsOf E) : ℝ :=
  z.C z.y z.v * z.B z.x z.u
noncomputable abbrev JBTensorFormsMapOf (z : JBTensorFormsOf E) : Prop :=
  LinearMap.BilinMap.tmul z.B z.C (z.x ⊗ₜ[ℝ] z.y) (z.u ⊗ₜ[ℝ] z.v) = z.B z.x z.u ⊗ₜ[ℝ] z.C z.y z.v
noncomputable abbrev JBTensorFormsDistributionOf (z : JBTensorFormsOf E) : Prop :=
  LinearMap.BilinMap.tensorDistrib ℝ ℝ (z.B ⊗ₜ[ℝ] z.C) = LinearMap.BilinMap.tmul z.B z.C
noncomputable abbrev JBTensorFormsExtensionOf (z : JBTensorFormsOf E) : Prop :=
  LinearMap.BilinMap.baseChange ℂ z.B (z.a ⊗ₜ[ℝ] z.x) (z.b ⊗ₜ[ℝ] z.u) = (z.a * z.b) ⊗ₜ[ℝ] z.B z.x z.u
noncomputable abbrev JBTensorFormsScalarOf (z : JBTensorFormsOf E) : Prop :=
  LinearMap.BilinForm.baseChange ℂ z.B (z.a ⊗ₜ[ℝ] z.x) (z.b ⊗ₜ[ℝ] z.u) = z.B z.x z.u • (z.a * z.b)

end
section
structure JBModularBasisOf where
  G : Type
  [ag : AddCommGroup G]
  I : Type
  i : I
  b : Module.Basis I ℤ G
  n : ℕ
  [nz : NeZero n]
  f : ModN G n →ₗ[ZMod n] ZMod n
  g : ModN G n →+ ZMod n
  x : G
noncomputable abbrev JBModularBasisValueOf (z : JBModularBasisOf) : ℝ :=
  let _ := z.ag
  let _ := z.nz
  ((z.f (ModN.basis z.b z.i)).val : ℝ)
noncomputable abbrev JBModularBasisBaseOf (z : JBModularBasisOf) : ℝ :=
  let _ := z.ag
  let _ := z.nz
  ((z.f (ModN.mkQ z.n (z.b z.i))).val : ℝ)
noncomputable abbrev JBModularBasisBasisOf (z : JBModularBasisOf) : Prop :=
  let _ := z.ag
  let _ := z.nz
  ModN.basis (n := z.n) z.b z.i = ModN.mkQ z.n (z.b z.i)
noncomputable abbrev JBModularBasisAddOf (z : JBModularBasisOf) : Prop :=
  let _ := z.ag
  let _ := z.nz
  (ModN.liftEquiv z.g).val z.x = z.g (ModN.mkQ z.n z.x)
noncomputable abbrev JBModularBasisLinOf (z : JBModularBasisOf) : Prop :=
  let _ := z.ag
  let _ := z.nz
  (ModN.liftEquiv' z.f).val z.x = z.f (ModN.mkQ z.n z.x)
noncomputable abbrev JBModularBasisTorsionOf (z : JBModularBasisOf) : Prop :=
  let _ := z.ag
  let _ := z.nz
  ∀ x, z.n • (ModN.liftEquiv z.g).val x = 0

end
section
open scoped TensorProduct
structure JBTensorLimitOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  G : ℕ → Type
  [ag : ∀ i, AddCommGroup (G i)]
  [mo : ∀ i, Module ℝ (G i)]
  f : ∀ i j, i ≤ j → G i →ₗ[ℝ] G j
  [ds : DirectedSystem G (f · · ·)]
  i : ℕ
  x : G i
  y : E
  φ : Module.Dual ℝ ((Module.DirectLimit G f) ⊗[ℝ] E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTensorLimitValueOf (z : JBTensorLimitOf E) : ℝ :=
  let _ := z.ag
  let _ := z.mo
  z.φ (TensorProduct.fromDirectLimit z.f E (TensorProduct.toDirectLimit z.f E (Module.DirectLimit.of ℝ ℕ z.G z.f z.i z.x ⊗ₜ[ℝ] z.y)))
noncomputable abbrev JBTensorLimitBaseOf (z : JBTensorLimitOf E) : ℝ :=
  let _ := z.ag
  let _ := z.mo
  z.φ (Module.DirectLimit.of ℝ ℕ z.G z.f z.i z.x ⊗ₜ[ℝ] z.y)
noncomputable abbrev JBTensorLimitForwardOf (z : JBTensorLimitOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  (TensorProduct.directLimitLeft z.f E).toLinearMap = TensorProduct.toDirectLimit z.f E
noncomputable abbrev JBTensorLimitReverseOf (z : JBTensorLimitOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  (TensorProduct.directLimitLeft z.f E).symm.toLinearMap = TensorProduct.fromDirectLimit z.f E
noncomputable abbrev JBTensorLimitRightOf (z : JBTensorLimitOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  (TensorProduct.directLimitRight z.f E) (z.y ⊗ₜ[ℝ] Module.DirectLimit.of ℝ ℕ z.G z.f z.i z.x) = Module.DirectLimit.of _ _ _ _ z.i (z.y ⊗ₜ[ℝ] z.x)
noncomputable abbrev JBTensorLimitBackOf (z : JBTensorLimitOf E) : Prop :=
  let _ := z.ag
  let _ := z.mo
  (TensorProduct.directLimitRight z.f E).symm ((TensorProduct.directLimitRight z.f E) (z.y ⊗ₜ[ℝ] Module.DirectLimit.of ℝ ℕ z.G z.f z.i z.x)) = (z.y ⊗ₜ[ℝ] Module.DirectLimit.of ℝ ℕ z.G z.f z.i z.x)

end
section
structure JBBasisSignsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [ne : Nonempty I]
  card : Fintype.card I = Module.finrank ℝ E
  b : Module.Basis I ℝ E
  o : Orientation ℝ E I
  e : Equiv.Perm I
  v : I → E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBasisSignsValueOf (z : JBBasisSignsOf E) : ℝ :=
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  |(z.b.adjustToOrientation z.o).det z.v|
noncomputable abbrev JBBasisSignsBaseOf (z : JBBasisSignsOf E) : ℝ :=
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  |z.b.det z.v|
noncomputable abbrev JBBasisSignsAdjustOf (z : JBBasisSignsOf E) : Prop :=
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  (z.b.adjustToOrientation z.o).orientation = z.o
noncomputable abbrev JBBasisSignsChooseOf (z : JBBasisSignsOf E) : Prop :=
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  (z.o.someBasis z.card).orientation = z.o
noncomputable abbrev JBBasisSignsReindexOf (z : JBBasisSignsOf E) : Prop :=
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  (z.b.reindex z.e).orientation = Orientation.reindex ℝ E z.e z.b.orientation
noncomputable abbrev JBBasisSignsUndoOf (z : JBBasisSignsOf E) : Prop :=
  let _ := z.fd
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  (Orientation.reindex ℝ E z.e).symm (Orientation.reindex ℝ E z.e z.o) = z.o

end
section
structure JBRayTransportOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : E ≃ₗ[ℝ] E
  x : E
  hx : x ≠ 0
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRayTransportValueOf (z : JBRayTransportOf E) : E :=
  (RayVector.mapLinearEquiv z.e ⟨z.x, z.hx⟩).val
noncomputable abbrev JBRayTransportBaseOf (z : JBRayTransportOf E) : E :=
  z.e z.x
noncomputable abbrev JBRayTransportNonzeroOf (z : JBRayTransportOf E) : Prop :=
  (RayVector.mapLinearEquiv z.e ⟨z.x, z.hx⟩).val ≠ 0
noncomputable abbrev JBRayTransportRayOf (z : JBRayTransportOf E) : Prop :=
  Module.Ray.map z.e (rayOfNeZero ℝ z.x z.hx) = rayOfNeZero ℝ (z.e z.x) (z.e.map_ne_zero_iff.mpr z.hx)
noncomputable abbrev JBRayTransportInverseOf (z : JBRayTransportOf E) : Prop :=
  (Module.Ray.map z.e).symm = Module.Ray.map z.e.symm
noncomputable abbrev JBRayTransportActionOf (z : JBRayTransportOf E) : Prop :=
  (⟦(z.e • rayOfNeZero ℝ z.x z.hx).someRayVector⟧ : Module.Ray ℝ E) = Module.Ray.map z.e (rayOfNeZero ℝ z.x z.hx)

end
section
open scoped TensorProduct
structure JBPowerPairOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  x : Fin n → E
  f : Fin n → Module.Dual ℝ E
  r : ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBPowerPairValueOf (z : JBPowerPairOf E) : ℝ :=
  TensorPower.pairingDual ℝ E z.n (PiTensorProduct.tprod ℝ z.f) (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBPowerPairBaseOf (z : JBPowerPairOf E) : ℝ :=
  ∏ i, z.f i (z.x i)
noncomputable abbrev JBPowerPairMultiOf (z : JBPowerPairOf E) : Prop :=
  TensorPower.multilinearMapToDual ℝ E z.n z.f (PiTensorProduct.tprod ℝ z.x) = ∏ i, z.f i (z.x i)
noncomputable abbrev JBPowerPairScaleOf (z : JBPowerPairOf E) : Prop :=
  TensorPower.cast ℝ E (zero_add z.n) (TensorPower.mulEquiv ((TensorPower.algebraMap₀ z.r : TensorPower ℝ 0 E) ⊗ₜ[ℝ] (PiTensorProduct.tprod ℝ z.x))) = z.r • (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBPowerPairBackOf (z : JBPowerPairOf E) : Prop :=
  TensorPower.algebraMap₀.symm (TensorPower.algebraMap₀ z.r : TensorPower ℝ 0 E) = z.r

end
section
structure JBDualProductsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Q : QuadraticForm ℝ E
  e : E ≃ₗ[ℝ] E
  x : E
  y : E
  f : Module.Dual ℝ E
  g : Module.Dual ℝ (E × E)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBDualProductsValueOf (z : JBDualProductsOf E) : ℝ :=
  QuadraticForm.dualProd ℝ E ((QuadraticForm.dualProdIsometry z.e) (z.f, z.x))
noncomputable abbrev JBDualProductsBaseOf (z : JBDualProductsOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBDualProductsVectorOf (z : JBDualProductsOf E) : Prop :=
  ((QuadraticForm.dualProdIsometry z.e) (z.f, z.x)).2 = z.e z.x
noncomputable abbrev JBDualProductsDiffOf (z : JBDualProductsOf E) : Prop :=
  QuadraticForm.dualProd ℝ E (z.Q.toDualProd (z.x, z.y)) = (z.Q.prod (-z.Q)) (z.x, z.y)
noncomputable abbrev JBDualProductsSubtractOf (z : JBDualProductsOf E) : Prop :=
  (z.Q.toDualProd (z.x, z.y)).2 = z.x - z.y
noncomputable abbrev JBDualProductsProductOf (z : JBDualProductsOf E) : Prop :=
  ((QuadraticForm.dualProd ℝ E).prod (QuadraticForm.dualProd ℝ E)) ((QuadraticForm.dualProdProdIsometry (R := ℝ) (M := E) (N := E)) (z.g, (z.x, z.y))) = z.g (z.x, z.y)

end
section
structure JBTriangularFormOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  [lo : LinearOrder I]
  b : Module.Basis I ℝ E
  Q : QuadraticForm ℝ E
  N : Submodule ℝ E
  h : N ≤ Q.radical
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTriangularFormValueOf (z : JBTriangularFormOf E) : ℝ :=
  z.Q.lift z.N z.h (Submodule.Quotient.mk z.x)
noncomputable abbrev JBTriangularFormBaseOf (z : JBTriangularFormOf E) : ℝ :=
  z.Q z.x
noncomputable abbrev JBTriangularFormZeroOf (z : JBTriangularFormOf E) : Prop :=
  z.Q.lift z.N z.h 0 = 0
noncomputable abbrev JBTriangularFormLiftOf (z : JBTriangularFormOf E) : Prop :=
  let _ := z.lo
  (z.Q.toBilin z.b).toQuadraticMap = z.Q
noncomputable abbrev JBTriangularFormLinearOf (z : JBTriangularFormOf E) : Prop :=
  let _ := z.lo
  QuadraticMap.toBilinHom ℝ z.b z.Q = z.Q.toBilin z.b
noncomputable abbrev JBTriangularFormSumOf (z : JBTriangularFormOf E) : Prop :=
  let _ := z.lo
  (z.Q + z.Q).toBilin z.b = z.Q.toBilin z.b + z.Q.toBilin z.b

end
section
structure JBFiniteTensorOf (K : Type) [Field K] where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [dk : DecidableEq K]
  J : I → Type
  [dj : ∀ i, DecidableEq (J i)]
  p : ∀ i, J i
  f : ∀ i, J i →₀ K
  g : ∀ i, Π₀ _ : J i, K
variable {K : Type} [Field K]
noncomputable abbrev JBFiniteTensorValueOf (z : JBFiniteTensorOf K) : K :=
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  PiTensorProduct.ofFinsuppEquiv' (PiTensorProduct.tprod K z.f) z.p
noncomputable abbrev JBFiniteTensorBaseOf (z : JBFiniteTensorOf K) : K :=
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  ∏ i, z.f i (z.p i)
noncomputable abbrev JBFiniteTensorImageOf (z : JBFiniteTensorOf K) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  PiTensorProduct.ofFinsuppEquiv (PiTensorProduct.tprod K z.f) z.p = PiTensorProduct.tprod K (fun i => z.f i (z.p i))
noncomputable abbrev JBFiniteTensorDependentOf (z : JBFiniteTensorOf K) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  PiTensorProduct.ofDFinsuppEquiv (M := fun _ _ => K) (PiTensorProduct.tprod K z.g) z.p = PiTensorProduct.tprod K (fun i => z.g i (z.p i))
noncomputable abbrev JBFiniteTensorSumOf (z : JBFiniteTensorOf K) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.dk
  let _ := z.dj
  PiTensorProduct.ofDirectSumEquiv (M := fun _ _ => K) (PiTensorProduct.tprod K z.g) z.p = PiTensorProduct.tprod K (fun i => z.g i (z.p i))

end
section
open scoped TensorProduct
structure JBIndexedBasisOf (K : Type) [Field K] where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  J : I → Type
  M : I → Type
  [ag : ∀ i, AddCommGroup (M i)]
  [mo : ∀ i, Module K (M i)]
  b : ∀ i, Module.Basis (J i) K (M i)
  p : ∀ i, J i
  x : ∀ i, M i
  i : I
variable {K : Type} [Field K]
noncomputable abbrev JBIndexedBasisValueOf (z : JBIndexedBasisOf K) : K :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.di
  let _ := z.fi
  (Basis.piTensorProduct z.b).repr (PiTensorProduct.tprod K z.x) z.p
noncomputable abbrev JBIndexedBasisBaseOf (z : JBIndexedBasisOf K) : K :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.di
  let _ := z.fi
  ∏ i, (z.b i).repr (z.x i) (z.p i)
noncomputable abbrev JBIndexedBasisPureOf (z : JBIndexedBasisOf K) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.di
  let _ := z.fi
  Basis.piTensorProduct z.b z.p = PiTensorProduct.tprod K (fun i => z.b i (z.p i))
noncomputable abbrev JBIndexedBasisSplitOf (z : JBIndexedBasisOf K) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.di
  let _ := z.fi
  PiTensorProduct.equivPiTensorComplSingletonTensor K z.M z.i (PiTensorProduct.tprod K z.x) = (PiTensorProduct.tprod K (fun i : ({z.i}ᶜ : Set z.I) => z.x i)) ⊗ₜ[K] z.x z.i
noncomputable abbrev JBIndexedBasisRecoverOf (z : JBIndexedBasisOf K) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.di
  let _ := z.fi
  (PiTensorProduct.equivPiTensorComplSingletonTensor K z.M z.i).symm (PiTensorProduct.equivPiTensorComplSingletonTensor K z.M z.i (PiTensorProduct.tprod K z.x)) = (PiTensorProduct.tprod K z.x)

end
section
structure JBMultilinearImageOf (K : Type) [Field K] where
  I : Type
  [ne : Nonempty I]
  M : I → Type
  [ag : ∀ i, AddCommGroup (M i)]
  [mo : ∀ i, Module K (M i)]
  S : ∀ i, Submodule K (M i)
  f : MultilinearMap K M K
  x : ∀ i, M i
  h : ∀ i, x i ∈ S i
  r : K
variable {K : Type} [Field K]
noncomputable abbrev JBMultilinearImageValueOf (z : JBMultilinearImageOf K) : Set K :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  (z.f.map z.S : Set K)
noncomputable abbrev JBMultilinearImageBaseOf (z : JBMultilinearImageOf K) : Set K :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  z.f '' {x | ∀ i, x i ∈ z.S i}
noncomputable abbrev JBMultilinearImageMemberOf (z : JBMultilinearImageOf K) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  z.f z.x ∈ z.f.map z.S
noncomputable abbrev JBMultilinearImageScaleOf (z : JBMultilinearImageOf K) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  z.r • z.f z.x ∈ z.f.map z.S
noncomputable abbrev JBMultilinearImageFullOf (z : JBMultilinearImageOf K) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  (z.f.map fun _ => ⊤) = z.f.range
noncomputable abbrev JBMultilinearImageRangeOf (z : JBMultilinearImageOf K) : Prop :=
  let _ := z.ag
  let _ := z.mo
  let _ := z.ne
  z.f z.x ∈ z.f.range

end
section
structure JBSubspaceAdjunctionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  S : AffineSubspace ℝ E
  T : AffineSubspace ℝ E
  h : S = T
  x : S
  e : E ≃ᵃ[ℝ] E
  A : Set E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSubspaceAdjunctionValueOf (z : JBSubspaceAdjunctionOf E) : E :=
  let _ : Nonempty z.S := ⟨z.x⟩
  (z.e.affineSubspaceMap z.S z.x).val
noncomputable abbrev JBSubspaceAdjunctionImageOf (z : JBSubspaceAdjunctionOf E) : E :=
  z.e z.x
noncomputable abbrev JBSubspaceAdjunctionChangeOf (z : JBSubspaceAdjunctionOf E) : Prop :=
  let _ : Nonempty z.S := ⟨z.x⟩
  let _ : Nonempty z.T := z.h ▸ (⟨z.x⟩ : Nonempty z.S)
  (AffineEquiv.ofEq z.S z.T z.h z.x).val = z.x.val
noncomputable abbrev JBSubspaceAdjunctionReturnOf (z : JBSubspaceAdjunctionOf E) : Prop :=
  (z.S.map z.e.toAffineMap).comap z.e.toAffineMap = z.S
noncomputable abbrev JBSubspaceAdjunctionAffineOf (z : JBSubspaceAdjunctionOf E) : Prop :=
  affineSpan ℝ z.A ≤ z.S ↔ z.A ⊆ z.S
noncomputable abbrev JBSubspaceAdjunctionLinearOf (z : JBSubspaceAdjunctionOf E) : Prop :=
  Submodule.span ℝ z.A ≤ z.S.direction ↔ z.A ⊆ z.S.direction

end
section
structure JBProjectiveUnitsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : {v : E // v ≠ 0}
  p : Projectivization ℝ E
  A : Set (Projectivization ℝ E)
  S : Projectivization.Subspace ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBProjectiveUnitsValueOf (z : JBProjectiveUnitsOf E) : E :=
  ((Projectivization.nonZeroEquivProjectivizationProdUnits ℝ E).symm ((Projectivization.nonZeroEquivProjectivizationProdUnits ℝ E) z.x)).val
noncomputable abbrev JBProjectiveUnitsBaseOf (z : JBProjectiveUnitsOf E) : E :=
  z.x.val
noncomputable abbrev JBProjectiveUnitsUnitOf (z : JBProjectiveUnitsOf E) : Prop :=
  (((Projectivization.nonZeroEquivProjectivizationProdUnits ℝ E) z.x).2 : ℝ) ≠ 0
noncomputable abbrev JBProjectiveUnitsQuotientOf (z : JBProjectiveUnitsOf E) : Prop :=
  (Projectivization.equivQuotientOrbitRel ℝ E).symm ((Projectivization.equivQuotientOrbitRel ℝ E) z.p) = z.p
noncomputable abbrev JBProjectiveUnitsSpanOf (z : JBProjectiveUnitsOf E) : Prop :=
  Projectivization.Subspace.span z.A ≤ z.S ↔ z.A ⊆ z.S
noncomputable abbrev JBProjectiveUnitsClosureOf (z : JBProjectiveUnitsOf E) : Prop :=
  z.A ⊆ Projectivization.Subspace.span z.A

end
section
structure JBRegularFigureOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  s : Affine.Simplex ℝ E n
  h : s.Regular
  i : Fin (n+1)
  e : Equiv.Perm (Fin (n+1))
  I : Set ℝ
  w : Fin (n+1) → ℝ
  hw : ∑ i, w i = 1
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRegularFigureValueOf (z : JBRegularFigureOf E) : Set E :=
  (z.s.reindex z.e).setInterior z.I
noncomputable abbrev JBRegularFigureBaseOf (z : JBRegularFigureOf E) : Set E :=
  z.s.setInterior z.I
noncomputable abbrev JBRegularFigureMemberOf (z : JBRegularFigureOf E) : Prop :=
  Finset.univ.affineCombination ℝ z.s.points z.w ∈ z.s.setInterior z.I ↔ ∀ i, z.w i ∈ z.I
noncomputable abbrev JBRegularFigureRegularOf (z : JBRegularFigureOf E) : Prop :=
  (z.s.reindex z.e).Regular
noncomputable abbrev JBRegularFigureEquilateralOf (z : JBRegularFigureOf E) : Prop :=
  z.s.Equilateral
noncomputable abbrev JBRegularFigureFaceOf (z : JBRegularFigureOf E) : Prop :=
  z.s.face (Finset.card_singleton z.i) = Affine.Simplex.mkOfPoint ℝ (z.s.points z.i)

end
section
structure JBMatrixIdealTestOf (R : Type) [Ring R] where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  [ne : Nonempty I]
  i : I
  j : I
  J : TwoSidedIdeal (Matrix I I R)
  A : TwoSidedIdeal R
  B : TwoSidedIdeal R
  c : RingCon (Matrix I I R)
  x : R
  y : R
variable {R : Type} [Ring R]
noncomputable abbrev JBMatrixIdealTestValueOf (z : JBMatrixIdealTestOf R) : Set R :=
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  ((TwoSidedIdeal.equivMatrix (R := R) (n := z.I)).symm z.J : Set R)
noncomputable abbrev JBMatrixIdealTestBaseOf (z : JBMatrixIdealTestOf R) : Set R :=
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  {M z.i z.j | M ∈ z.J}
noncomputable abbrev JBMatrixIdealTestOrderOf (z : JBMatrixIdealTestOf R) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  (TwoSidedIdeal.orderIsoMatrix (R := R) (n := z.I)) z.A ≤ (TwoSidedIdeal.orderIsoMatrix (R := R) (n := z.I)) z.B ↔ z.A ≤ z.B
noncomputable abbrev JBMatrixIdealTestRecoverOf (z : JBMatrixIdealTestOf R) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  (TwoSidedIdeal.equivMatrix (R := R) (n := z.I)) ((TwoSidedIdeal.equivMatrix (R := R) (n := z.I)).symm z.J) = z.J
noncomputable abbrev JBMatrixIdealTestRelOf (z : JBMatrixIdealTestOf R) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  z.c.ofMatrix z.x z.y ↔ z.c (Matrix.single z.i z.j z.x) (Matrix.single z.i z.j z.y)
noncomputable abbrev JBMatrixIdealTestMatrixOf (z : JBMatrixIdealTestOf R) : Prop :=
  let _ := z.fi
  let _ := z.di
  let _ := z.ne
  z.c.ofMatrix.matrix z.I = z.c

end
section
structure JBQuotientSwapOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  [fd : FiniteDimensional ℝ E]
  p : Submodule ℝ E
  q : Submodule ℝ E
  s : Submodule ℝ E
  f : p ≃ₗ[ℝ] q
  e : E ≃ₗ[ℝ] E
  h : (E ⧸ p) ≃ₗ[ℝ] s
  v : E ⧸ p
  x : p
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBQuotientSwapValueOf (z : JBQuotientSwapOf E) : E :=
  let _ := z.fd
  ((FiniteDimensional.LinearEquiv.quotEquivOfQuotEquiv z.h) ((FiniteDimensional.LinearEquiv.quotEquivOfQuotEquiv z.h).symm z.x)).val
noncomputable abbrev JBQuotientSwapBaseOf (z : JBQuotientSwapOf E) : E :=
  z.x.val
noncomputable abbrev JBQuotientSwapQuotOf (z : JBQuotientSwapOf E) : Prop :=
  let _ := z.fd
  (FiniteDimensional.LinearEquiv.quotEquivOfEquiv z.f z.e).symm ((FiniteDimensional.LinearEquiv.quotEquivOfEquiv z.f z.e) z.v) = z.v
noncomputable abbrev JBQuotientSwapZeroOf (z : JBQuotientSwapOf E) : Prop :=
  let _ := z.fd
  (FiniteDimensional.LinearEquiv.quotEquivOfQuotEquiv z.h) 0 = 0
noncomputable abbrev JBQuotientSwapAnnihilatorOf (z : JBQuotientSwapOf E) : Prop :=
  z.q.dualAnnihilator ≤ z.p.dualAnnihilator ↔ z.p ≤ z.q

end
section
structure JBLinearTransportCheckOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : E ≃ₗ[ℝ] E
  g : LinearMap.GeneralLinearGroup ℝ E
  B : LinearMap.BilinMap ℝ E E
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBLinearTransportCheckValueOf (z : JBLinearTransportCheckOf E) : E :=
  ((LinearMap.GeneralLinearGroup.congrLinearEquiv z.e) z.g).toLinearEquiv z.x
noncomputable abbrev JBLinearTransportCheckImageOf (z : JBLinearTransportCheckOf E) : E :=
  z.e (z.g.toLinearEquiv (z.e.symm z.x))
noncomputable abbrev JBLinearTransportCheckReverseOf (z : JBLinearTransportCheckOf E) : Prop :=
  (LinearMap.GeneralLinearGroup.congrLinearEquiv z.e).symm ((LinearMap.GeneralLinearGroup.congrLinearEquiv z.e) z.g) = z.g
noncomputable abbrev JBLinearTransportCheckBilinearOf (z : JBLinearTransportCheckOf E) : Prop :=
  (LinearEquiv.congrRight₂ (M := E) z.e) z.B z.x z.y = z.e (z.B z.x z.y)
noncomputable abbrev JBLinearTransportCheckReturnOf (z : JBLinearTransportCheckOf E) : Prop :=
  (LinearEquiv.congrRight₂ (M := E) z.e).symm ((LinearEquiv.congrRight₂ (M := E) z.e) z.B) = z.B
noncomputable abbrev JBLinearTransportCheckAddOf (z : JBLinearTransportCheckOf E) : Prop :=
  (LinearEquiv.congrRight₂ (M := E) z.e) (z.B + z.B) = (LinearEquiv.congrRight₂ (M := E) z.e) z.B + (LinearEquiv.congrRight₂ (M := E) z.e) z.B

end
section
structure JBSymGeneratorsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  b : Module.Basis I ℝ E
  i : I
  x : E
  y : E
  f : Module.Dual ℝ E
  A : Type
  [ac : CommRing A]
  [al : Algebra ℝ A]
  u : E →ₗ[ℝ] A
  h : IsSymmetricAlgebra u
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSymGeneratorsValueOf (z : JBSymGeneratorsOf E) : ℝ :=
  SymmetricAlgebra.lift z.f (SymmetricAlgebra.ι ℝ E z.x)
noncomputable abbrev JBSymGeneratorsBaseOf (z : JBSymGeneratorsOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBSymGeneratorsCommutesOf (z : JBSymGeneratorsOf E) : Prop :=
  TensorAlgebra.SymRel ℝ E (TensorAlgebra.ι ℝ z.x * TensorAlgebra.ι ℝ z.y) (TensorAlgebra.ι ℝ z.y * TensorAlgebra.ι ℝ z.x)
noncomputable abbrev JBSymGeneratorsModelOf (z : JBSymGeneratorsOf E) : Prop :=
  let _ := z.ac
  let _ := z.al
  z.h.equiv (SymmetricAlgebra.ι ℝ E z.x) = z.u z.x
noncomputable abbrev JBSymGeneratorsVariableOf (z : JBSymGeneratorsOf E) : Prop :=
  SymmetricAlgebra.equivMvPolynomial z.b (SymmetricAlgebra.ι ℝ E (z.b z.i)) = MvPolynomial.X z.i
noncomputable abbrev JBSymGeneratorsRecoverOf (z : JBSymGeneratorsOf E) : Prop :=
  (SymmetricAlgebra.equivMvPolynomial z.b).symm (MvPolynomial.X z.i) = SymmetricAlgebra.ι ℝ E (z.b z.i)

end
section
structure JBCliffordUnitsOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Q : QuadraticForm ℝ E
  p : pinGroup Q
  s : spinGroup Q
  f : Module.Dual ℝ (CliffordAlgebra Q)
  x : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBCliffordUnitsValueOf (z : JBCliffordUnitsOf E) : ℝ :=
  z.f (pinGroup.toUnits z.p).val
noncomputable abbrev JBCliffordUnitsBaseOf (z : JBCliffordUnitsOf E) : ℝ :=
  z.f (z.p : CliffordAlgebra z.Q)
noncomputable abbrev JBCliffordUnitsSpinOf (z : JBCliffordUnitsOf E) : Prop :=
  (spinGroup.toUnits z.s).val = (z.s : CliffordAlgebra z.Q)
noncomputable abbrev JBCliffordUnitsMulOf (z : JBCliffordUnitsOf E) : Prop :=
  spinGroup.toUnits (z.s * z.s) = spinGroup.toUnits z.s * spinGroup.toUnits z.s
noncomputable abbrev JBCliffordUnitsSquareOf (z : JBCliffordUnitsOf E) : Prop :=
  CliffordAlgebra.GradedAlgebra.ι z.Q z.x * CliffordAlgebra.GradedAlgebra.ι z.Q z.x = algebraMap ℝ _ (z.Q z.x)
noncomputable abbrev JBCliffordUnitsEvenOf (z : JBCliffordUnitsOf E) : Prop :=
  CliffordAlgebra.even.lift.aux (CliffordAlgebra.even.ι z.Q) ((CliffordAlgebra.even.ι z.Q).bilin z.x z.x) = (CliffordAlgebra.even.ι z.Q).bilin z.x z.x

end
section
structure JBUnitaryChartOf where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  U : Matrix.unitaryGroup I ℂ
  V : Matrix.unitaryGroup I ℂ
  i : I
  j : I
  x : I → ℂ
noncomputable abbrev JBUnitaryChartValueOf (z : JBUnitaryChartOf) : ℂ :=
  let _ := z.fi
  let _ := z.di
  (Matrix.UnitaryGroup.embeddingGL z.U).val z.x z.i
noncomputable abbrev JBUnitaryChartDirectOf (z : JBUnitaryChartOf) : ℂ :=
  let _ := z.fi
  let _ := z.di
  (Matrix.UnitaryGroup.toGL z.U).val z.x z.i
noncomputable abbrev JBUnitaryChartMulOf (z : JBUnitaryChartOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  Matrix.UnitaryGroup.toGL (z.U * z.V) = Matrix.UnitaryGroup.toGL z.U * Matrix.UnitaryGroup.toGL z.V
noncomputable abbrev JBUnitaryChartAdjointOf (z : JBUnitaryChartOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  (Matrix.conjTransposeRingEquiv z.I ℂ (z.U : Matrix z.I z.I ℂ)).unop z.i z.j = star ((z.U : Matrix z.I z.I ℂ) z.j z.i)
noncomputable abbrev JBUnitaryChartConvOf (z : JBUnitaryChartOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  (WithConv.matrixToLin'StarAlgEquiv z.I z.I ℂ (WithConv.toConv (z.U : Matrix z.I z.I ℂ))).ofConv = Matrix.toLin' (z.U : Matrix z.I z.I ℂ)
noncomputable abbrev JBUnitaryChartRecoverOf (z : JBUnitaryChartOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  (WithConv.matrixToLin'StarAlgEquiv z.I z.I ℂ).symm (WithConv.matrixToLin'StarAlgEquiv z.I z.I ℂ (WithConv.toConv (z.U : Matrix z.I z.I ℂ))) = WithConv.toConv (z.U : Matrix z.I z.I ℂ)

end
section
structure JBIdealBasisOf (R : Type) [CommRing R] where
  [dom : IsDomain R]
  I : Type
  [fi : Fintype I]
  b : Module.Basis I ℤ R
  N : Ideal R
  hn : N ≠ ⊥
  i : Fin (Fintype.card I)
variable {R : Type} [CommRing R]
noncomputable abbrev JBIdealBasisValueOf (z : JBIdealBasisOf R) : R :=
  let _ := z.dom
  let _ := z.fi
  ((Ideal.smithNormalForm z.b z.N z.hn).bN z.i).val
noncomputable abbrev JBIdealBasisBaseOf (z : JBIdealBasisOf R) : R :=
  let _ := z.dom
  let _ := z.fi
  (Ideal.smithNormalForm z.b z.N z.hn).a z.i • (Ideal.smithNormalForm z.b z.N z.hn).bM ((Ideal.smithNormalForm z.b z.N z.hn).f z.i)
noncomputable abbrev JBIdealBasisRankOf (z : JBIdealBasisOf R) : Prop :=
  let _ := z.dom
  let _ := z.fi
  Module.finrank ℤ (z.N.restrictScalars ℤ) = Module.finrank ℤ R
noncomputable abbrev JBIdealBasisSubmoduleOf (z : JBIdealBasisOf R) : Prop :=
  let _ := z.dom
  let _ := z.fi
  (Ideal.smithNormalForm z.b z.N z.hn) = ((z.N.restrictScalars ℤ).smithNormalFormOfRankEq z.b (Ideal.finrank_eq_finrank z.b z.N z.hn))
noncomputable abbrev JBIdealBasisMembershipOf (z : JBIdealBasisOf R) : Prop :=
  let _ := z.dom
  let _ := z.fi
  (Ideal.smithNormalForm z.b z.N z.hn).a z.i • (Ideal.smithNormalForm z.b z.N z.hn).bM ((Ideal.smithNormalForm z.b z.N z.hn).f z.i) ∈ z.N

end
section
structure JBDualMatrixActionOf where
  I : Type
  [fi : Fintype I]
  [di : DecidableEq I]
  A : Matrix I I (DualNumber ℝ)
  i : I
  j : I
  x : I → ℝ
noncomputable abbrev JBDualMatrixActionValueOf (z : JBDualMatrixActionOf) : ℝ :=
  let _ := z.fi
  let _ := z.di
  (Matrix.dualNumberEquiv z.A).fst z.i z.j
noncomputable abbrev JBDualMatrixActionBaseOf (z : JBDualMatrixActionOf) : ℝ :=
  let _ := z.fi
  let _ := z.di
  (z.A z.i z.j).fst
noncomputable abbrev JBDualMatrixActionDualOf (z : JBDualMatrixActionOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  (Matrix.dualNumberEquiv z.A).snd z.i z.j = (z.A z.i z.j).snd
noncomputable abbrev JBDualMatrixActionApplyOf (z : JBDualMatrixActionOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  WithLp.ofLp (Matrix.toLpLin 2 2 (Matrix.dualNumberEquiv z.A).fst (WithLp.toLp 2 z.x)) = Matrix.toLin' (Matrix.dualNumberEquiv z.A).fst z.x
noncomputable abbrev JBDualMatrixActionEquivOf (z : JBDualMatrixActionOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  Matrix.toLpLinAlgEquiv 2 (Matrix.dualNumberEquiv z.A).fst = Matrix.toLpLin 2 2 (Matrix.dualNumberEquiv z.A).fst
noncomputable abbrev JBDualMatrixActionMulOf (z : JBDualMatrixActionOf) : Prop :=
  let _ := z.fi
  let _ := z.di
  Matrix.toLpLinAlgEquiv 2 ((Matrix.dualNumberEquiv z.A).fst * (Matrix.dualNumberEquiv z.A).snd) = Matrix.toLpLinAlgEquiv 2 (Matrix.dualNumberEquiv z.A).fst * Matrix.toLpLinAlgEquiv 2 (Matrix.dualNumberEquiv z.A).snd

end
section
structure JBFreeCoordinatesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : Option (Module.Free.ChooseBasisIndex ℝ E) → E
  i : Module.Free.ChooseBasisIndex ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBFreeCoordinatesValueOf (z : JBFreeCoordinatesOf E) : E :=
  (Module.Free.constr ℝ E E (S := ℝ)) ((LinearEquiv.piOptionEquivProd ℝ (ι := Module.Free.ChooseBasisIndex ℝ E) (M := fun _ => E)) z.f).2 ((Module.Free.chooseBasis ℝ E) z.i)
noncomputable abbrev JBFreeCoordinatesBaseOf (z : JBFreeCoordinatesOf E) : E :=
  z.f (some z.i)
noncomputable abbrev JBFreeCoordinatesExtraOf (z : JBFreeCoordinatesOf E) : Prop :=
  ((LinearEquiv.piOptionEquivProd ℝ (ι := Module.Free.ChooseBasisIndex ℝ E) (M := fun _ => E)) z.f).1 = z.f none
noncomputable abbrev JBFreeCoordinatesReturnOf (z : JBFreeCoordinatesOf E) : Prop :=
  (LinearEquiv.piOptionEquivProd ℝ (ι := Module.Free.ChooseBasisIndex ℝ E) (M := fun _ => E)).symm ((LinearEquiv.piOptionEquivProd ℝ (ι := Module.Free.ChooseBasisIndex ℝ E) (M := fun _ => E)) z.f) = z.f
noncomputable abbrev JBFreeCoordinatesRecoverOf (z : JBFreeCoordinatesOf E) : Prop :=
  (Module.Free.constr ℝ E E (S := ℝ)).symm ((Module.Free.constr ℝ E E (S := ℝ)) ((LinearEquiv.piOptionEquivProd ℝ (ι := Module.Free.ChooseBasisIndex ℝ E) (M := fun _ => E)) z.f).2) = ((LinearEquiv.piOptionEquivProd ℝ (ι := Module.Free.ChooseBasisIndex ℝ E) (M := fun _ => E)) z.f).2

end
section
structure JBTensorRelationOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
  u : E
  r : ℝ
  B : LinearMap.BilinForm ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBTensorRelationValueOf (z : JBTensorRelationOf E) : ℝ :=
  z.B (z.r • z.x) z.y
noncomputable abbrev JBTensorRelationBaseOf (z : JBTensorRelationOf E) : ℝ :=
  z.B z.x (z.r • z.y)
noncomputable abbrev JBTensorRelationBalancedOf (z : JBTensorRelationOf E) : Prop :=
  TensorProduct.Eqv ℝ E E (.of (z.r • z.x, z.y)) (.of (z.x, z.r • z.y))
noncomputable abbrev JBTensorRelationLeftOf (z : JBTensorRelationOf E) : Prop :=
  TensorProduct.Eqv ℝ E E (.of (z.x,z.y) + .of (z.u,z.y)) (.of (z.x + z.u,z.y))
noncomputable abbrev JBTensorRelationRightOf (z : JBTensorRelationOf E) : Prop :=
  TensorProduct.Eqv ℝ E E (.of (z.x,z.y) + .of (z.x,z.u)) (.of (z.x,z.y + z.u))
noncomputable abbrev JBTensorRelationZeroOf (z : JBTensorRelationOf E) : Prop :=
  TensorProduct.Eqv ℝ E E (.of (0,z.y)) 0

end
section
structure JBProjectiveLineOf (K : Type) [Field K] where
  p : Projectivization K (Fin 2 → K)
  g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K
  h : Matrix.ProjectiveSpecialLinearGroup (Fin 2) K
  f : Projectivization K (Fin 2 → K) → K
variable {K : Type} [Field K]
noncomputable abbrev JBProjectiveLineValueOf (z : JBProjectiveLineOf K) : K :=
  z.f (Projectivization.PSLAction.toPermHom z.g z.p)
noncomputable abbrev JBProjectiveLineBaseOf (z : JBProjectiveLineOf K) : K :=
  z.f (z.g • z.p)
noncomputable abbrev JBProjectiveLineMulOf (z : JBProjectiveLineOf K) : Prop :=
  Projectivization.PSLAction.toPermHom (z.g * z.h) = Projectivization.PSLAction.toPermHom z.g * Projectivization.PSLAction.toPermHom z.h
noncomputable abbrev JBProjectiveLineUnipotentOf (z : JBProjectiveLineOf K) : Prop :=
  (PSL2.Iwasawa (F := K)).T z.p = PSL.iwasawaT z.p
noncomputable abbrev JBProjectiveLineAbelianOf (z : JBProjectiveLineOf K) : Prop :=
  IsMulCommutative (PSL.iwasawaT z.p)
noncomputable abbrev JBProjectiveLineGenerateOf (_z : JBProjectiveLineOf K) : Prop :=
  iSup (PSL.iwasawaT (F := K) (ι := Fin 2)) = ⊤

end
section
open SignType
structure JBSignIsometryOf where
  I : Type
  [fi : Fintype I]
  w : I → ℝ
  B : LinearMap.BilinForm ℝ (I → ℝ)
  f : LinearMap.BilinForm.Isometry B B
  g : QuadraticMap.Isometry (QuadraticMap.weightedSumSquares ℝ w) (QuadraticMap.weightedSumSquares ℝ w)
  x : I → ℝ
  y : I → ℝ
noncomputable abbrev JBSignIsometryValueOf (z : JBSignIsometryOf) : ℝ :=
  let _ := z.fi
  QuadraticMap.weightedSumSquares ℝ (fun i => (sign (z.w i) : ℝ)) ((QuadraticForm.isometryEquivSignWeightedSumSquares z.w) z.x)
noncomputable abbrev JBSignIsometryBaseOf (z : JBSignIsometryOf) : ℝ :=
  let _ := z.fi
  QuadraticMap.weightedSumSquares ℝ z.w z.x
noncomputable abbrev JBSignIsometryReverseOf (z : JBSignIsometryOf) : Prop :=
  let _ := z.fi
  (QuadraticForm.isometryEquivSignWeightedSumSquares z.w).symm ((QuadraticForm.isometryEquivSignWeightedSumSquares z.w) z.x) = z.x
noncomputable abbrev JBSignIsometryBilinearOf (z : JBSignIsometryOf) : Prop :=
  z.B (LinearMap.BilinForm.Isometry.Simps.apply z.f z.x) (LinearMap.BilinForm.Isometry.Simps.apply z.f z.y) = z.B z.x z.y
noncomputable abbrev JBSignIsometryQuadraticOf (z : JBSignIsometryOf) : Prop :=
  let _ := z.fi
  QuadraticMap.weightedSumSquares ℝ z.w (QuadraticMap.Isometry.Simps.apply z.g z.y) = QuadraticMap.weightedSumSquares ℝ z.w z.y

end
section
structure JBQuiverTransposeOf where
  I : Type
  A : Matrix I I ℝ
  h : A.IsIrreducible
  i : I
  j : I
  k : I
  p : @Quiver.Path I A.toQuiver i j
  q : @Quiver.Path I A.toQuiver j k
noncomputable abbrev JBQuiverTransposeValueOf (z : JBQuiverTransposeOf) : ℝ :=
  let _ := z.A.transpose.toQuiver
  (((Matrix.transposePath (A := z.A) z.q).comp (Matrix.transposePath (A := z.A) z.p)).length : ℝ)
noncomputable abbrev JBQuiverTransposeBaseOf (z : JBQuiverTransposeOf) : ℝ :=
  let _ := z.A.transpose.toQuiver
  (((Matrix.transposePath (A := z.A) z.q).length + (Matrix.transposePath (A := z.A) z.p).length : ℕ) : ℝ)
noncomputable abbrev JBQuiverTransposeReverseOf (z : JBQuiverTransposeOf) : Prop :=
  Nonempty (@Quiver.Path z.I z.A.transpose.toQuiver z.j z.i)
noncomputable abbrev JBQuiverTransposeIrreducibleOf (z : JBQuiverTransposeOf) : Prop :=
  z.A.transpose.IsIrreducible
noncomputable abbrev JBQuiverTransposeEntryOf (z : JBQuiverTransposeOf) : Prop :=
  0 ≤ z.A.transpose z.j z.i

end
section
open scoped TensorProduct
structure JBShuffleCancelOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  I : Type
  J : Type
  [fa : Fintype I]
  [fb : Fintype J]
  [da : DecidableEq I]
  [db : DecidableEq J]
  a : AlternatingMap ℝ E ℝ I
  b : AlternatingMap ℝ E ℝ J
  σ : Equiv.Perm.ModSumCongr I J
  v : I ⊕ J → E
  i : I ⊕ J
  j : I ⊕ J
  h : v i = v j
  hij : i ≠ j
  f : Module.Dual ℝ (ℝ ⊗[ℝ] ℝ)
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBShuffleCancelValueOf (z : JBShuffleCancelOf E) : ℝ :=
  let _ := z.fa
  let _ := z.fb
  let _ := z.da
  let _ := z.db
  z.f ((AlternatingMap.domCoprod.summand z.a z.b z.σ z.v) + (AlternatingMap.domCoprod.summand z.a z.b (Equiv.swap z.i z.j • z.σ) z.v))
noncomputable abbrev JBShuffleCancelBaseOf (z : JBShuffleCancelOf E) : ℝ :=
  z.f 0
noncomputable abbrev JBShuffleCancelCancelOf (z : JBShuffleCancelOf E) : Prop :=
  let _ := z.fa
  let _ := z.fb
  let _ := z.da
  let _ := z.db
  (AlternatingMap.domCoprod.summand z.a z.b z.σ z.v) + (AlternatingMap.domCoprod.summand z.a z.b (Equiv.swap z.i z.j • z.σ) z.v) = 0
noncomputable abbrev JBShuffleCancelOppositeOf (z : JBShuffleCancelOf E) : Prop :=
  let _ := z.fa
  let _ := z.fb
  let _ := z.da
  let _ := z.db
  (AlternatingMap.domCoprod.summand z.a z.b z.σ z.v) = -(AlternatingMap.domCoprod.summand z.a z.b (Equiv.swap z.i z.j • z.σ) z.v)
noncomputable abbrev JBShuffleCancelFixedOf (z : JBShuffleCancelOf E) : Prop :=
  let _ := z.fa
  let _ := z.fb
  let _ := z.da
  let _ := z.db
  Equiv.swap z.i z.j • z.σ = z.σ → (AlternatingMap.domCoprod.summand z.a z.b z.σ z.v) = 0

end
section
open CategoryTheory QuadraticModuleCat.instMonoidalCategory
open scoped MonoidalCategory
structure JBQuadraticTensorCategoryOf where
  X : QuadraticModuleCat.{0} ℝ
  Y : QuadraticModuleCat.{0} ℝ
  U : QuadraticModuleCat.{0} ℝ
  V : QuadraticModuleCat.{0} ℝ
  f : X ⟶ U
  g : Y ⟶ V
  x : tensorObj X Y
noncomputable abbrev JBQuadraticTensorCategoryValueOf (z : JBQuadraticTensorCategoryOf) : ℝ :=
  (tensorObj z.U z.V).form ((tensorHom z.f z.g).toIsometry z.x)
noncomputable abbrev JBQuadraticTensorCategoryBaseOf (z : JBQuadraticTensorCategoryOf) : ℝ :=
  (tensorObj z.X z.Y).form z.x
noncomputable abbrev JBQuadraticTensorCategoryFormOf (z : JBQuadraticTensorCategoryOf) : Prop :=
  (tensorObj z.X z.Y).form = z.X.form.tmul z.Y.form
noncomputable abbrev JBQuadraticTensorCategoryMapOf (z : JBQuadraticTensorCategoryOf) : Prop :=
  (tensorHom z.f z.g).toIsometry = z.f.toIsometry.tmul z.g.toIsometry
noncomputable abbrev JBQuadraticTensorCategoryCatOf (z : JBQuadraticTensorCategoryOf) : Prop :=
  (z.f ⊗ₘ z.g) = tensorHom z.f z.g

end
section CoalgebraCoconeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoAlCoLeQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  I : Type
  [i : Leanify.Types.SmallCategory I]
  D : I ⥤ Comonad.Coalgebra T
  E : Cocone (D ⋙ T.forget)
  X : I
abbrev JFCoAlCoLeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoAlCoLeQData C
open Classical in
noncomputable abbrev JFCoAlCoLeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoAlCoLeQInputOf C) : Prop := letI := S.i; (Comonad.ForgetCreatesColimits'.newCocone S.D S.E).ι.app S.X = (S.D.obj S.X).a ≫ S.T.map (S.E.ι.app S.X)
end CoalgebraCoconeValues
section CostructuredOppositeMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoOpMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  A : CostructuredArrow F X
abbrev JFCoOpMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoOpMaVQData C
open Classical in
noncomputable abbrev JFCoOpMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoOpMaVQInputOf C) : Prop := letI := S.d; ((CostructuredArrow.toStructuredArrow S.F S.X).obj (op S.A)).hom = S.A.hom.op
end CostructuredOppositeMapValues
section CostructuredUnopMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoUnMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  A : CostructuredArrow F.op (op X)
abbrev JFCoUnMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoUnMaVQData C
open Classical in
noncomputable abbrev JFCoUnMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoUnMaVQInputOf C) : Prop := letI := S.d; ((CostructuredArrow.toStructuredArrow' S.F S.X).obj (op S.A)).hom = S.A.hom.unop
end CostructuredUnopMapValues
section CommaSecondProjectionCounits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSePrCQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : E ⥤ D
  X : E
  A : CostructuredArrow F (G.obj X)
abbrev JFCoSePrCQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSePrCQData C
open Classical in
noncomputable abbrev JFCoSePrCQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSePrCQInputOf C) : Prop := letI := S.d; letI := S.e; ((Comma.costructuredArrowSndAdjunction S.F S.G S.X).counit.app S.A).left = 𝟙 S.A.left
end CommaSecondProjectionCounits
section CostructuredGrothendieckMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoGrMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  Y : D
  f : X ⟶ Y
  A : CostructuredArrow F X
abbrev JFCoGrMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoGrMaVQData C
open Classical in
noncomputable abbrev JFCoGrMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGrMaVQInputOf C) : Prop := letI := S.d; (CostructuredArrow.mapCompιCompGrothendieckProj S.F S.f).hom.app S.A = 𝟙 S.A.left
end CostructuredGrothendieckMapValues
section CostructuredGrothendieckProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoGrPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : E ⥤ D
  X : E
  A : CostructuredArrow F (G.obj X)
abbrev JFCoGrPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoGrPrVQData C
open Classical in
noncomputable abbrev JFCoGrPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGrPrVQInputOf C) : Prop := letI := S.d; letI := S.e; (CostructuredArrow.ιCompGrothendieckPrecompFunctorToCommaCompFst S.F S.G S.X).hom.app S.A = 𝟙 S.A.left
end CostructuredGrothendieckProjectionValues
section EndomorphismProductValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnPrCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  f : CategoryTheory.End X
  g : CategoryTheory.End X
abbrev JFEnPrCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnPrCoVQData C
open Classical in
noncomputable abbrev JFEnPrCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnPrCoVQInputOf C) : Prop := CategoryTheory.End.asHom (S.f * S.g) = CategoryTheory.End.asHom S.g ≫ CategoryTheory.End.asHom S.f
end EndomorphismProductValues
section EndofunctorAlgebraComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnFnAlgebraVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  h : F ⊣ G
  X : Endofunctor.Algebra F
abbrev JFEnFnAlgebraVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnFnAlgebraVQData C
open Classical in
noncomputable abbrev JFEnFnAlgebraVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnFnAlgebraVQInputOf C) : Prop := ((Endofunctor.Adjunction.AlgCoalgEquiv.unitIso S.h).hom.app S.X).f = 𝟙 S.X.a
end EndofunctorAlgebraComparisonValues
section EndofunctorCoalgebraComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnFnCoalgebraVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  h : F ⊣ G
  X : Endofunctor.Coalgebra G
abbrev JFEnFnCoalgebraVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnFnCoalgebraVQData C
open Classical in
noncomputable abbrev JFEnFnCoalgebraVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnFnCoalgebraVQInputOf C) : Prop := ((Endofunctor.Adjunction.AlgCoalgEquiv.counitIso S.h).hom.app S.X).f = 𝟙 S.X.V
end EndofunctorCoalgebraComparisonValues
section RepresentableSliceYonedaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReSlYoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  X : Over A
  Y : CostructuredArrow yoneda A
abbrev JFReSlYoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReSlYoVQData C
open Classical in
noncomputable abbrev JFReSlYoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReSlYoVQInputOf C) : Prop := (CostructuredArrow.toOverCompYoneda S.A S.X).hom.app (op S.Y) = ((CostructuredArrow.toOverCompCoyoneda S.A).hom.app (op S.Y)).app S.X
end RepresentableSliceYonedaValues
section DoubleOppositeYonedaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDoOpYoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : op X ⟶ op Y
abbrev JFDoOpYoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDoOpYoVQData C
open Classical in
noncomputable abbrev JFDoOpYoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDoOpYoVQInputOf C) : Prop := (Coyoneda.objOpOp S.X).hom.app (op S.Y) S.f = S.f.unop
end DoubleOppositeYonedaValues
section EnrichedInverseTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnInTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : EnrichedCategory C D]
  E : Type
  [e : EnrichedCategory C E]
  F : EnrichedFunctor C D E
  G : EnrichedFunctor C D E
  i : F.forget ≅ G.forget
abbrev JFEnInTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnInTrVQData C
open Classical in
noncomputable abbrev JFEnInTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnInTrVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; (EnrichedFunctor.isoMk (F := S.F) (G := S.G) S.i).inv.out = S.i.inv
end EnrichedInverseTransformationValues
section EnrichedIdentityFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnIdFnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : EnrichedCategory C D]
  X : ForgetEnrichment C D
abbrev JFEnIdFnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnIdFnVQData C
open Classical in
noncomputable abbrev JFEnIdFnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnIdFnVQInputOf C) : Prop := letI := S.m; letI := S.d; (EnrichedFunctor.forgetId C S.D).hom.app S.X = 𝟙 S.X
end EnrichedIdentityFunctorValues
section EnrichedLeftUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnLeftUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : EnrichedCategory C D]
  E : Type
  [e : EnrichedCategory C E]
  F : EnrichedFunctor C D E
  X : ForgetEnrichment C D
abbrev JFEnLeftUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnLeftUnVQData C
open Classical in
noncomputable abbrev JFEnLeftUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnLeftUnVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; (EnrichedCat.leftUnitor S.F).hom.out.app S.X = 𝟙 (S.F.forget.obj S.X)
end EnrichedLeftUnitValues
section EnrichedRightUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnRightUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : EnrichedCategory C D]
  E : Type
  [e : EnrichedCategory C E]
  F : EnrichedFunctor C D E
  X : ForgetEnrichment C D
abbrev JFEnRightUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnRightUnVQData C
open Classical in
noncomputable abbrev JFEnRightUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnRightUnVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; (EnrichedCat.rightUnitor S.F).hom.out.app S.X = 𝟙 (S.F.forget.obj S.X)
end EnrichedRightUnitValues
section EnrichedLeftWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnLeWhVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : EnrichedCategory C D]
  E : Type
  [e : EnrichedCategory C E]
  J : Type
  [j : EnrichedCategory C J]
  F : EnrichedFunctor C D E
  G : EnrichedFunctor C E J
  H : EnrichedFunctor C E J
  a : G ⟶ H
abbrev JFEnLeWhVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnLeWhVQData C
open Classical in
noncomputable abbrev JFEnLeWhVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnLeWhVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; letI := S.j; (EnrichedCat.whiskerLeft S.F S.a).out = (S.F.forgetComp S.G).hom ≫ S.F.forget.whiskerLeft S.a.out ≫ (S.F.forgetComp S.H).inv
end EnrichedLeftWhiskerValues
section EnrichedRightWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnRiWhVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : EnrichedCategory C D]
  E : Type
  [e : EnrichedCategory C E]
  J : Type
  [j : EnrichedCategory C J]
  F : EnrichedFunctor C D E
  G : EnrichedFunctor C E J
  H : EnrichedFunctor C D E
  a : F ⟶ H
abbrev JFEnRiWhVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnRiWhVQData C
open Classical in
noncomputable abbrev JFEnRiWhVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnRiWhVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; letI := S.j; (EnrichedCat.whiskerRight S.a S.G).out = (S.F.forgetComp S.G).hom ≫ Functor.whiskerRight S.a.out S.G.forget ≫ (S.H.forgetComp S.G).inv
end EnrichedRightWhiskerValues
section EnrichedAssociatorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnAsCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : EnrichedCategory C D]
  E : Type
  [e : EnrichedCategory C E]
  J : Type
  [j : EnrichedCategory C J]
  F : EnrichedFunctor C D E
  G : EnrichedFunctor C E J
  K : Type
  [k : EnrichedCategory C K]
  H : EnrichedFunctor C J K
abbrev JFEnAsCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnAsCoVQData C
open Classical in
noncomputable abbrev JFEnAsCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnAsCoVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.e; letI := S.j; letI := S.k; (EnrichedCat.associator S.F S.G S.H).hom.out = (((S.F.comp C S.G).forgetComp S.H) ≪≫ Functor.isoWhiskerRight (S.F.forgetComp S.G) _ ≪≫ Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (S.G.forgetComp S.H).symm ≪≫ (S.F.forgetComp _).symm).hom
end EnrichedAssociatorValues
section EnrichedHomRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnHoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [a : EnrichedOrdinaryCategory C D]
  I : Type
  [i : Leanify.Types.SmallCategory I]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : I ⥤ D
  G : I ⥤ D
  H : J ⥤ I
  [p : Enriched.FunctorCategory.HasEnrichedHom C F G]
  [q : Enriched.FunctorCategory.HasEnrichedHom C (H ⋙ F) (H ⋙ G)]
abbrev JFEnHoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnHoReVQData C
open Classical in
noncomputable abbrev JFEnHoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnHoReVQInputOf C) : Prop := letI := S.m; letI := S.d; letI := S.a; letI := S.i; letI := S.j; letI := S.p; letI := S.q; Enriched.FunctorCategory.precompEnrichedHom C S.F S.G S.H = Enriched.FunctorCategory.precompEnrichedHom' C S.H (Iso.refl _) (Iso.refl _)
end EnrichedHomRestrictionValues
section AdjustedEquivalenceUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdEqUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  η : 𝟭 C ≅ F ⋙ G
  ε : G ⋙ F ≅ 𝟭 D
  X : C
abbrev JFAdEqUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdEqUnVQData C
open Classical in
noncomputable abbrev JFAdEqUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdEqUnVQInputOf C) : Prop := letI := S.d; S.F.map ((Equivalence.adjointifyη S.η S.ε).hom.app S.X) ≫ S.ε.hom.app (S.F.obj S.X) = 𝟙 _
end AdjustedEquivalenceUnitValues
section InverseEquivalenceFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInEqFnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  e : C ≌ D
abbrev JFInEqFnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInEqFnVQData C
open Classical in
noncomputable abbrev JFInEqFnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInEqFnVQInputOf C) : Prop := letI := S.d; Equivalence.inverseFunctorObj' S.e = (Equivalence.inverseFunctorObjIso S.e).unop.symm
end InverseEquivalenceFunctorValues
section EquivalenceIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqIsInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  e : C ≌ D
  f : C ≌ D
  i : e.functor ≅ f.functor
abbrev JFEqIsInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqIsInVQData C
open Classical in
noncomputable abbrev JFEqIsInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqIsInVQInputOf C) : Prop := letI := S.d; (Equivalence.mkIso (e := S.e) (f := S.f) S.i).inv = Equivalence.mkHom S.i.inv
end EquivalenceIsomorphismValues
section FactorisationProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFaPrMiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  P : Factorisation f
  Q : Factorisation f
  h : P ⟶ Q
abbrev JFFaPrMiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFaPrMiVQData C
open Classical in
noncomputable abbrev JFFaPrMiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFaPrMiVQInputOf C) : Prop := (Factorisation.forget (f := S.f)).map S.h = S.h.h
end FactorisationProjectionValues
section FilteredIsomorphismInverseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiIsInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  [i : Leanify.Types.SmallCategory I]
  F : FilteredObject C I
  G : FilteredObject C I
  e : F.X ≅ G.X
  a : ∀ X, F.filtration.obj X ≅ G.filtration.obj X
  w : ∀ X, (a X).hom ≫ G.filtration.ι.app X = F.filtration.ι.app X ≫ e.hom
abbrev JFFiIsInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiIsInVQData C
open Classical in
noncomputable abbrev JFFiIsInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiIsInVQInputOf C) : Prop := letI := S.i; (FilteredObject.forget (C := C) (I := S.I)).map (FilteredObject.isoMk (F := S.F) (G := S.G) S.e S.a S.w).inv = S.e.inv
end FilteredIsomorphismInverseValues
section FreeGroupoidFunctorRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGoFnRQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Groupoid.{0,0} D]
  F : C ⥤ D
abbrev JFFrGoFnRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGoFnRQData C
open Classical in
noncomputable abbrev JFFrGoFnRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGoFnRQInputOf C) : Prop := letI := S.d; let e := FreeGroupoid.functorEquiv (C := C) (D := S.D); e (e.symm S.F) = S.F
end FreeGroupoidFunctorRecovery
section FreeGroupoidLiftedIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGoLiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Groupoid.{0,0} D]
  F : FreeGroupoid C ⥤ D
  G : FreeGroupoid C ⥤ D
  i : FreeGroupoid.of C ⋙ F ≅ FreeGroupoid.of C ⋙ G
  X : C
abbrev JFFrGoLiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGoLiVQData C
open Classical in
noncomputable abbrev JFFrGoLiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGoLiVQInputOf C) : Prop := letI := S.d; (FreeGroupoid.liftNatIso S.F S.G S.i).hom.app (FreeGroupoid.mk S.X) = S.i.hom.app S.X
end FreeGroupoidLiftedIsoValues
section FreeGroupoidIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGoIdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : FreeGroupoid C
abbrev JFFrGoIdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGoIdVQData C
open Classical in
noncomputable abbrev JFFrGoIdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGoIdVQInputOf C) : Prop := (FreeGroupoid.mapId C).hom.app S.X = 𝟙 S.X
end FreeGroupoidIdentityValues
section FreeGroupoidCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGomapCompVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : D ⥤ E
  X : FreeGroupoid C
abbrev JFFrGomapCompVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGomapCompVQData C
open Classical in
noncomputable abbrev JFFrGomapCompVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGomapCompVQInputOf C) : Prop := letI := S.d; letI := S.e; (FreeGroupoid.mapComp S.F S.G).hom.app S.X = 𝟙 _
end FreeGroupoidCompositionValues
section FreeGroupoidLiftCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGomapCompLiftVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Groupoid.{0,0} E]
  F : C ⥤ D
  G : D ⥤ E
  X : FreeGroupoid C
abbrev JFFrGomapCompLiftVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGomapCompLiftVQData C
open Classical in
noncomputable abbrev JFFrGomapCompLiftVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGomapCompLiftVQInputOf C) : Prop := letI := S.d; letI := S.e; (FreeGroupoid.mapCompLift S.F S.G).hom.app S.X = 𝟙 _
end FreeGroupoidLiftCompositionValues
section FullyFaithfulEndomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuFaEnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  h : F.FullyFaithful
  X : C
  a : CategoryTheory.End X
  b : CategoryTheory.End X
abbrev JFFuFaEnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuFaEnVQData C
open Classical in
noncomputable abbrev JFFuFaEnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuFaEnVQInputOf C) : Prop := letI := S.d; let e := S.h.mulEquivEnd S.X; e (S.a * S.b) = e S.a * e S.b
end FullyFaithfulEndomorphismValues
section FunctorCategoryArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnCaArRQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
abbrev JFFnCaArRQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnCaArRQData C
open Classical in
noncomputable abbrev JFFnCaArRQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnCaArRQInputOf C) : Prop := letI := S.d; let e := Functor.equivCatHom C S.D; e.symm (e S.F) = S.F
end FunctorCategoryArrowRecovery
section FunctorCoreInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnCoInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : CategoryTheory.Core C
abbrev JFFnCoInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnCoInVQData C
open Classical in
noncomputable abbrev JFFnCoInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnCoInVQInputOf C) : Prop := letI := S.d; S.F.coreCompInclusionIso.hom.app S.X = 𝟙 (S.F.obj S.X.of)
end FunctorCoreInclusionValues
section FunctorObjectReplacementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnObReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Y : C → D
  e : ∀ X, F.obj X ≅ Y X
  X : C
abbrev JFFnObReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnObReVQData C
open Classical in
noncomputable abbrev JFFnObReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnObReVQInputOf C) : Prop := letI := S.d; (S.F.isoCopyObj S.Y S.e).hom.app S.X = (S.e S.X).hom
end FunctorObjectReplacementValues
section HomBifunctorArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHoBiArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : C
  X : C
  Y : C
  Z : C
  f : W ⟶ X
  g : X ⟶ Y
  h : Y ⟶ Z
abbrev JFHoBiArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHoBiArVQData C
open Classical in
noncomputable abbrev JFHoBiArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHoBiArVQInputOf C) : Prop := (Functor.hom C).map (show (op S.X, S.Y) ⟶ (op S.W, S.Z) from (S.f.op, S.h)) S.g = S.f ≫ S.g ≫ S.h
end HomBifunctorArrowValues
section ConstantOppositeDiagramValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnopObjOpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : D
  Y : C
abbrev JFCnopObjOpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnopObjOpVQData C
open Classical in
noncomputable abbrev JFCnopObjOpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnopObjOpVQInputOf C) : Prop := letI := S.d; (Functor.const.opObjOp (J := C) S.X).hom.app (op S.Y) = 𝟙 _
end ConstantOppositeDiagramValues
section ConstantReversedDiagramValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnopObjUnopVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : Dᵒᵖ
  Y : C
abbrev JFCnopObjUnopVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnopObjUnopVQData C
open Classical in
noncomputable abbrev JFCnopObjUnopVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnopObjUnopVQInputOf C) : Prop := letI := S.d; (Functor.const.opObjUnop (J := C) S.X).hom.app (op S.Y) = 𝟙 _
end ConstantReversedDiagramValues
section ConstantWhiskeringLeftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnWhLeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  E : Type
  [e : Leanify.Types.SmallCategory E]
  X : E
  Y : C
abbrev JFCnWhLeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnWhLeVQData C
open Classical in
noncomputable abbrev JFCnWhLeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnWhLeVQInputOf C) : Prop := letI := S.d; letI := S.e; ((Functor.constCompWhiskeringLeftIso (C := S.E) C S.F).hom.app S.X).app S.Y = 𝟙 S.X
end ConstantWhiskeringLeftValues
section ConstantEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnEvObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  Y : D
abbrev JFCnEvObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnEvObVQData C
open Classical in
noncomputable abbrev JFCnEvObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnEvObVQInputOf C) : Prop := letI := S.d; (Functor.constCompEvaluationObj S.D S.X).hom.app S.Y = 𝟙 S.Y
end ConstantEvaluationValues
section YonedaElementProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoElProVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : F.Elementsᵒᵖ
abbrev JFYoElProVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoElProVQData C
open Classical in
noncomputable abbrev JFYoElProVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoElProVQInputOf C) : Prop := (Functor.Elements.costructuredArrowYonedaEquivalenceFunctorProj S.F).hom.app S.X = 𝟙 _
end YonedaElementProjections
section InverseYonedaElementProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInvYoElVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : CostructuredArrow yoneda F
abbrev JFInvYoElVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInvYoElVQData C
open Classical in
noncomputable abbrev JFInvYoElVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInvYoElVQInputOf C) : Prop := (Functor.Elements.costructuredArrowYonedaEquivalenceInverseπ S.F).hom.app S.X = 𝟙 _
end InverseYonedaElementProjections
section LiftedYonedaElementProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiYoElVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : F.Elementsᵒᵖ
abbrev JFLiYoElVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiYoElVQData C
open Classical in
noncomputable abbrev JFLiYoElVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiYoElVQInputOf C) : Prop := (Functor.Elements.costructuredArrowULiftYonedaEquivalenceFunctorCompProjIso.{0} S.F).hom.app S.X = 𝟙 _
end LiftedYonedaElementProjections
section InitialYonedaElementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInYoElVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFInYoElVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInYoElVQData C
open Classical in
noncomputable abbrev JFInYoElVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInYoElVQInputOf C) : Prop := (Functor.Elements.initialYonedaObj S.X).2 = 𝟙 S.X
end InitialYonedaElementValues
section ElementFunctorMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFElFuMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  α : F ⟶ G
  X : F.Elements
abbrev JFElFuMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFElFuMaVQData C
open Classical in
noncomputable abbrev JFElFuMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElFuMaVQInputOf C) : Prop := ((Functor.elementsFunctor.map S.α).toFunctor.obj S.X).2 = S.α.app S.X.1 S.X.2
end ElementFunctorMapValues
section FaithfulDivisionMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFaDivMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  G : D ⥤ E
  [g : G.Faithful]
  obj : C → D
  hobj : ∀ X, G.obj (obj X) = F.obj X
  lift : ∀ {X Y : C}, (X ⟶ Y) → (obj X ⟶ obj Y)
  hlift : ∀ {X Y : C} {f : X ⟶ Y}, HEq (G.map (lift f)) (F.map f)
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFFaDivMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFaDivMaVQData C
open Classical in
noncomputable abbrev JFFaDivMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFaDivMaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.g; (Functor.Faithful.div S.F S.G S.obj S.hobj (@S.lift) (@S.hlift)).map S.f = S.lift S.f
end FaithfulDivisionMapValues
section FiberInclusionComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFibInCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  p : D ⥤ E
  Y : E
  h : F ⋙ p = (Functor.const C).obj Y
  X : C
abbrev JFFibInCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFibInCoVQData C
open Classical in
noncomputable abbrev JFFibInCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFibInCoVQInputOf C) : Prop := letI := S.d; letI := S.e; (Functor.Fiber.inducedFunctorCompIsoSelf S.h).hom.app S.X = 𝟙 (S.F.obj S.X)
end FiberInclusionComponentValues
section UniversalCorepresentingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnCorepVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  [h : F.IsCorepresentable]
  X : C
  f : F.coreprX ⟶ X
abbrev JFUnCorepVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnCorepVQData C
open Classical in
noncomputable abbrev JFUnCorepVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnCorepVQInputOf C) : Prop := letI := S.h; S.F.coreprW.hom.app S.X S.f = S.F.map S.f S.F.coreprx
end UniversalCorepresentingValues
section SingletonCorepresentationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSinCorepVQData (C : Type) where
  f : PUnit.{1} ⟶ C
abbrev JFSinCorepVQInputOf (C : Type) := JFSinCorepVQData C
open Classical in
noncomputable abbrev JFSinCorepVQLawOf {C : Type} (S : JFSinCorepVQInputOf C) : Prop := Functor.CorepresentableBy.id.homEquiv S.f = S.f PUnit.unit
end SingletonCorepresentationValues
section LeftExtensionCoconeMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKanCoMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  E : Functor.LeftExtension L F
  X : D
  E' : Functor.LeftExtension L F
  α : E ⟶ E'
abbrev JFLeKanCoMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKanCoMaVQData C
open Classical in
noncomputable abbrev JFLeKanCoMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKanCoMaVQInputOf C) : Prop := letI := S.d; letI := S.h; ((Functor.LeftExtension.coconeAtFunctor S.L S.F S.X).map S.α).hom = S.α.right.app S.X
end LeftExtensionCoconeMapValues
section RightExtensionConeMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKanCoMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  E : Functor.RightExtension L F
  X : D
  E' : Functor.RightExtension L F
  α : E ⟶ E'
abbrev JFRiKanCoMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKanCoMaVQData C
open Classical in
noncomputable abbrev JFRiKanCoMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanCoMaVQInputOf C) : Prop := letI := S.d; letI := S.h; ((Functor.RightExtension.coneAtFunctor S.L S.F S.X).map S.α).hom = S.α.left.app S.X
end RightExtensionConeMapValues
section LeftExtensionCoconeWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKanCoWhVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  B : Type
  [b : Leanify.Types.SmallCategory B]
  G : H ⥤ B
  E : Functor.LeftExtension L F
  X : D
abbrev JFLeKanCoWhVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKanCoWhVQData C
open Classical in
noncomputable abbrev JFLeKanCoWhVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKanCoWhVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.b; (Functor.LeftExtension.coconeAtWhiskerRightIso S.G S.F S.L S.E S.X).hom.hom = 𝟙 _
end LeftExtensionCoconeWhiskerValues
section RightExtensionConeWhiskerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKanCoWhVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  B : Type
  [b : Leanify.Types.SmallCategory B]
  G : H ⥤ B
  E : Functor.RightExtension L F
  X : D
abbrev JFRiKanCoWhVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKanCoWhVQData C
open Classical in
noncomputable abbrev JFRiKanCoWhVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanCoWhVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.b; (Functor.RightExtension.coneAtWhiskerRightIso S.G S.F S.L S.E S.X).hom.hom = 𝟙 _
end RightExtensionConeWhiskerValues
section LeftExtensionPostcompositionCellValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKanPostVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  B : Type
  [b : Leanify.Types.SmallCategory B]
  G : H ⥤ B
  P : D ⥤ H
  α : F ⟶ L ⋙ P
abbrev JFLeKanPostVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKanPostVQData C
open Classical in
noncomputable abbrev JFLeKanPostVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKanPostVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.b; (Functor.LeftExtension.postcompose₂ObjMkIso S.G S.α).hom.right = 𝟙 (S.P ⋙ S.G)
end LeftExtensionPostcompositionCellValues
section RightExtensionPostcompositionCellValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKanPostVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  B : Type
  [b : Leanify.Types.SmallCategory B]
  G : H ⥤ B
  P : D ⥤ H
  α : L ⋙ P ⟶ F
abbrev JFRiKanPostVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKanPostVQData C
open Classical in
noncomputable abbrev JFRiKanPostVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanPostVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.b; (Functor.RightExtension.postcompose₂ObjMkIso S.G S.α).hom.left = 𝟙 (S.P ⋙ S.G)
end RightExtensionPostcompositionCellValues
section LeftKanPointwisePropertyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKanPoPVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  E : Functor.LeftExtension L F
  X : D
  w : E.IsPointwiseLeftKanExtensionAt X
abbrev JFLeKanPoPVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKanPoPVQData C
open Classical in
noncomputable abbrev JFLeKanPoPVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKanPoPVQInputOf C) : Prop := letI := S.d; letI := S.h; S.E.isPointwiseLeftKanExtensionAt S.X
end LeftKanPointwisePropertyValues
section FlippedUncurryingComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFlUnCuCVQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : B ⥤ D
  G : D ⥤ C ⥤ E
  X : C
  Y : B
abbrev JFFlUnCuCVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFlUnCuCVQData C
open Classical in
noncomputable abbrev JFFlUnCuCVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFlUnCuCVQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.e; ((Functor.compFlipUncurryIso S.F S.G).hom.app (S.X, S.Y)) = 𝟙 ((S.G.obj (S.F.obj S.Y)).obj S.X)
end FlippedUncurryingComponents
section FlippedCurryingComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFlCuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C × B ⥤ D
  G : D ⥤ E
  X : C
  Y : B
abbrev JFFlCuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFlCuCoVQData C
open Classical in
noncomputable abbrev JFFlCuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFlCuCoVQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.e; ((Functor.curryObjCompIso S.F S.G).hom.app S.Y |>.app S.X) = 𝟙 (S.G.obj (S.F.obj (S.X, S.Y)))
end FlippedCurryingComponents
section ProductCurryingComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  G : A ⥤ B
  H : D × B ⥤ E
  X : C
  Y : A
abbrev JFPrCuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCuCoVQData C
open Classical in
noncomputable abbrev JFPrCuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCuCoVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; ((Functor.curryObjProdComp S.F S.G S.H).hom.app S.X |>.app S.Y) = 𝟙 (S.H.obj (S.F.obj S.X, S.G.obj S.Y))
end ProductCurryingComponents
section TripleProductCurryingComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrPrCuCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : Leanify.Types.SmallCategory A]
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  R : Type
  [r : Leanify.Types.SmallCategory R]
  T : Type
  [t : Leanify.Types.SmallCategory T]
  F : C ⥤ D
  G : A ⥤ B
  H : R ⥤ T
  P : D × B × T ⥤ E
  X : C
  Y : A
  Z : R
abbrev JFTrPrCuCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrPrCuCoVQData C
open Classical in
noncomputable abbrev JFTrPrCuCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrPrCuCoVQInputOf C) : Prop := letI := S.a; letI := S.b; letI := S.d; letI := S.e; letI := S.r; letI := S.t; ((Functor.curry₃ObjProdComp S.F S.G S.H S.P).hom.app S.X |>.app S.Y |>.app S.Z) = 𝟙 (S.P.obj (S.F.obj S.X, S.G.obj S.Y, S.H.obj S.Z))
end TripleProductCurryingComponents
section SetDenseSheafIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeDeShIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  K : GrothendieckTopology D
  G : C ⥤ D
  [g : G.IsCoverDense K]
  [l : G.IsLocallyFull K]
  P : Sheaf K (Type)
  Q : Sheaf K (Type)
  i : G.op ⋙ P.obj ≅ G.op ⋙ Q.obj
abbrev JFSeDeShIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeDeShIsoVQData C
open Classical in
noncomputable abbrev JFSeDeShIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeDeShIsoVQInputOf C) : Prop := letI := S.d; letI := S.g; letI := S.l; (Functor.IsCoverDense.Types.sheafIso S.i).hom.hom = (Functor.IsCoverDense.Types.presheafIso S.i).hom
end SetDenseSheafIsomorphismValues
section GeneralDenseSheafIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGenDeShIsoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  K : GrothendieckTopology D
  G : C ⥤ D
  [g : G.IsCoverDense K]
  [l : G.IsLocallyFull K]
  P : Sheaf K (A)
  Q : Sheaf K (A)
  i : G.op ⋙ P.obj ≅ G.op ⋙ Q.obj
abbrev JFGenDeShIsoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGenDeShIsoVQData C
open Classical in
noncomputable abbrev JFGenDeShIsoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGenDeShIsoVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.g; letI := S.l; (Functor.IsCoverDense.sheafIso S.i).hom.hom = (Functor.IsCoverDense.presheafIso S.i).hom
end GeneralDenseSheafIsomorphismValues
section DenseSheafIsomorphismComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeShIsoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  K : GrothendieckTopology D
  G : C ⥤ D
  [g : G.IsCoverDense K]
  [l : G.IsLocallyFull K]
  P : Sheaf K (Type)
  Q : Sheaf K (Type)
  i : G.op ⋙ P.obj ≅ G.op ⋙ Q.obj
  X : D
abbrev JFDeShIsoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeShIsoCoVQData C
open Classical in
noncomputable abbrev JFDeShIsoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeShIsoCoVQInputOf C) : Prop := letI := S.d; letI := S.g; letI := S.l; (Functor.IsCoverDense.Types.appIso S.i S.X).hom = (Functor.IsCoverDense.Types.presheafHom S.i.hom).app (op S.X)
end DenseSheafIsomorphismComponents
section IsoOverSheafComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFIsoOvShVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  K : GrothendieckTopology D
  G : C ⥤ D
  P : Sheaf K A
  Q : Sheaf K A
  α : G.op ⋙ P.obj ≅ G.op ⋙ Q.obj
  X : A
  Y : Cᵒᵖ
  f : X ⟶ (G.op ⋙ P.obj).obj Y
abbrev JFIsoOvShVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIsoOvShVQData C
open Classical in
noncomputable abbrev JFIsoOvShVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIsoOvShVQInputOf C) : Prop := letI := S.d; letI := S.a; (Functor.IsCoverDense.isoOver (ℱ' := S.Q) (ℱ := S.P) S.α S.X).hom.app S.Y S.f = S.f ≫ S.α.hom.app S.Y
end IsoOverSheafComponents
section HomOverSheafComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHomOvShVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  K : GrothendieckTopology D
  G : C ⥤ D
  P : Dᵒᵖ ⥤ A
  Q : Sheaf K A
  α : G.op ⋙ P ⟶ G.op ⋙ Q.obj
  X : A
  Y : Cᵒᵖ
  f : X ⟶ (G.op ⋙ P).obj Y
abbrev JFHomOvShVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHomOvShVQData C
open Classical in
noncomputable abbrev JFHomOvShVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHomOvShVQInputOf C) : Prop := letI := S.d; letI := S.a; (Functor.IsCoverDense.homOver (ℱ' := S.Q) S.α S.X).app S.Y S.f = S.f ≫ S.α.app S.Y
end HomOverSheafComponents
section DenseHypercoverSieveMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHySiMeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  W : F.OneHypercoverDenseData.{0} J K X
  Y : C
  Z : C
  f : F.obj Y ⟶ X
  g : Z ⟶ Y
  i : W.I₀
  q : F.obj Z ⟶ F.obj (W.X i)
  h : q ≫ W.f i = F.map g ≫ f
abbrev JFDeHySiMeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHySiMeVQData C
open Classical in
noncomputable abbrev JFDeHySiMeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHySiMeVQInputOf C) : Prop := letI := S.d; S.W.sieve S.f S.g
end DenseHypercoverSieveMembership
section DenseHypercoverUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyUnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  [b : F.IsDenseSubsite J K]
  W : F.OneHypercoverDenseData.{0} J K X
abbrev JFDeHyUnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyUnVQData C
open Classical in
noncomputable abbrev JFDeHyUnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyUnVQInputOf C) : Prop := letI := S.d; letI := S.b; S.W.toOneHypercover.toPreOneHypercover = S.W.toPreOneHypercover
end DenseHypercoverUnderlyingValues
section DenseHypercoverMulticospanValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyMuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : Leanify.Types.SmallCategory A]
  F : C ⥤ D
  X : D
  W : F.PreOneHypercoverDenseData.{0} X
  P : Cᵒᵖ ⥤ A
  Q : Cᵒᵖ ⥤ A
  i : P ≅ Q
abbrev JFDeHyMuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyMuVQData C
open Classical in
noncomputable abbrev JFDeHyMuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyMuVQInputOf C) : Prop := letI := S.d; letI := S.a; (S.W.multicospanMapIso S.i).hom = S.W.multicospanMap S.i.hom
end DenseHypercoverMulticospanValues
section LeftKanColimEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKanColimEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  [k : ∀ F : C ⥤ H, L.HasLeftKanExtension F]
  [a : HasColimitsOfShape C H]
  [b : HasColimitsOfShape D H]
  F : C ⥤ H
abbrev JFLeKanColimEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKanColimEvVQData C
open Classical in
noncomputable abbrev JFLeKanColimEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKanColimEvVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.k; letI := S.a; letI := S.b; (Functor.lanCompColimIso (H := S.H) S.L).hom.app S.F = (Functor.colimitIsoOfIsLeftKanExtension _ (S.L.lanUnit.app S.F)).hom
end LeftKanColimEvaluationValues
section RightKanLimEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKanLimEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  [k : ∀ F : C ⥤ H, L.HasRightKanExtension F]
  [a : HasLimitsOfShape C H]
  [b : HasLimitsOfShape D H]
  F : C ⥤ H
abbrev JFRiKanLimEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKanLimEvVQData C
open Classical in
noncomputable abbrev JFRiKanLimEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanLimEvVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.k; letI := S.a; letI := S.b; (Functor.ranCompLimIso (H := S.H) S.L).hom.app S.F = (Functor.limitIsoOfIsRightKanExtension _ (S.L.ranCounit.app S.F)).hom
end RightKanLimEvaluationValues
section LeftKanPreservationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeKanPrCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : B ⥤ E
  L : C ⥤ D
  [p : G.PreservesLeftKanExtensions L]
  [k : ∀ F : C ⥤ B, L.HasLeftKanExtension F]
  [m : ∀ F : C ⥤ E, L.HasLeftKanExtension F]
  F : C ⥤ B
abbrev JFLeKanPrCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeKanPrCoVQData C
open Classical in
noncomputable abbrev JFLeKanPrCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeKanPrCoVQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.e; letI := S.p; letI := S.k; letI := S.m; (Functor.lanCompIsoOfPreserves S.G S.L).hom.app S.F = (Functor.leftKanExtensionCompIsoOfPreserves S.G S.F S.L).hom
end LeftKanPreservationComponentValues
section RightKanPreservationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKanPrCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : Type
  [b : Leanify.Types.SmallCategory B]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  G : B ⥤ E
  L : C ⥤ D
  [p : G.PreservesRightKanExtensions L]
  [k : ∀ F : C ⥤ B, L.HasRightKanExtension F]
  [m : ∀ F : C ⥤ E, L.HasRightKanExtension F]
  F : C ⥤ B
abbrev JFRiKanPrCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKanPrCoVQData C
open Classical in
noncomputable abbrev JFRiKanPrCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKanPrCoVQInputOf C) : Prop := letI := S.b; letI := S.d; letI := S.e; letI := S.p; letI := S.k; letI := S.m; (Functor.ranCompIsoOfPreserves S.G S.L).hom.app S.F = (Functor.rightKanExtensionCompIsoOfPreserves S.G S.F S.L).hom
end RightKanPreservationComponentValues
section LeftOppositeIdentityComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeOpIdCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Cᵒᵖᵒᵖ
abbrev JFLeOpIdCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeOpIdCoVQData C
open Classical in
noncomputable abbrev JFLeOpIdCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeOpIdCoVQInputOf C) : Prop := (Functor.leftOpId C).hom.app S.X = 𝟙 _
end LeftOppositeIdentityComponentValues
section RightOppositeIdentityComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiOpIdCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
abbrev JFRiOpIdCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiOpIdCoVQData C
open Classical in
noncomputable abbrev JFRiOpIdCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiOpIdCoVQInputOf C) : Prop := (Functor.rightOpId C).hom.app S.X = 𝟙 _
end RightOppositeIdentityComponentValues
section EssentialImageInclusionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEssImInCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
abbrev JFEssImInCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEssImInCoVQData C
open Classical in
noncomputable abbrev JFEssImInCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEssImInCoVQInputOf C) : Prop := letI := S.d; S.F.toEssImageCompι.hom.app S.X = 𝟙 (S.F.obj S.X)
end EssentialImageInclusionComponents
section LeftWhiskerIdentityComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeWhIdCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ E
  X : C
abbrev JFLeWhIdCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeWhIdCvQData C
open Classical in
noncomputable abbrev JFLeWhIdCvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeWhIdCvQInputOf C) : Prop := letI := S.e; ((Functor.whiskeringLeftObjIdIso (C := C) (E := S.E)).hom.app S.F).app S.X = 𝟙 (S.F.obj S.X)
end LeftWhiskerIdentityComparisonValues
section RightWhiskerIdentityComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiWhIdCvQData (C : Type) [Leanify.Types.SmallCategory C] where
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : E ⥤ C
  X : E
abbrev JFRiWhIdCvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiWhIdCvQData C
open Classical in
noncomputable abbrev JFRiWhIdCvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiWhIdCvQInputOf C) : Prop := letI := S.e; ((Functor.whiskeringRightObjIdIso (C := C) (E := S.E)).hom.app S.F).app S.X = 𝟙 (S.F.obj S.X)
end RightWhiskerIdentityComparisonValues
end Leanify.Types
