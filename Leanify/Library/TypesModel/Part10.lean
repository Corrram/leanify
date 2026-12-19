import Leanify.Library.TypesModel.Base
import Leanify.Library.TypesModel.Part02

namespace Leanify.Types
variable {α β : Type}

section
open CategoryTheory
open scoped Simplicial
structure JBPointedFacesOf where
  X : SSet.{0}
  x : X _⦋0⦌
  a : X.PtSimplex 0 x
  b : X.PtSimplex 0 x
  r : SSet.PtSimplex.RelStruct₀ a b
  w : X _⦋0⦌ → ℝ
  n : ℕ
  i : Fin n
  f : X.PtSimplex n x
  g : X.PtSimplex n x
  h : X.PtSimplex n x
  m : SSet.PtSimplex.MulStruct f g h i
noncomputable abbrev JBPointedFacesWeightOf (z : JBPointedFacesOf) : ℝ :=
  z.w ((SSet.PtSimplex.equiv₀ z.x) z.a)
noncomputable abbrev JBPointedFacesEdgeOf (z : JBPointedFacesOf) : ℝ :=
  z.w (z.X.δ 0 (SSet.PtSimplex.RelStruct₀.equiv₀ z.r).edge)
noncomputable abbrev JBPointedFacesZeroOf (z : JBPointedFacesOf) : Prop :=
  SSet.PtSimplex.RelStruct₀.equiv₀.symm (SSet.PtSimplex.RelStruct₀.equiv₀ z.r) = z.r
noncomputable abbrev JBPointedFacesOppositeOf (z : JBPointedFacesOf) : Prop :=
  SSet.PtSimplex.unop (SSet.PtSimplex.op z.f) = z.f
noncomputable abbrev JBPointedFacesReflexiveOf (z : JBPointedFacesOf) : Prop :=
  SSet.PtSimplex.RelStruct.ofEq (f := z.f) rfl z.i.castSucc = SSet.PtSimplex.RelStruct.refl z.f z.i.castSucc
noncomputable abbrev JBPointedFacesCopyOf (z : JBPointedFacesOf) : Prop :=
  SSet.PtSimplex.RelStruct.copy z.r rfl rfl = z.r
noncomputable abbrev JBPointedFacesLeftOf (z : JBPointedFacesOf) : Prop :=
  SSet.PtSimplex.MulStruct.oneMul z.f z.i = SSet.PtSimplex.relStructCastSuccEquivMulStruct (SSet.PtSimplex.RelStruct.refl z.f z.i.castSucc)
noncomputable abbrev JBPointedFacesRightOf (z : JBPointedFacesOf) : Prop :=
  SSet.PtSimplex.MulStruct.mulOne z.f z.i = SSet.PtSimplex.relStructSuccEquivMulStruct (SSet.PtSimplex.RelStruct.refl z.f z.i.succ)
noncomputable abbrev JBPointedFacesReversalOf (z : JBPointedFacesOf) : Prop :=
  SSet.stdSimplex.δ z.i.rev.castSucc.succ ≫ (SSet.PtSimplex.MulStruct.op z.m (j := z.i.rev) rfl).map = (SSet.PtSimplex.op z.h).map
noncomputable abbrev JBPointedFacesReturnOf (z : JBPointedFacesOf) : Prop :=
  SSet.stdSimplex.δ z.i.castSucc.succ ≫ (SSet.PtSimplex.MulStruct.unop (f := z.f) (g := z.g) (fg := z.h) (SSet.PtSimplex.MulStruct.op z.m (j := z.i.rev) rfl) (j := z.i) (Fin.rev_rev _)).map = z.h.map

end
section
open CategoryTheory SSet
open scoped Simplicial
structure JBGlueInnerHornOf where
  X : SSet.{0}
  g₀ : (Λ[2, 0] : SSet) ⟶ X
  g₁ : (Λ[2, 1] : SSet) ⟶ X
  g₂ : (Λ[2, 2] : SSet) ⟶ X
  f₀ : Δ[2] ⟶ X
  f₁ : Δ[2] ⟶ X
  f₂ : Δ[2] ⟶ X
  f₃ : Δ[2] ⟶ X
  a : stdSimplex.δ 2 ≫ f₀ = stdSimplex.δ 0 ≫ f₃
  b : stdSimplex.δ 1 ≫ f₀ = stdSimplex.δ 0 ≫ f₂
  c : stdSimplex.δ 2 ≫ f₂ = stdSimplex.δ 2 ≫ f₃
  d : stdSimplex.δ 2 ≫ f₁ = stdSimplex.δ 1 ≫ f₃
  e : stdSimplex.δ 0 ≫ f₀ = stdSimplex.δ 0 ≫ f₁
  n : ℕ
  i : Fin (n + 2)
  j : Fin (n + 2)
  hj : j ≠ i
  F : ∀ k : Fin (n + 2), k ≠ i → (Δ[n] ⟶ X)
  h : SSet.horn.IsCompatible (i := i) F
  w : (Δ[n] ⟶ X) → ℝ
noncomputable abbrev JBGlueInnerHornWeightOf (z : JBGlueInnerHornOf) : ℝ :=
  z.w (SSet.horn.ι z.i z.j z.hj ≫ SSet.horn.IsCompatible.desc z.h)
noncomputable abbrev JBGlueInnerHornFaceOf (z : JBGlueInnerHornOf) : ℝ :=
  z.w (z.F z.j z.hj)
noncomputable abbrev JBGlueInnerHornJoinZeroOf (z : JBGlueInnerHornOf) : Prop :=
  (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₁) ≫ z.g₀ = (stdSimplex.δ (1 : Fin 2) ≫ horn₂₀.ι₀₂) ≫ z.g₀
noncomputable abbrev JBGlueInnerHornJoinOneOf (z : JBGlueInnerHornOf) : Prop :=
  (stdSimplex.δ (0 : Fin 2) ≫ horn₂₁.ι₀₁) ≫ z.g₁ = (stdSimplex.δ (1 : Fin 2) ≫ horn₂₁.ι₁₂) ≫ z.g₁
noncomputable abbrev JBGlueInnerHornJoinTwoOf (z : JBGlueInnerHornOf) : Prop :=
  (stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₀₂) ≫ z.g₂ = (stdSimplex.δ (0 : Fin 2) ≫ horn₂₂.ι₁₂) ≫ z.g₂
noncomputable abbrev JBGlueInnerHornFirstZeroOf (z : JBGlueInnerHornOf) : Prop :=
  SSet.horn₃₁.ι₀ ≫ SSet.horn₃₁.desc z.f₀ z.f₂ z.f₃ z.a z.b z.c = z.f₀
noncomputable abbrev JBGlueInnerHornFirstTwoOf (z : JBGlueInnerHornOf) : Prop :=
  SSet.horn₃₁.ι₂ ≫ SSet.horn₃₁.desc z.f₀ z.f₂ z.f₃ z.a z.b z.c = z.f₂
noncomputable abbrev JBGlueInnerHornFirstThreeOf (z : JBGlueInnerHornOf) : Prop :=
  SSet.horn₃₁.ι₃ ≫ SSet.horn₃₁.desc z.f₀ z.f₂ z.f₃ z.a z.b z.c = z.f₃
noncomputable abbrev JBGlueInnerHornSecondZeroOf (z : JBGlueInnerHornOf) : Prop :=
  SSet.horn₃₂.ι₀ ≫ SSet.horn₃₂.desc z.f₀ z.f₁ z.f₃ z.d z.a z.e = z.f₀
noncomputable abbrev JBGlueInnerHornSecondOneOf (z : JBGlueInnerHornOf) : Prop :=
  SSet.horn₃₂.ι₁ ≫ SSet.horn₃₂.desc z.f₀ z.f₁ z.f₃ z.d z.a z.e = z.f₁
noncomputable abbrev JBGlueInnerHornSecondThreeOf (z : JBGlueInnerHornOf) : Prop :=
  SSet.horn₃₂.ι₃ ≫ SSet.horn₃₂.desc z.f₀ z.f₁ z.f₃ z.d z.a z.e = z.f₃

end
section SheafTransportSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShTrScQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  J : GrothendieckTopology D
  K : GrothendieckTopology E
  e : D ≌ E
  [h : e.inverse.IsDenseSubsite K J]
  F : Sheaf J C
  X : D
abbrev JFShTrScQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShTrScQData C
open Classical in
noncomputable abbrev JFShTrScQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShTrScQInputOf C) : C := ((sheafSections S.J C).obj (op S.X)).obj S.F
open Classical in
noncomputable abbrev JFShTrScQReturnedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShTrScQInputOf C) : C := (letI := S.h; ((sheafSections S.J C).obj (op S.X)).obj ((Equivalence.sheafCongr.inverse S.J S.K S.e C).obj ((Equivalence.sheafCongr.functor S.J S.K S.e C).obj S.F)))
open Classical in
noncomputable abbrev JFShTrScQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShTrScQInputOf C) : ((sheafSections S.J C).obj (op S.X)).obj S.F ⟶ (letI := S.h; ((sheafSections S.J C).obj (op S.X)).obj ((Equivalence.sheafCongr.inverse S.J S.K S.e C).obj ((Equivalence.sheafCongr.functor S.J S.K S.e C).obj S.F))) := letI := S.h; ((sheafSections S.J C).obj (op S.X)).map ((Equivalence.sheafCongr.unitIso S.J S.K S.e C).hom.app S.F)
end SheafTransportSections
section ZeroShiftRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite
structure JFZrShRpQData (C : Type) [Leanify.Types.SmallCategory C] where
  M : AddMonCat.{0}
  [s : HasShift C M]
  m : M
  h : m = 0
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFZrShRpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFZrShRpQData C
open Classical in
noncomputable abbrev JFZrShRpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZrShRpQInputOf C) : S.X ⟶ S.Y := S.f
open Classical in
noncomputable abbrev JFZrShRpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZrShRpQInputOf C) : letI := S.s; ShiftedHom S.X S.Y S.m := letI := S.s; ShiftedHom.mk₀ S.m S.h S.f
open Classical in
noncomputable abbrev JFZrShRpQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFZrShRpQInputOf C) : S.X ⟶ S.Y := letI := S.s; (ShiftedHom.homEquiv S.m S.h).symm (ShiftedHom.mk₀ S.m S.h S.f)
end ZeroShiftRepresentatives
section CatAdjunctionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtAdUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : Cat.of C ⟶ D
  G : D ⟶ Cat.of C
  a : Bicategory.Adjunction F G
  X : C
abbrev JFCtAdUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtAdUnQData C
open Classical in
noncomputable abbrev JFCtAdUnQOrdinaryOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtAdUnQInputOf C) : S.X ⟶ S.G.toFunctor.obj (S.F.toFunctor.obj S.X) := (Adjunction.ofCat S.a).unit.app S.X
open Classical in
noncomputable abbrev JFCtAdUnQBicategoricalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtAdUnQInputOf C) : S.X ⟶ S.G.toFunctor.obj (S.F.toFunctor.obj S.X) := S.a.unit.toNatTrans.app S.X
end CatAdjunctionUnits
section JoinEdgeImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJnEgImQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  F : D ⥤ C
  G : E ⥤ C
  a : CategoryTheory.Prod.fst D E ⋙ F ⟶ CategoryTheory.Prod.snd D E ⋙ G
  X : D
  Y : E
abbrev JFJnEgImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJnEgImQData C
open Classical in
noncomputable abbrev JFJnEgImQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnEgImQInputOf C) : S.F.obj S.X ⟶ S.G.obj S.Y := (Join.mkFunctor S.F S.G S.a).map (Join.edge S.X S.Y)
open Classical in
noncomputable abbrev JFJnEgImQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnEgImQInputOf C) : S.F.obj S.X ⟶ S.G.obj S.Y := S.a.app (S.X, S.Y)
end JoinEdgeImages
section OppositeJoinUnit
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOpJnUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : Cat.{0,0}, (CategoryTheory.Join C D)ᵒᵖ
open Classical in
noncomputable abbrev JFOpJnUnQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpJnUnQInputOf C) : Prop := let i := (CategoryTheory.Join.opEquiv C S.1).unitIso.app S.2; i.hom ≫ i.inv = 𝟙 _
open Classical in
noncomputable abbrev JFOpJnUnQReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpJnUnQInputOf C) : Prop := let i := (CategoryTheory.Join.opEquiv C S.1).unitIso.app S.2; i.inv ≫ i.hom = 𝟙 _
end OppositeJoinUnit
section LeftExtensionPostcomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfEtPsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  L : D ⥤ E
  F : D ⥤ H
  T : Functor.LeftExtension L F
  G : H ⥤ C
  X : E
abbrev JFLfEtPsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfEtPsQData C
open Classical in
noncomputable abbrev JFLfEtPsQTransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfEtPsQInputOf C) : C := ((Functor.LeftExtension.postcompose₂ S.L S.F S.G).obj S.T).right.obj S.X
open Classical in
noncomputable abbrev JFLfEtPsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfEtPsQInputOf C) : C := S.G.obj (S.T.right.obj S.X)
end LeftExtensionPostcomposition
section RightExtensionPostcomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtEtPsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  L : D ⥤ E
  F : D ⥤ H
  T : Functor.RightExtension L F
  G : H ⥤ C
  X : E
abbrev JFRtEtPsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRtEtPsQData C
open Classical in
noncomputable abbrev JFRtEtPsQTransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtEtPsQInputOf C) : C := ((Functor.RightExtension.postcompose₂ S.L S.F S.G).obj S.T).left.obj S.X
open Classical in
noncomputable abbrev JFRtEtPsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtEtPsQInputOf C) : C := S.G.obj (S.T.left.obj S.X)
end RightExtensionPostcomposition
section HypercoverMultiforkLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyMfLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  X : D
  F : Dᵒᵖ ⥤ C
  E : PreOneHypercover.{0} X
  i : E.I₀
abbrev JFHyMfLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyMfLgQData C
open Classical in
noncomputable abbrev JFHyMfLgQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyMfLgQInputOf C) : S.F.obj (op S.X) ⟶ S.F.obj (op (S.E.X S.i)) := (S.E.multifork S.F).ι S.i
open Classical in
noncomputable abbrev JFHyMfLgQMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyMfLgQInputOf C) : S.F.obj (op S.X) ⟶ S.F.obj (op (S.E.X S.i)) := S.F.map (S.E.f S.i).op
end HypercoverMultiforkLegs
section SliceSheafComposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlShCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  J : GrothendieckTopology D
  X : D
  Y : D
  Z : D
  f : X ⟶ Y
  g : Y ⟶ Z
  F : Sheaf (J.over Z) C
  T : Over X
abbrev JFSlShCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlShCpQData C
open Classical in
noncomputable abbrev JFSlShCpQSuccessiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlShCpQInputOf C) : C := ((sheafSections (S.J.over S.X) C).obj (op S.T)).obj ((S.J.overMapPullback C S.f).obj ((S.J.overMapPullback C S.g).obj S.F))
open Classical in
noncomputable abbrev JFSlShCpQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlShCpQInputOf C) : C := ((sheafSections (S.J.over S.X) C).obj (op S.T)).obj ((S.J.overMapPullback C (S.f ≫ S.g)).obj S.F)
open Classical in
noncomputable abbrev JFSlShCpQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlShCpQInputOf C) : ((sheafSections (S.J.over S.X) C).obj (op S.T)).obj ((S.J.overMapPullback C S.f).obj ((S.J.overMapPullback C S.g).obj S.F)) ⟶ ((sheafSections (S.J.over S.X) C).obj (op S.T)).obj ((S.J.overMapPullback C (S.f ≫ S.g)).obj S.F) := ((sheafSections (S.J.over S.X) C).obj (op S.T)).map ((S.J.overMapPullbackComp C S.f S.g).hom.app S.F)
end SliceSheafComposition
section EnrichedCompositeArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnCpArQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : JFEnCatOf C
  E : JFEnCatOf C
  H : JFEnCatOf C
  F : EnrichedFunctor C D E
  G : EnrichedFunctor C E H
  X : D
  Y : D
abbrev JFEnCpArQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEnCpArQData C
open Classical in
noncomputable abbrev JFEnCpArQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnCpArQInputOf C) : (S.X ⟶[C] S.Y) ⟶ (S.G.obj (S.F.obj S.X) ⟶[C] S.G.obj (S.F.obj S.Y)) := (S.F.comp C S.G).map S.X S.Y
open Classical in
noncomputable abbrev JFEnCpArQSuccessiveOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnCpArQInputOf C) : (S.X ⟶[C] S.Y) ⟶ (S.G.obj (S.F.obj S.X) ⟶[C] S.G.obj (S.F.obj S.Y)) := S.F.map S.X S.Y ≫ S.G.map (S.F.obj S.X) (S.F.obj S.Y)
end EnrichedCompositeArrows
section InducedFunctorImages
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFInFnImQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCCzInducedOf C) : S.2.1 S.2.2.1 ⟶ S.2.1 S.2.2.2.1 := (inducedFunctor S.2.1).map S.2.2.2.2
open Classical in
noncomputable abbrev JFInFnImQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCCzInducedOf C) : Prop := InducedCategory.homMk (X := S.2.2.1) (Y := S.2.2.2.1) ((inducedFunctor S.2.1).map S.2.2.2.2) = S.2.2.2.2
end InducedFunctorImages
section FiberPropertyTransport
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFFiPrTpQClosedOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFIDFamilyOf C) : Prop := S.2.IsClosedUnderMapObj
open Classical in
noncomputable abbrev JFFiPrTpQRealizedOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFIDFamilyOf C) : Prop := ∀ (X Y : C) (_ : X ⟶ Y), (∃ M, S.2.prop X M) → ∃ N, S.2.prop Y N
end FiberPropertyTransport
section OneObjectMultiplication
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFOnObMtQInputOf := Σ M : MonCat.{0}, M × M
open Classical in
noncomputable abbrev JFOnObMtQComposeOf (S : JFOnObMtQInputOf) : Prop := (SingleObj.toEnd S.1 (S.2.1 * S.2.2) : SingleObj.star S.1 ⟶ SingleObj.star S.1) = SingleObj.toEnd S.1 S.2.2 ≫ SingleObj.toEnd S.1 S.2.1
end OneObjectMultiplication
section CospanDoubleWhiskering
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsDbWhQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  I : Cat.{0,0}
  J : Cat.{0,0}
  K : Cat.{0,0}
  M : Cat.{0,0}
  N : Cat.{0,0}
  P : Cat.{0,0}
  F : A ⥤ B
  G : D ⥤ B
  L : E ⥤ H
  R : I ⥤ H
  U : J ⥤ K
  V : M ⥤ K
  W : N ⥤ C
  Z : P ⥤ C
  t : CatCospanTransform F G L R
  u : CatCospanTransform L R U V
  v : CatCospanTransform L R U V
  w : CatCospanTransform U V W Z
  a : u ⟶ v
  X : B
abbrev JFCsDbWhQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsDbWhQData C
open Classical in
noncomputable abbrev JFCsDbWhQWhiskerOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDbWhQInputOf C) : S.w.base.obj (S.u.base.obj (S.t.base.obj S.X)) ⟶ S.w.base.obj (S.v.base.obj (S.t.base.obj S.X)) := (CatCospanTransformMorphism.whiskerRight (CatCospanTransformMorphism.whiskerLeft S.t S.a) S.w).base.app S.X
open Classical in
noncomputable abbrev JFCsDbWhQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsDbWhQInputOf C) : S.w.base.obj (S.u.base.obj (S.t.base.obj S.X)) ⟶ S.w.base.obj (S.v.base.obj (S.t.base.obj S.X)) := S.w.base.map (S.a.base.app (S.t.base.obj S.X))
end CospanDoubleWhiskering
section DialecticaUnitLaws
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFDiUnLwQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] [HasPullbacks C] (S : JFUMdDialOf C) : Prop := let i : Dial.tensorObjImpl Dial.tensorUnitImpl S ≅ S := Dial.leftUnitorImpl S; i.inv ≫ i.hom = 𝟙 S
open Classical in
noncomputable abbrev JFDiUnLwQRightOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] [HasPullbacks C] (S : JFUMdDialOf C) : Prop := let i : Dial.tensorObjImpl S Dial.tensorUnitImpl ≅ S := Dial.rightUnitorImpl S; i.inv ≫ i.hom = 𝟙 S
end DialecticaUnitLaws
section RegularBimoduleActions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
open Classical in
noncomputable abbrev JFRgBiAcQLeftOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuMonOf C) : (S.X ⊗ S.X) ⟶ S.X := (Bimod.regular S).actLeft
open Classical in
noncomputable abbrev JFRgBiAcQRightOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuMonOf C) : (S.X ⊗ S.X) ⟶ S.X := (Bimod.regular S).actRight
end RegularBimoduleActions
section PrependedChainArrows
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPrChArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (T : JDChainOf C) (X : C), X ⟶ T.2.left
open Classical in
noncomputable abbrev JFPrChArQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrChArQInputOf C) : S.2.1 ⟶ S.1.2.left := ComposableArrows.Precomp.map S.1.2 S.2.2 0 1 (by simp)
open Classical in
noncomputable abbrev JFPrChArQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrChArQInputOf C) : S.2.1 ⟶ S.1.2.left := S.2.2
end PrependedChainArrows
section ShortChainSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShChSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 1
  G : ComposableArrows C 1
  l : F.obj' 0 ⟶ G.obj' 0
  r : F.obj' 1 ⟶ G.obj' 1
  w : F.map' 0 1 ≫ r = l ≫ G.map' 0 1
abbrev JFShChSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShChSqQData C
open Classical in
noncomputable abbrev JFShChSqQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShChSqQInputOf C) : S.F.obj' 0 ⟶ S.G.obj' 0 := (ComposableArrows.homMk₁ (F := S.F) (G := S.G) S.l S.r S.w).app 0
open Classical in
noncomputable abbrev JFShChSqQGivenLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShChSqQInputOf C) : S.F.obj' 0 ⟶ S.G.obj' 0 := S.l
open Classical in
noncomputable abbrev JFShChSqQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShChSqQInputOf C) : S.F.obj' 1 ⟶ S.G.obj' 1 := (ComposableArrows.homMk₁ (F := S.F) (G := S.G) S.l S.r S.w).app 1
open Classical in
noncomputable abbrev JFShChSqQGivenRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShChSqQInputOf C) : S.F.obj' 1 ⟶ S.G.obj' 1 := S.r
end ShortChainSquares
section ActionFunctorComponents
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFAcFnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ M : MonCat.{0}, Action C M × M
open Classical in
noncomputable abbrev JFAcFnCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcFnCpQInputOf C) : S.2.1.V ⟶ S.2.1.V := ((Action.FunctorCategoryEquivalence.functor).obj S.2.1).map (SingleObj.toEnd S.1 S.2.2)
open Classical in
noncomputable abbrev JFAcFnCpQEquivOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcFnCpQInputOf C) : S.2.1.V ⟶ S.2.1.V := (((Action.functorCategoryEquivalence C S.1).functor).obj S.2.1).map (SingleObj.toEnd S.1 S.2.2)
open Classical in
noncomputable abbrev JFAcFnCpQActionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcFnCpQInputOf C) : S.2.1.V ⟶ S.2.1.V := S.2.1.ρ S.2.2
end ActionFunctorComponents
section FiniteActionImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiAcImQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ FintypeCat.{0}
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFFiAcImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiAcImQData C
open Classical in
noncomputable abbrev JFFiAcImQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiAcImQInputOf C) : Prop := ((PreGaloisCategory.functorToAction S.F).map S.f).hom = S.F.map S.f
end FiniteActionImages
section DenseSubsiteRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDnStRsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  J : GrothendieckTopology D
  K : GrothendieckTopology E
  G : D ⥤ E
  [h : G.IsDenseSubsite J K]
  F : Sheaf J C
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFDnStRsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnStRsQData C
open Classical in
noncomputable abbrev JFDnStRsQPreimageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnStRsQInputOf C) : S.F.obj.obj (op S.Y) ⟶ S.F.obj.obj (op S.X) := letI := S.h; Functor.IsDenseSubsite.mapPreimage S.K S.G S.F (S.G.map S.f)
open Classical in
noncomputable abbrev JFDnStRsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnStRsQInputOf C) : S.F.obj.obj (op S.Y) ⟶ S.F.obj.obj (op S.X) := S.F.obj.map S.f.op
end DenseSubsiteRestrictions
section DescentChangeComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDsChCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  I : Type
  J : Type
  X : I → C
  Y : J → C
  A : C
  B : C
  f : ∀ i, X i ⟶ A
  g : ∀ j, Y j ⟶ B
  p : B ⟶ A
  a : J → I
  u : ∀ j, Y j ⟶ X (a j)
  w : ∀ j, u j ≫ f (a j) = g j ≫ p
  D : F.DescentData f
  j : J
abbrev JFDsChCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDsChCpQData C
open Classical in
noncomputable abbrev JFDsChCpQValueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDsChCpQInputOf C) : Prop := ((Pseudofunctor.DescentData.pullFunctor S.F (f := S.f) (f' := S.g) (p := S.p) (α := S.a) (p' := S.u) S.w).obj S.D).obj S.j = (S.F.map (S.u S.j).op.toLoc).toFunctor.obj (S.D.obj (S.a S.j))
end DescentChangeComponents

section
open CategoryTheory
open scoped Simplicial
structure JBTruncatedPairOf where
  X : SimplicialObject (Type 0)
  Y : CosimplicialObject (Type 0)
  n : ℕ
  m : ℕ
  h : m ≤ n
  x : X _⦋n⦌
  w : X _⦋1⦌ → ℝ
  F : Type ⥤ Type
  e : X ⟶ X
noncomputable abbrev JBTruncatedPairWeightOf (z : JBTruncatedPairOf) : ℝ :=
  z.w (z.X.diagonal z.x)
noncomputable abbrev JBTruncatedPairDiagonalOf (z : JBTruncatedPairOf) : ℝ :=
  z.w (z.X.map (SimplexCategory.diag z.n).op z.x)
noncomputable abbrev JBTruncatedPairSimplicialStepsOf (z : JBTruncatedPairOf) : Prop :=
  (SimplicialObject.Truncated.trunc (Type 0) z.n z.m z.h).obj ((SimplicialObject.truncation z.n).obj z.X) = (SimplicialObject.truncation z.m).obj z.X
noncomputable abbrev JBTruncatedPairSimplicialIsoOf (z : JBTruncatedPairOf) : Prop :=
  let i := SimplicialObject.truncationCompTrunc (C := Type 0) z.h
  i.hom.app z.X ≫ i.inv.app z.X = 𝟙 _
noncomputable abbrev JBTruncatedPairSimplicialWhiskerOf (z : JBTruncatedPairOf) : Prop :=
  ((SimplicialObject.Truncated.whiskering (Type 0) (n := z.n) (Type 0)).obj z.F).obj ((SimplicialObject.truncation z.n).obj z.X) = (SimplicialObject.truncation z.n).obj (z.X ⋙ z.F)
noncomputable abbrev JBTruncatedPairCosimplicialStepsOf (z : JBTruncatedPairOf) : Prop :=
  (CosimplicialObject.Truncated.trunc (Type 0) z.n z.m z.h).obj ((CosimplicialObject.truncation z.n).obj z.Y) = (CosimplicialObject.truncation z.m).obj z.Y
noncomputable abbrev JBTruncatedPairCosimplicialIsoOf (z : JBTruncatedPairOf) : Prop :=
  let i := CosimplicialObject.truncationCompTrunc (C := Type 0) z.h
  i.hom.app z.Y ≫ i.inv.app z.Y = 𝟙 _
noncomputable abbrev JBTruncatedPairCosimplicialWhiskerOf (z : JBTruncatedPairOf) : Prop :=
  ((CosimplicialObject.Truncated.whiskering (Type 0) (n := z.n) (Type 0)).obj z.F).obj ((CosimplicialObject.truncation z.n).obj z.Y) = (CosimplicialObject.truncation z.n).obj (z.Y ⋙ z.F)
noncomputable abbrev JBTruncatedPairLeftOf (z : JBTruncatedPairOf) : Prop :=
  (SimplicialObject.Truncated.sk (C := Type 0) z.n).map ((SimplicialObject.skAdj (C := Type 0) z.n).unit.app ((SimplicialObject.truncation (C := Type 0) z.n).obj z.X)) ≫ (SimplicialObject.skAdj (C := Type 0) z.n).counit.app ((SimplicialObject.Truncated.sk (C := Type 0) z.n).obj ((SimplicialObject.truncation (C := Type 0) z.n).obj z.X)) = 𝟙 _
noncomputable abbrev JBTruncatedPairRightOf (z : JBTruncatedPairOf) : Prop :=
  (SimplicialObject.coskAdj (C := Type 0) z.n).unit.app ((SimplicialObject.Truncated.cosk (C := Type 0) z.n).obj ((SimplicialObject.truncation (C := Type 0) z.n).obj z.X)) ≫ (SimplicialObject.Truncated.cosk (C := Type 0) z.n).map ((SimplicialObject.coskAdj (C := Type 0) z.n).counit.app ((SimplicialObject.truncation (C := Type 0) z.n).obj z.X)) = 𝟙 _
noncomputable abbrev JBTruncatedPairSkeletonFaithfulOf (z : JBTruncatedPairOf) : Prop :=
  (SimplicialObject.Truncated.sk.fullyFaithful (C := Type 0) z.n).preimage ((SimplicialObject.Truncated.sk (C := Type 0) z.n).map ((SimplicialObject.truncation (C := Type 0) z.n).map z.e)) = ((SimplicialObject.truncation (C := Type 0) z.n).map z.e)
noncomputable abbrev JBTruncatedPairCoskeletonFaithfulOf (z : JBTruncatedPairOf) : Prop :=
  (SimplicialObject.Truncated.cosk.fullyFaithful (C := Type 0) z.n).preimage ((SimplicialObject.Truncated.cosk (C := Type 0) z.n).map ((SimplicialObject.truncation (C := Type 0) z.n).map z.e)) = ((SimplicialObject.truncation (C := Type 0) z.n).map z.e)

end
section
structure JBRootMotionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  P : RootPairing (Fin n) ℝ E E
  [h : P.IsRootSystem]
  f : P.Aut
  g : P.Aut
  i : Fin n
  x : E
  y : E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBRootMotionWeightOf (z : JBRootMotionOf E) : E :=
  RootPairing.Equiv.weightHom z.P z.f z.x
noncomputable abbrev JBRootMotionWeightEndOf (z : JBRootMotionOf E) : E :=
  RootPairing.Hom.weightHom z.P z.f.toHom z.x
noncomputable abbrev JBRootMotionCoweightOf (z : JBRootMotionOf E) : E :=
  (RootPairing.Equiv.coweightHom z.P z.f).unop z.y
noncomputable abbrev JBRootMotionCoweightEndOf (z : JBRootMotionOf E) : E :=
  (RootPairing.Hom.coweightHom z.P z.f.toHom).unop z.y
noncomputable abbrev JBRootMotionIndexOf (z : JBRootMotionOf E) : Prop :=
  RootPairing.Equiv.indexHom z.P z.f z.i = RootPairing.Hom.indexHom z.P z.f.toHom z.i
noncomputable abbrev JBRootMotionUnitOf (z : JBRootMotionOf E) : Prop :=
  (RootPairing.Equiv.toEndUnit z.P z.f).val = z.f.toHom
noncomputable abbrev JBRootMotionDualOf (z : JBRootMotionOf E) : Prop :=
  (RootPairing.Equiv.coweightHom z.P z.f).unop = z.f.coweightEquiv
noncomputable abbrev JBRootMotionIdentityOf (z : JBRootMotionOf E) : Prop :=
  (RootPairing.Equiv.id z.P).toHom = RootPairing.Hom.id z.P
noncomputable abbrev JBRootMotionCompositeOf (z : JBRootMotionOf E) : Prop :=
  (RootPairing.Equiv.comp z.g z.f).toHom = RootPairing.Hom.comp z.g.toHom z.f.toHom
noncomputable abbrev JBRootMotionReverseOf (z : JBRootMotionOf E) : Prop :=
  (RootPairing.Equiv.comp z.g z.f).coweightEquiv z.y = z.f.coweightEquiv (z.g.coweightEquiv z.y)
noncomputable abbrev JBRootMotionInverseOf (z : JBRootMotionOf E) : Prop :=
  ((RootPairing.Equiv.toEndUnit z.P z.f)⁻¹).val = (RootPairing.Equiv.symm z.P z.P z.f).toHom
noncomputable abbrev JBRootMotionReflectionOf (z : JBRootMotionOf E) : Prop :=
  (RootPairing.Equiv.reflection z.P z.i).weightMap z.x = z.P.reflection z.i z.x
noncomputable abbrev JBRootMotionReconstructOf (z : JBRootMotionOf E) : Prop :=
  let _ := z.h
  (RootPairing.Equiv.mk' z.P z.P z.f.weightEquiv z.f.indexEquiv (fun j => congrFun z.f.root_weightMap j)).weightMap z.x = z.f.weightMap z.x

end
section
structure JBGTwoMotionOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  P : RootPairing (Fin n) ℝ E E
  [h : P.EmbeddedG2]
  [hi : P.IsIrreducible]
  i : Fin n
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBGTwoMotionSumOf (z : JBGTwoMotionOf E) : E :=
  let _ := z.h
  RootPairing.EmbeddedG2.shortAddLongRoot z.P
noncomputable abbrev JBGTwoMotionDirectOf (z : JBGTwoMotionOf E) : E :=
  let _ := z.h
  RootPairing.EmbeddedG2.shortRoot z.P + RootPairing.EmbeddedG2.longRoot z.P
noncomputable abbrev JBGTwoMotionDoubleOf (z : JBGTwoMotionOf E) : Prop :=
  let _ := z.h
  RootPairing.EmbeddedG2.twoShortAddLongRoot z.P = (2 : ℝ) • RootPairing.EmbeddedG2.shortRoot z.P + RootPairing.EmbeddedG2.longRoot z.P
noncomputable abbrev JBGTwoMotionTripleOf (z : JBGTwoMotionOf E) : Prop :=
  let _ := z.h
  RootPairing.EmbeddedG2.threeShortAddLongRoot z.P = (3 : ℝ) • RootPairing.EmbeddedG2.shortRoot z.P + RootPairing.EmbeddedG2.longRoot z.P
noncomputable abbrev JBGTwoMotionHighestOf (z : JBGTwoMotionOf E) : Prop :=
  let _ := z.h
  RootPairing.EmbeddedG2.threeShortAddTwoLongRoot z.P = (3 : ℝ) • RootPairing.EmbeddedG2.shortRoot z.P + (2 : ℝ) • RootPairing.EmbeddedG2.longRoot z.P
noncomputable abbrev JBGTwoMotionListedOf (z : JBGTwoMotionOf E) : Prop :=
  let _ := z.h
  let _ := z.hi
  z.P.root z.i ∈ RootPairing.EmbeddedG2.allRoots z.P
noncomputable abbrev JBGTwoMotionDistinctOf (z : JBGTwoMotionOf E) : Prop :=
  let _ := z.h
  (RootPairing.EmbeddedG2.allRoots z.P).Nodup
noncomputable abbrev JBGTwoMotionLabelOf (z : JBGTwoMotionOf E) : Prop :=
  let _ := z.h
  let _ := z.hi
  (RootPairing.EmbeddedG2.indexEquivAllRoots z.P z.i).val = z.P.root z.i
noncomputable abbrev JBGTwoMotionBasisOf (z : JBGTwoMotionOf E) : Prop :=
  let _ := z.h
  let _ := z.hi
  Submodule.span ℝ (Set.range (RootPairing.EmbeddedG2.basis z.P)) = ⊤

end
section
open scoped Manifold ContDiff
open TopologicalSpace
structure JBSmoothRingTrialOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  U : Opens E
  V : Opens E
  h : U ≤ V
  x : U
  f : C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯
  g : C^∞⟮𝓘(ℝ, E), V; 𝓘(ℝ, ℝ), ℝ⟯
  a : ℝ
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBSmoothRingTrialValueOf (z : JBSmoothRingTrialOf E) : ℝ :=
  ContMDiffMap.evalRingHom (N := ↥z.V) (Set.inclusion z.h z.x) z.f
noncomputable abbrev JBSmoothRingTrialAlgebraOf (z : JBSmoothRingTrialOf E) : ℝ :=
  ContMDiffMap.coeFnAlgHom z.f (Set.inclusion z.h z.x)
noncomputable abbrev JBSmoothRingTrialLinearOf (z : JBSmoothRingTrialOf E) : Prop :=
  ContMDiffMap.coeFnLinearMap z.f = ContMDiffMap.coeFnAddMonoidHom z.f
noncomputable abbrev JBSmoothRingTrialRingOf (z : JBSmoothRingTrialOf E) : Prop :=
  ContMDiffMap.coeFnRingHom z.f = ContMDiffMap.coeFnMonoidHom z.f
noncomputable abbrev JBSmoothRingTrialRestrictionOf (z : JBSmoothRingTrialOf E) : Prop :=
  ContMDiffMap.restrictRingHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ z.h z.f z.x = z.f (Set.inclusion z.h z.x)
noncomputable abbrev JBSmoothRingTrialForgettingOf (z : JBSmoothRingTrialOf E) : Prop :=
  ContMDiffMap.restrictAddMonoidHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ z.h z.f = ContMDiffMap.restrictMonoidHom 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ℝ z.h z.f
noncomputable abbrev JBSmoothRingTrialConstantOf (z : JBSmoothRingTrialOf E) : Prop :=
  (ContMDiffMap.C z.a : C^∞⟮𝓘(ℝ, E), z.V; 𝓘(ℝ, ℝ), ℝ⟯) = ContMDiffMap.const z.a
noncomputable abbrev JBSmoothRingTrialLeftOf (z : JBSmoothRingTrialOf E) : Prop :=
  ContMDiffMap.compLeftRingHom 𝓘(ℝ, E) z.V (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓘(ℝ, ℝ)) (RingHom.id ℝ) contMDiff_id z.f = z.f
noncomputable abbrev JBSmoothRingTrialIdOf (z : JBSmoothRingTrialOf E) : Prop :=
  z.f.comp ContMDiffMap.id = z.f
noncomputable abbrev JBSmoothRingTrialFirstOf (z : JBSmoothRingTrialOf E) : Prop :=
  ContMDiffMap.fst.comp (ContMDiffMap.prodMk z.f z.g) = z.f
noncomputable abbrev JBSmoothRingTrialSecondOf (z : JBSmoothRingTrialOf E) : Prop :=
  ContMDiffMap.snd.comp (ContMDiffMap.prodMk z.f z.g) = z.g

end
section
structure JBTriangleBoundaryOf (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  T : Affine.Triangle ℝ E
  i : Fin 3
  j : Fin 3
  h : i ≠ j
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
noncomputable abbrev JBTriangleBoundaryVertexOf (z : JBTriangleBoundaryOf E) : E :=
  z.T.toPolygon.vertices z.i
noncomputable abbrev JBTriangleBoundaryAugmentedOf (z : JBTriangleBoundaryOf E) : E :=
  z.T.pointsWithCircumcenter (Affine.Simplex.pointIndexEmbedding 2 z.i)
noncomputable abbrev JBTriangleBoundaryEdgesOf (z : JBTriangleBoundaryOf E) : Prop :=
  z.T.toPolygon.HasNondegenerateEdges
noncomputable abbrev JBTriangleBoundaryIndependentOf (z : JBTriangleBoundaryOf E) : Prop :=
  z.T.toPolygon.HasNondegenerateVertices ℝ
noncomputable abbrev JBTriangleBoundaryRecoverOf (z : JBTriangleBoundaryOf E) : Prop :=
  z.T.toPolygon.toTriangle ℝ z.T.toPolygon_hasNondegenerateVertices = z.T
noncomputable abbrev JBTriangleBoundaryEdgeOf (z : JBTriangleBoundaryOf E) : Prop :=
  z.T.toPolygon.edgeSet ℝ z.i = z.T.toPolygon.edgePath ℝ z.i '' Set.Icc (0 : ℝ) 1
noncomputable abbrev JBTriangleBoundaryBoundaryOf (z : JBTriangleBoundaryOf E) : Prop :=
  z.T.toPolygon.boundary ℝ = ⋃ i, z.T.toPolygon.edgeSet ℝ i
noncomputable abbrev JBTriangleBoundaryPointOf (z : JBTriangleBoundaryOf E) : Prop :=
  z.T.points z.i = Finset.univ.affineCombination ℝ z.T.pointsWithCircumcenter (Affine.Simplex.pointWeightsWithCircumcenter z.i)
noncomputable abbrev JBTriangleBoundaryCenterOf (z : JBTriangleBoundaryOf E) : Prop :=
  z.T.circumcenter = Finset.univ.affineCombination ℝ z.T.pointsWithCircumcenter (Affine.Simplex.circumcenterWeightsWithCircumcenter 2)
noncomputable abbrev JBTriangleBoundaryCentroidOf (z : JBTriangleBoundaryOf E) : Prop :=
  Finset.univ.centroid ℝ z.T.points = Finset.univ.affineCombination ℝ z.T.pointsWithCircumcenter (Affine.Simplex.centroidWeightsWithCircumcenter Finset.univ)
noncomputable abbrev JBTriangleBoundaryReflectOf (z : JBTriangleBoundaryOf E) : Prop :=
  ∑ k, Affine.Simplex.reflectionCircumcenterWeightsWithCircumcenter z.i z.j k = 1

end
section MonLaxCarrierRecovery
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFMnLxRcQRestoredOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuMonOf C) : C := ((Mon.EquivLaxMonoidalFunctorPUnit.laxMonoidalToMon C).obj ((Mon.EquivLaxMonoidalFunctorPUnit.monToLaxMonoidal.{0} C).obj S)).X
open Classical in
noncomputable abbrev JFMnLxRcQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFMoDuMonOf C) : C := S.X
end MonLaxCarrierRecovery
section AddMonLaxCarrierRecovery
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFAdMnLxRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := CategoryTheory.AddMon C
open Classical in
noncomputable abbrev JFAdMnLxRcQRestoredOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFAdMnLxRcQInputOf C) : C := ((AddMon.EquivLaxMonoidalFunctorPUnit.laxMonoidalToAddMon C).obj ((AddMon.EquivLaxMonoidalFunctorPUnit.addMonToLaxMonoidal.{0} C).obj S)).X
open Classical in
noncomputable abbrev JFAdMnLxRcQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFAdMnLxRcQInputOf C) : C := S.X
end AddMonLaxCarrierRecovery
section BicategoryMateInversion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiMtIvQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  U : C
  V : C
  g : X ⟶ U
  h : Y ⟶ V
  l : X ⟶ Y
  r : Y ⟶ X
  f : U ⟶ V
  k : V ⟶ U
  a : Bicategory.Adjunction l r
  b : Bicategory.Adjunction f k
  t : (g ≫ f) ⟶ (l ≫ h)
abbrev JFBiMtIvQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiMtIvQData C
open Classical in
noncomputable abbrev JFBiMtIvQRestoreOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiMtIvQInputOf C) : Prop := let e := Bicategory.mateEquiv (g := S.g) (h := S.h) S.a S.b; e.symm (e S.t) = S.t
end BicategoryMateInversion
section FullSubcategoryInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuScInQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  Q : ObjectProperty C
  h : P ≤ Q
  X : P.FullSubcategory
  Y : P.FullSubcategory
  f : X ⟶ Y
abbrev JFFuScInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuScInQData C
open Classical in
noncomputable abbrev JFFuScInQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuScInQInputOf C) : S.X.obj ⟶ S.Y.obj := ((ObjectProperty.ιOfLE S.h).map S.f).hom
open Classical in
noncomputable abbrev JFFuScInQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuScInQInputOf C) : S.X.obj ⟶ S.Y.obj := S.f.hom
end FullSubcategoryInclusions
section BicategoryYonedaMaps
open CategoryTheory CategoryTheory.Limits Opposite
open Bicategory.Opposite Opposite Pseudofunctor StrongTrans
abbrev JFBiYnMpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := Σ X Y Z : C, (X ⟶ Y) × (Y ⟶ Z)
open Classical in
noncomputable abbrev JFBiYnMpQPostOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiYnMpQInputOf C) : Prop := ((Bicategory.yoneda.map S.2.2.2.2).app (op S.1)).toFunctor.obj S.2.2.2.1 = S.2.2.2.1 ≫ S.2.2.2.2
end BicategoryYonedaMaps
section CostructuredGrothendieckProjection
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFCoGrPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (D : Cat.{0,0}) (L : C ⥤ D), Grothendieck (CostructuredArrow.functor L)
open Classical in
noncomputable abbrev JFCoGrPrQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGrPrQInputOf C) : C := (CostructuredArrow.grothendieckProj S.2.1).obj S.2.2
open Classical in
noncomputable abbrev JFCoGrPrQFiberOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGrPrQInputOf C) : C := S.2.2.fiber.left
end CostructuredGrothendieckProjection
section RestrictedCommaLeftEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmLfIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [pi : P.RespectsIso]
  [qi : Q.RespectsIso]
  [wi : W.RespectsIso]
  H : A ⥤ C
  e : L ≅ H
  X : P.Comma L R Q W
abbrev JFCmLfIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmLfIsQData C
open Classical in
noncomputable abbrev JFCmLfIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmLfIsQInputOf C) : S.H.obj S.X.left ⟶ S.R.obj S.X.right := letI := S.q; letI := S.w; letI := S.pi; letI := S.qi; letI := S.wi; ((MorphismProperty.Comma.mapLeftIso (P := S.P) (Q := S.Q) (W := S.W) S.R S.e).functor.obj S.X).hom
open Classical in
noncomputable abbrev JFCmLfIsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmLfIsQInputOf C) : S.H.obj S.X.left ⟶ S.R.obj S.X.right := S.e.inv.app S.X.left ≫ S.X.hom
end RestrictedCommaLeftEquivalence
section RestrictedCommaRightEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmRtIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  L : A ⥤ C
  R : B ⥤ C
  P : MorphismProperty C
  Q : MorphismProperty A
  W : MorphismProperty B
  [q : Q.IsMultiplicative]
  [w : W.IsMultiplicative]
  [pi : P.RespectsIso]
  [qi : Q.RespectsIso]
  [wi : W.RespectsIso]
  H : B ⥤ C
  e : R ≅ H
  X : P.Comma L R Q W
abbrev JFCmRtIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmRtIsQData C
open Classical in
noncomputable abbrev JFCmRtIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmRtIsQInputOf C) : S.L.obj S.X.left ⟶ S.H.obj S.X.right := letI := S.q; letI := S.w; letI := S.pi; letI := S.qi; letI := S.wi; ((MorphismProperty.Comma.mapRightIso (P := S.P) (Q := S.Q) (W := S.W) S.L S.e).functor.obj S.X).hom
open Classical in
noncomputable abbrev JFCmRtIsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmRtIsQInputOf C) : S.L.obj S.X.left ⟶ S.H.obj S.X.right := S.X.hom ≫ S.e.hom.app S.X.right
end RestrictedCommaRightEquivalence
section RestrictedOverBaseChange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlRsPtQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [h : P.HasPullbacksAlong f]
  [a : P.IsStableUnderBaseChangeAlong f]
  [b : Q.IsStableUnderBaseChange]
  Z : P.Over Q Y
abbrev JFSlRsPtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlRsPtQData C
open Classical in
noncomputable abbrev JFSlRsPtQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlRsPtQInputOf C) : (letI := S.q; letI := S.h; pullback S.Z.hom S.f) ⟶ S.X := letI := S.q; letI := S.h; letI := S.a; letI := S.b; ((MorphismProperty.Over.pullback S.P S.Q S.f).obj S.Z).hom
open Classical in
noncomputable abbrev JFSlRsPtQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlRsPtQInputOf C) : (letI := S.q; letI := S.h; pullback S.Z.hom S.f) ⟶ S.X := letI := S.q; letI := S.h; pullback.snd S.Z.hom S.f
end RestrictedOverBaseChange
section RestrictedUnderBaseChange
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsRsPoQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  [h : P.HasPushoutsAlong f]
  [a : P.IsStableUnderCobaseChangeAlong f]
  [b : Q.IsStableUnderCobaseChange]
  Z : P.Under Q X
abbrev JFCsRsPoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsRsPoQData C
open Classical in
noncomputable abbrev JFCsRsPoQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsRsPoQInputOf C) : S.Y ⟶ (letI := S.q; letI := S.h; pushout S.Z.hom S.f) := letI := S.q; letI := S.h; letI := S.a; letI := S.b; ((MorphismProperty.Under.pushout S.P S.Q S.f).obj S.Z).hom
open Classical in
noncomputable abbrev JFCsRsPoQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsRsPoQInputOf C) : S.Y ⟶ (letI := S.q; letI := S.h; pushout S.Z.hom S.f) := letI := S.q; letI := S.h; pushout.inr S.Z.hom S.f
end RestrictedUnderBaseChange
section IndexedCategoryProjection
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFIxCtPrQProjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFIDCoGrothendieckOf C) : C := (Pseudofunctor.CoGrothendieck.forget S.1).obj S.2
end IndexedCategoryProjection
section QuotientFunctorImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQtFnImQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  r : HomRel D
  F : D ⥤ C
  h : ∀ (x y : D) (f g : x ⟶ y), r f g → F.map f = F.map g
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFQtFnImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQtFnImQData C
open Classical in
noncomputable abbrev JFQtFnImQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQtFnImQInputOf C) : S.F.obj S.X ⟶ S.F.obj S.Y := (CategoryTheory.Quotient.lift S.r S.F S.h).map ((CategoryTheory.Quotient.functor S.r).map S.f)
open Classical in
noncomputable abbrev JFQtFnImQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQtFnImQInputOf C) : S.F.obj S.X ⟶ S.F.obj S.Y := S.F.map S.f
end QuotientFunctorImages
section CategorySumSwap
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSumSwQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : Cat.{0,0}, C ⊕ D
open Classical in
noncomputable abbrev JFSumSwQRestoreOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSumSwQInputOf C) : JFSumSwQInputOf C := ⟨S.1, (CategoryTheory.Sum.swap S.1 C).obj ((CategoryTheory.Sum.swap C S.1).obj S.2)⟩
end CategorySumSwap
section HypercoverCylinderCharts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyCyChQData (C : Type) [Leanify.Types.SmallCategory C] [HasPullbacks C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E.Hom F
  g : E.Hom F
  i : (PreOneHypercover.cylinder f g).I₀
abbrev JFHyCyChQInputOf (C : Type) [Leanify.Types.SmallCategory C] [HasPullbacks C] := JFHyCyChQData C
open Classical in
noncomputable abbrev JFHyCyChQStructureOf {C : Type} [Leanify.Types.SmallCategory C] [HasPullbacks C] (S : JFHyCyChQInputOf C) : (PreOneHypercover.cylinder S.f S.g).X S.i ⟶ S.X := (PreOneHypercover.cylinder S.f S.g).f S.i
open Classical in
noncomputable abbrev JFHyCyChQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] [HasPullbacks C] (S : JFHyCyChQInputOf C) : (PreOneHypercover.cylinder S.f S.g).X S.i ⟶ S.X := (PreOneHypercover.cylinderHom S.f S.g).h₀ S.i ≫ S.E.f S.i.1
end HypercoverCylinderCharts
section HypercoverChartImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyChImQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  X : D
  F : D ⥤ C
  E : PreOneHypercover.{0} X
  i : E.I₀
  j : E.I₀
  k : E.I₁ i j
abbrev JFHyChImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyChImQData C
open Classical in
noncomputable abbrev JFHyChImQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyChImQInputOf C) : S.F.obj (S.E.Y S.k) ⟶ S.F.obj (S.E.X S.i) := (S.E.map S.F).p₁ (i₁ := S.i) (i₂ := S.j) S.k
open Classical in
noncomputable abbrev JFHyChImQLeftImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyChImQInputOf C) : S.F.obj (S.E.Y S.k) ⟶ S.F.obj (S.E.X S.i) := S.F.map (S.E.p₁ S.k)
open Classical in
noncomputable abbrev JFHyChImQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyChImQInputOf C) : S.F.obj (S.E.Y S.k) ⟶ S.F.obj (S.E.X S.j) := (S.E.map S.F).p₂ (i₁ := S.i) (i₂ := S.j) S.k
open Classical in
noncomputable abbrev JFHyChImQRightImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyChImQInputOf C) : S.F.obj (S.E.Y S.k) ⟶ S.F.obj (S.E.X S.j) := S.F.map (S.E.p₂ S.k)
end HypercoverChartImages
section PrestackMorphismSheaves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrStMSQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  J : GrothendieckTopology C
  X : C
  M : F.obj (.mk (op X))
  N : F.obj (.mk (op X))
abbrev JFPrStMSQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrStMSQData C
open Classical in
noncomputable abbrev JFPrStMSQPrestackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrStMSQInputOf C) : Prop := S.F.IsPrestack S.J
open Classical in
noncomputable abbrev JFPrStMSQSheafOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrStMSQInputOf C) : Prop := Presheaf.IsSheaf (S.J.over S.X) (S.F.presheafHom S.M S.N)
end PrestackMorphismSheaves
section FourArrowFaceComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrArFcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : C
  B : C
  D : C
  E : C
  H : C
  f : A ⟶ B
  g : B ⟶ D
  h : D ⟶ E
  k : E ⟶ H
abbrev JFFrArFcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrArFcQData C
open Classical in
noncomputable abbrev JFFrArFcQFirstFaceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.A ⟶ S.B := (ComposableArrows.fourδ₁Toδ₀ S.f S.g S.h S.k (S.f ≫ S.g) rfl).app 0
open Classical in
noncomputable abbrev JFFrArFcQFirstArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.A ⟶ S.B := S.f
open Classical in
noncomputable abbrev JFFrArFcQSecondFaceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.B ⟶ S.D := (ComposableArrows.fourδ₂Toδ₁ S.f S.g S.h S.k (S.f ≫ S.g) (S.g ≫ S.h) rfl rfl).app 1
open Classical in
noncomputable abbrev JFFrArFcQSecondArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.B ⟶ S.D := S.g
open Classical in
noncomputable abbrev JFFrArFcQThirdFaceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.D ⟶ S.E := (ComposableArrows.fourδ₃Toδ₂ S.f S.g S.h S.k (S.g ≫ S.h) (S.h ≫ S.k) rfl rfl).app 2
open Classical in
noncomputable abbrev JFFrArFcQThirdArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.D ⟶ S.E := S.h
open Classical in
noncomputable abbrev JFFrArFcQFourthFaceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.E ⟶ S.H := (ComposableArrows.fourδ₄Toδ₃ S.f S.g S.h S.k (S.h ≫ S.k) rfl).app 3
open Classical in
noncomputable abbrev JFFrArFcQFourthArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrArFcQInputOf C) : S.E ⟶ S.H := S.k
end FourArrowFaceComponents
section PseudoelementImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsElImQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
  x : Abelian.Pseudoelement X
abbrev JFPsElImQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFPsElImQData C
open Classical in
noncomputable abbrev JFPsElImQCompositionOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPsElImQInputOf C) : Prop := Abelian.Pseudoelement.pseudoApply (S.f ≫ S.g) S.x = Abelian.Pseudoelement.pseudoApply S.g (Abelian.Pseudoelement.pseudoApply S.f S.x)
end PseudoelementImages
section LocalizedTensorUnits
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFLcTsUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  [m : MonoidalCategory D]
  W : MorphismProperty D
  [w : W.IsMonoidal]
  L : D ⥤ C
  [l : L.IsLocalization W]
  U : C
  e : L.obj (𝟙_ D) ≅ U
  X : C
abbrev JFLcTsUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcTsUnQData C
open Classical in
noncomputable abbrev JFLcTsUnQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcTsUnQInputOf C) : C := (letI := S.m; letI := S.w; letI := S.l; ((Localization.Monoidal.tensorBifunctor S.L S.W S.e).obj S.U).obj S.X)
open Classical in
noncomputable abbrev JFLcTsUnQLeftMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcTsUnQInputOf C) : (letI := S.m; letI := S.w; letI := S.l; ((Localization.Monoidal.tensorBifunctor S.L S.W S.e).obj S.U).obj S.X) ⟶ S.X := letI := S.m; letI := S.w; letI := S.l; (Localization.Monoidal.leftUnitor S.L S.W S.e).hom.app S.X
open Classical in
noncomputable abbrev JFLcTsUnQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcTsUnQInputOf C) : C := (letI := S.m; letI := S.w; letI := S.l; ((Localization.Monoidal.tensorBifunctor S.L S.W S.e).obj S.X).obj S.U)
open Classical in
noncomputable abbrev JFLcTsUnQRightMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcTsUnQInputOf C) : (letI := S.m; letI := S.w; letI := S.l; ((Localization.Monoidal.tensorBifunctor S.L S.W S.e).obj S.X).obj S.U) ⟶ S.X := letI := S.m; letI := S.w; letI := S.l; (Localization.Monoidal.rightUnitor S.L S.W S.e).hom.app S.X
end LocalizedTensorUnits
section RightLiftWhiskerMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtLiWhQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  E : C
  f : B ⟶ A
  g : D ⟶ A
  T : Bicategory.RightLift f g
  h : E ⟶ D
abbrev JFRtLiWhQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRtLiWhQData C
open Classical in
noncomputable abbrev JFRtLiWhQCompositeOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRtLiWhQInputOf C) : Prop := (S.T.whisker S.h).lift = S.h ≫ S.T.lift
end RightLiftWhiskerMaps
section CospanAssociatorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsAsCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  I : Cat.{0,0}
  J : Cat.{0,0}
  K : Cat.{0,0}
  M : Cat.{0,0}
  N : Cat.{0,0}
  P : Cat.{0,0}
  F : A ⥤ B
  G : D ⥤ B
  L : E ⥤ H
  R : I ⥤ H
  U : J ⥤ K
  V : M ⥤ K
  W : N ⥤ C
  Z : P ⥤ C
  t : CatCospanTransform F G L R
  u : CatCospanTransform L R U V
  w : CatCospanTransform U V W Z
  X : B
abbrev JFCsAsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsAsCpQData C
open Classical in
noncomputable abbrev JFCsAsCpQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsAsCpQInputOf C) : S.w.base.obj (S.u.base.obj (S.t.base.obj S.X)) ⟶ S.w.base.obj (S.u.base.obj (S.t.base.obj S.X)) := (CatCospanTransform.associator S.t S.u S.w).hom.base.app S.X
open Classical in
noncomputable abbrev JFCsAsCpQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsAsCpQInputOf C) : S.w.base.obj (S.u.base.obj (S.t.base.obj S.X)) ⟶ S.w.base.obj (S.u.base.obj (S.t.base.obj S.X)) := 𝟙 (S.w.base.obj (S.u.base.obj (S.t.base.obj S.X)))
end CospanAssociatorComponents
section ExactChainWindows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEcChWnQData (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] where
  n : ℕ
  S : ComposableArrows C n
  h : S.IsComplex
  i : ℕ
  hi : i + 2 ≤ n
abbrev JFEcChWnQInputOf (C : Type) [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] := JFEcChWnQData C
open Classical in
noncomputable abbrev JFEcChWnQGlobalOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JFEcChWnQInputOf C) : Prop := S.S.Exact
open Classical in
noncomputable abbrev JFEcChWnQLocalOf {C : Type} [Leanify.Types.SmallCategory C] [HasZeroMorphisms C] (S : JFEcChWnQInputOf C) : Prop := (S.S.sc S.h S.i S.hi).Exact
end ExactChainWindows
section StructuredArrowBaseMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStArBcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⥤ C
  X : C
  Y : C
  f : X ⟶ Y
  A : StructuredArrow Y F
abbrev JFStArBcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStArBcQData C
open Classical in
noncomputable abbrev JFStArBcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArBcQInputOf C) : S.X ⟶ S.F.obj S.A.right := ((StructuredArrow.map S.f).obj S.A).hom
open Classical in
noncomputable abbrev JFStArBcQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArBcQInputOf C) : S.X ⟶ S.F.obj S.A.right := S.f ≫ S.A.hom
end StructuredArrowBaseMaps
section CostructuredArrowBaseMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsArBcQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⥤ C
  X : C
  Y : C
  f : X ⟶ Y
  A : CostructuredArrow F X
abbrev JFCsArBcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsArBcQData C
open Classical in
noncomputable abbrev JFCsArBcQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsArBcQInputOf C) : S.F.obj S.A.left ⟶ S.Y := ((CostructuredArrow.map S.f).obj S.A).hom
open Classical in
noncomputable abbrev JFCsArBcQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsArBcQInputOf C) : S.F.obj S.A.left ⟶ S.Y := S.A.hom ≫ S.f
end CostructuredArrowBaseMaps
section MonicSliceArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMnSlArQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : MonoOver X
  B : MonoOver X
  f : A.obj.left ⟶ B.obj.left
  h : f ≫ B.arrow = A.arrow
abbrev JFMnSlArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMnSlArQData C
open Classical in
noncomputable abbrev JFMnSlArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnSlArQInputOf C) : S.A.obj.left ⟶ S.B.obj.left := (MonoOver.homMk (f := S.A) (g := S.B) S.f S.h).hom.left
open Classical in
noncomputable abbrev JFMnSlArQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMnSlArQInputOf C) : S.A.obj.left ⟶ S.B.obj.left := S.f
end MonicSliceArrows
section OppositeSquareComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpSqCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  T : D ⥤ E
  L : D ⥤ H
  R : E ⥤ C
  B : H ⥤ C
  t : TwoSquare T L R B
  X : D
abbrev JFOpSqCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpSqCpQData C
open Classical in
noncomputable abbrev JFOpSqCpQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqCpQInputOf C) : S.R.obj (S.T.obj S.X) ⟶ S.B.obj (S.L.obj S.X) := (S.t.op.natTrans.app (op S.X)).unop
open Classical in
noncomputable abbrev JFOpSqCpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpSqCpQInputOf C) : S.R.obj (S.T.obj S.X) ⟶ S.B.obj (S.L.obj S.X) := S.t.natTrans.app S.X
end OppositeSquareComponents
section JoinEdgeTransformations
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFJnEgTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ D : Cat.{0,0}, C × D
open Classical in
noncomputable abbrev JFJnEgTrQEdgeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnEgTrQInputOf C) : Prop := (Join.edgeTransform C S.1).app S.2 = Join.edge S.2.1 S.2.2
end JoinEdgeTransformations
section LeftFractionRefinements
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFLfFrRfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (W : MorphismProperty C) (X Y : C), W.LeftFraction X Y × W.LeftFraction X Y
open Classical in
noncomputable abbrev JFLfFrRfQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfFrRfQInputOf C) : Prop := MorphismProperty.LeftFractionRel S.2.2.2.1 S.2.2.2.2
open Classical in
noncomputable abbrev JFLfFrRfQReverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfFrRfQInputOf C) : Prop := MorphismProperty.LeftFractionRel S.2.2.2.2 S.2.2.2.1
end LeftFractionRefinements
section HypercoverTotalIndices
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFHyToIxQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X : C) (E : PreOneHypercover.{0} X), E.I₁'
open Classical in
noncomputable abbrev JFHyToIxQTotalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyToIxQInputOf C) : C := S.2.1.Y' S.2.2
open Classical in
noncomputable abbrev JFHyToIxQChartOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyToIxQInputOf C) : C := S.2.1.Y S.2.2.2
end HypercoverTotalIndices
section FormalCechDegrees
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFFmChDgQInputOf (C : Type) [Leanify.Types.SmallCategory C] [HasFiniteProducts C] := JFFormalSumOf C × SimplexCategory
open Classical in
noncomputable abbrev JFFmChDgQDegreeOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] (S : JFFmChDgQInputOf C) : JFFormalSumOf C := S.1.cech.obj (op S.2)
open Classical in
noncomputable abbrev JFFmChDgQPowerOf {C : Type} [Leanify.Types.SmallCategory C] [HasFiniteProducts C] (S : JFFmChDgQInputOf C) : JFFormalSumOf C := S.1.power (ToType S.2)
end FormalCechDegrees
section SingleFunctorImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSgFnImQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  M : AddMonCat.{0}
  [s : HasShift E M]
  [t : HasShift C M]
  F : SingleFunctors D E M
  G : E ⥤ C
  [h : G.CommShift M]
  X : D
  m : M
abbrev JFSgFnImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSgFnImQData C
open Classical in
noncomputable abbrev JFSgFnImQPostOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSgFnImQInputOf C) : C := letI := S.s; letI := S.t; letI := S.h; ((S.F.postcomp S.G).functor S.m).obj S.X
open Classical in
noncomputable abbrev JFSgFnImQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSgFnImQInputOf C) : C := letI := S.s; S.G.obj ((S.F.functor S.m).obj S.X)
end SingleFunctorImages
section CompositeAdjunctionCells
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCpAdClQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  F : X ⟶ Y
  G : Y ⟶ X
  L : Y ⟶ Z
  R : Z ⟶ Y
  a : Bicategory.Adjunction F G
  b : Bicategory.Adjunction L R
abbrev JFCpAdClQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFCpAdClQData C
open Classical in
noncomputable abbrev JFCpAdClQUnitOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFCpAdClQInputOf C) : Prop := (S.a.comp S.b).unit = Bicategory.Adjunction.compUnit S.a S.b
open Classical in
noncomputable abbrev JFCpAdClQCounitOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFCpAdClQInputOf C) : Prop := (S.a.comp S.b).counit = Bicategory.Adjunction.compCounit S.a S.b
end CompositeAdjunctionCells

section
structure JBProjectiveTrialOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  n : ℕ
  x : Fin n → E
  f : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
  T : Fin n → E →L[ℝ] E
  S : Fin n → Submodule ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBProjectiveTrialLiftOf (z : JBProjectiveTrialOf E) : ℝ :=
  (PiTensorProduct.liftIsometry ℝ (fun _ : Fin z.n => E) ℝ z.f) (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBProjectiveTrialDirectOf (z : JBProjectiveTrialOf E) : ℝ :=
  PiTensorProduct.liftEquiv ℝ (fun _ : Fin z.n => E) ℝ z.f (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBProjectiveTrialPureOf (z : JBProjectiveTrialOf E) : Prop :=
  PiTensorProduct.tprodL ℝ z.x = (PiTensorProduct.tprod ℝ z.x)
noncomputable abbrev JBProjectiveTrialBoundOf (z : JBProjectiveTrialOf E) : Prop :=
  PiTensorProduct.projectiveSeminorm (PiTensorProduct.tprod ℝ z.x) ≤ ∏ i, ‖z.x i‖
noncomputable abbrev JBProjectiveTrialCostOf (z : JBProjectiveTrialOf E) : Prop :=
  PiTensorProduct.projectiveSeminormAux (E := (fun _ : Fin z.n => E)) (FreeAddMonoid.of ((1 : ℝ),z.x)) = ∏ i, ‖z.x i‖
noncomputable abbrev JBProjectiveTrialMapOf (z : JBProjectiveTrialOf E) : Prop :=
  (PiTensorProduct.mapL z.T).toLinearMap = PiTensorProduct.map (fun i => (z.T i).toLinearMap)
noncomputable abbrev JBProjectiveTrialMultilinearOf (z : JBProjectiveTrialOf E) : Prop :=
  PiTensorProduct.mapLMultilinear ℝ (fun _ : Fin z.n => E) (fun _ : Fin z.n => E) z.T = (PiTensorProduct.mapL z.T)
noncomputable abbrev JBProjectiveTrialMonoidOf (z : JBProjectiveTrialOf E) : Prop :=
  PiTensorProduct.mapLMonoidHom z.T = (PiTensorProduct.mapL z.T)
noncomputable abbrev JBProjectiveTrialInclusionOf (z : JBProjectiveTrialOf E) : Prop :=
  PiTensorProduct.mapLIncl z.S = PiTensorProduct.mapL (fun i => (z.S i).subtypeL)
noncomputable abbrev JBProjectiveTrialOperatorOf (z : JBProjectiveTrialOf E) : Prop :=
  ‖(PiTensorProduct.mapL z.T)‖ ≤ ∏ i, ‖z.T i‖

end
section
open CliffordAlgebra
open scoped DualNumber Quaternion
structure JBCliffordTrialOf (R : Type) [CommRing R] where
  a : R
  b : R
  r : R
  s : R
  q : ℍ[R,a,0,b]
  x : ℝ
  c : ℂ
variable {R : Type} [CommRing R]
noncomputable abbrev JBCliffordTrialImageOf (z : JBCliffordTrialOf R) : ℂ :=
  CliffordAlgebraComplex.toComplex (CliffordAlgebraComplex.ofComplex z.c)
noncomputable abbrev JBCliffordTrialScalarOf (z : JBCliffordTrialOf R) : ℂ :=
  z.c
noncomputable abbrev JBCliffordTrialComplexOf (z : JBCliffordTrialOf R) : Prop :=
  CliffordAlgebraComplex.equiv (ι CliffordAlgebraComplex.Q z.x) = z.x • Complex.I
noncomputable abbrev JBCliffordTrialRingOf (z : JBCliffordTrialOf R) : Prop :=
  CliffordAlgebraRing.equiv (CliffordAlgebraRing.equiv.symm z.r) = z.r
noncomputable abbrev JBCliffordTrialDualOf (z : JBCliffordTrialOf R) : Prop :=
  CliffordAlgebraDualNumber.equiv (ι (0 : QuadraticForm R R) z.r) = z.r • (DualNumber.eps : R[ε])
noncomputable abbrev JBCliffordTrialQuaternionOf (z : JBCliffordTrialOf R) : Prop :=
  CliffordAlgebraQuaternion.toQuaternion (CliffordAlgebraQuaternion.ofQuaternion z.q) = z.q
noncomputable abbrev JBCliffordTrialPlaneOf (z : JBCliffordTrialOf R) : Prop :=
  CliffordAlgebraQuaternion.equiv (ι (CliffordAlgebraQuaternion.Q z.a z.b) (z.r,z.s)) = ⟨0,z.r,z.s,0⟩
noncomputable abbrev JBCliffordTrialFirstOf (z : JBCliffordTrialOf R) : Prop :=
  (CliffordAlgebraQuaternion.quaternionBasis z.a z.b).i = ι (CliffordAlgebraQuaternion.Q z.a z.b) (1,0)
noncomputable abbrev JBCliffordTrialSecondOf (z : JBCliffordTrialOf R) : Prop :=
  (CliffordAlgebraQuaternion.quaternionBasis z.a z.b).j = ι (CliffordAlgebraQuaternion.Q z.a z.b) (0,1)
noncomputable abbrev JBCliffordTrialThirdOf (z : JBCliffordTrialOf R) : Prop :=
  let B := CliffordAlgebraQuaternion.quaternionBasis z.a z.b
  B.k = B.i * B.j

end
section
open CategoryTheory SSet
open scoped Simplicial
structure JBRelativeStageOf where
  X : SSet.{0}
  Y : SSet.{0}
  i : X ⟶ Y
  [h : Mono i]
  d : ℕ
  c : SSet.relativeCellComplexOfMono.Cell i d
  w : Y _⦋d⦌ → ℝ
  e : (SSet.relativeCellComplex Y).Cells
noncomputable abbrev JBRelativeStageWeightOf (z : JBRelativeStageOf) : ℝ :=
  z.w (SSet.yonedaEquiv z.c.map)
noncomputable abbrev JBRelativeStageOriginalOf (z : JBRelativeStageOf) : ℝ :=
  z.w z.c.simplex
noncomputable abbrev JBRelativeStageInitialOf (z : JBRelativeStageOf) : Prop :=
  SSet.skeletonOfMono z.i 0 = SSet.Subcomplex.range z.i
noncomputable abbrev JBRelativeStageStageOf (z : JBRelativeStageOf) : Prop :=
  SSet.skeletonOfMono z.i z.d = SSet.Subcomplex.range z.i ⊔ z.Y.skeleton z.d
noncomputable abbrev JBRelativeStageCoverOf (z : JBRelativeStageOf) : Prop :=
  (⨆ n, SSet.skeletonOfMono z.i n) = ⊤
noncomputable abbrev JBRelativeStageBoundaryOf (z : JBRelativeStageOf) : Prop :=
  (SSet.skeletonOfMono z.i z.d).preimage z.c.map = ∂Δ[z.d]
noncomputable abbrev JBRelativeStageSquareOf (z : JBRelativeStageOf) : Prop :=
  (SSet.relativeCellComplexOfMono.t z.i z.d) ≫ (SSet.relativeCellComplexOfMono.r z.i z.d) = (SSet.relativeCellComplexOfMono.l z.i z.d) ≫ (SSet.relativeCellComplexOfMono.b z.i z.d)
noncomputable abbrev JBRelativeStageSummandOf (z : JBRelativeStageOf) : Prop :=
  z.c.ιSigmaBoundary ≫ (SSet.relativeCellComplexOfMono.l z.i z.d) = ∂Δ[z.d].ι ≫ z.c.ιSigmaStdSimplex
noncomputable abbrev JBRelativeStageImageOf (z : JBRelativeStageOf) : Prop :=
  z.c.ιSigmaStdSimplex ≫ (SSet.relativeCellComplexOfMono.b z.i z.d) ≫ SSet.Subcomplex.ι _ = z.c.map
noncomputable abbrev JBRelativeStageComplexOf (z : JBRelativeStageOf) : Prop :=
  let _ := z.h
  (SSet.relativeCellComplexOfMono z.i).F.obj z.d = (SSet.skeletonOfMono z.i z.d : SSet)
noncomputable abbrev JBRelativeStageBijectionOf (z : JBRelativeStageOf) : Prop :=
  (SSet.relativeCellComplexCellsEquiv (X := z.Y)).symm (SSet.relativeCellComplexCellsEquiv (X := z.Y) z.e) = z.e

end
section
open CategoryTheory SSet
open scoped Simplicial
structure JBPairedHornOf where
  X : SSet.{0}
  A : X.Subcomplex
  P : A.Pairing
  [h : P.IsProper]
  f : P.RankFunction ℕ
  j : ℕ
  c : f.Cell j
  w : X.S → ℝ
noncomputable abbrev JBPairedHornWeightOf (z : JBPairedHornOf) : ℝ :=
  let _ := z.h
  z.w (z.f.mapN z.c.type₂)
noncomputable abbrev JBPairedHornSimplexOf (z : JBPairedHornOf) : ℝ :=
  z.w (SSet.S.mk z.c.s.val.simplex)
noncomputable abbrev JBPairedHornPartnerOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.f.mapN z.c.type₁ = SSet.S.mk (z.P.p z.c.s).val.simplex
noncomputable abbrev JBPairedHornBasicOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.f.basicCell z.j z.c = (SSet.horn (z.c.dim + 1) z.c.index).ι
noncomputable abbrev JBPairedHornRangeOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  SSet.Subcomplex.range z.c.map = (z.P.p z.c.s).val.subcomplex
noncomputable abbrev JBPairedHornStageOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.f.relativeCellComplex.F.obj z.j = (z.f.filtration z.j : SSet)
noncomputable abbrev JBPairedHornSuccessorOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.c.mapToSucc ≫ (z.f.filtration (Order.succ z.j)).ι = z.c.map
noncomputable abbrev JBPairedHornHornOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.c.mapHorn ≫ (z.f.filtration z.j).ι = z.c.horn.ι ≫ z.c.map
noncomputable abbrev JBPairedHornTopOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.c.ιSigmaHorn ≫ z.f.t z.j = z.c.mapHorn
noncomputable abbrev JBPairedHornBottomOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.c.ιSigmaStdSimplex ≫ z.f.b z.j = z.c.mapToSucc
noncomputable abbrev JBPairedHornSquareOf (z : JBPairedHornOf) : Prop :=
  let _ := z.h
  z.f.t z.j ≫ SSet.Subcomplex.homOfLE (z.f.filtration_monotone (Order.le_succ z.j)) = z.f.m z.j ≫ z.f.b z.j

end
section PresieveStackConditions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFPvStCdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFIDCoGrothendieckBaseOf C × JFPresieveOf C
open Classical in
noncomputable abbrev JFPvStCdQStackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPvStCdQInputOf C) : Prop := S.1.IsStackFor S.2.2
open Classical in
noncomputable abbrev JFPvStCdQPrestackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPvStCdQInputOf C) : Prop := S.1.IsPrestackFor S.2.2
end PresieveStackConditions
section LocalSurjectivitySieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLcSrSvQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  F : Sheaf J (Type)
  G : Sheaf J (Type)
  f : F ⟶ G
  X : C
  s : G.obj.obj (op X)
abbrev JFLcSrSvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcSrSvQData C
open Classical in
noncomputable abbrev JFLcSrSvQSurjectiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcSrSvQInputOf C) : Prop := Sheaf.IsLocallySurjective S.f
open Classical in
noncomputable abbrev JFLcSrSvQCoverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcSrSvQInputOf C) : Prop := Presheaf.imageSieve S.f.hom S.s ∈ S.J S.X
end LocalSurjectivitySieves
section OneObjectActionEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOnAcEvQData where
  M : MonCat.{0}
  X : Type
  [h : MulAction M X]
  m : M
  x : X
abbrev JFOnAcEvQInputOf := JFOnAcEvQData
open Classical in
noncomputable abbrev JFOnAcEvQFunctionOf (S : JFOnAcEvQInputOf) : Prop := letI := S.h; (actionAsFunctor S.M S.X).map (SingleObj.toEnd S.M S.m) S.x = S.m • S.x
open Classical in
noncomputable abbrev JFOnAcEvQRecoveredOf (S : JFOnAcEvQInputOf) : Prop := letI := S.h; (Action.FunctorCategoryEquivalence.inverse.obj (actionAsFunctor S.M S.X)).ρ S.m S.x = S.m • S.x
end OneObjectActionEvaluation
section PrelaxCompositeCells
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrLxCpQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  E : Type
  [e : Leanify.Types.SmallBicategory E]
  F : PrelaxFunctor C D
  G : PrelaxFunctor D E
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  a : f ⟶ g
abbrev JFPrLxCpQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPrLxCpQData C
open Classical in
noncomputable abbrev JFPrLxCpQSuccessiveOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPrLxCpQInputOf C) : Prop := letI := S.d; letI := S.e; (S.F.comp S.G).map₂ S.a = S.G.map₂ (S.F.map₂ S.a)
end PrelaxCompositeCells
section SmallHypercoverRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSmHyRsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (J : Precoverage C) (X : C), Precoverage.ZeroHypercover.{1} J X
open Classical in
noncomputable abbrev JFSmHyRsQSmallOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmHyRsQInputOf C) : Prop := Precoverage.ZeroHypercover.Small.{0,1} S.2.2
open Classical in
noncomputable abbrev JFSmHyRsQRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmHyRsQInputOf C) : Prop := ∃ (I : Type) (f : I → S.2.2.I₀), (S.2.2.restrictIndex f).presieve₀ ∈ S.1 S.2.1
end SmallHypercoverRestrictions
section PathCompositePairs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtCpPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  p : Quiver.Path X Y
  q : Quiver.Path Y Z
abbrev JFPtCpPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtCpPrQData C
open Classical in
noncomputable abbrev JFPtCpPrQJoinedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtCpPrQInputOf C) : S.X ⟶ S.Z := composePath (S.p.comp S.q)
open Classical in
noncomputable abbrev JFPtCpPrQSuccessiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtCpPrQInputOf C) : S.X ⟶ S.Z := composePath S.p ≫ composePath S.q
end PathCompositePairs
section ConjugateEndomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnEnMoQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  i : X ≅ Y
  f : X ⟶ X
  g : X ⟶ X
abbrev JFCnEnMoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnEnMoQData C
open Classical in
noncomputable abbrev JFCnEnMoQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnEnMoQInputOf C) : S.Y ⟶ S.Y := S.i.conj (S.f ≫ S.g)
open Classical in
noncomputable abbrev JFCnEnMoQSuccessiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnEnMoQInputOf C) : S.Y ⟶ S.Y := S.i.conj S.f ≫ S.i.conj S.g
end ConjugateEndomorphisms
section SubobjectRepresentativeMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSbRpMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : Subobject X
  B : Subobject X
  f : A ⟶ B
abbrev JFSbRpMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSbRpMpQData C
open Classical in
noncomputable abbrev JFSbRpMpQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbRpMpQInputOf C) : (Subobject.representative.obj S.A).obj.left ⟶ (Subobject.representative.obj S.B).obj.left := (Subobject.representative.map S.f).hom.left
open Classical in
noncomputable abbrev JFSbRpMpQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbRpMpQInputOf C) : (Subobject.representative.obj S.A).obj.left ⟶ S.X := (Subobject.representative.obj S.A).arrow
open Classical in
noncomputable abbrev JFSbRpMpQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbRpMpQInputOf C) : (Subobject.representative.obj S.A).obj.left ⟶ S.X := (Subobject.representative.map S.f).hom.left ≫ (Subobject.representative.obj S.B).arrow
end SubobjectRepresentativeMaps
section ShrunkenSieveMembership
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShSvMbQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  R : Sieve X
  f : Y ⟶ X
abbrev JFShSvMbQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShSvMbQData C
open Classical in
noncomputable abbrev JFShSvMbQSmallOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShSvMbQInputOf C) : Prop := shrinkYonedaObjObjEquiv.symm S.f ∈ (S.R.shrinkFunctor.{0}).obj (op S.Y)
open Classical in
noncomputable abbrev JFShSvMbQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShSvMbQInputOf C) : Prop := S.R S.f
end ShrunkenSieveMembership
section StructuredArrowDoubleTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStArIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⥤ C
  G : D ⥤ C
  X : C
  Y : C
  i : X ≅ Y
  t : F ≅ G
  A : StructuredArrow X F
abbrev JFStArIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStArIsQData C
open Classical in
noncomputable abbrev JFStArIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArIsQInputOf C) : S.Y ⟶ S.G.obj S.A.right := ((StructuredArrow.mapNatIso (S := S.Y) S.t).functor.obj ((StructuredArrow.mapIso (T := S.F) S.i).functor.obj S.A)).hom
open Classical in
noncomputable abbrev JFStArIsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStArIsQInputOf C) : S.Y ⟶ S.G.obj S.A.right := (S.i.inv ≫ S.A.hom) ≫ S.t.hom.app S.A.right
end StructuredArrowDoubleTransport
section CostructuredArrowDoubleTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsArIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⥤ C
  G : D ⥤ C
  X : C
  Y : C
  i : X ≅ Y
  t : F ≅ G
  A : CostructuredArrow F X
abbrev JFCsArIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsArIsQData C
open Classical in
noncomputable abbrev JFCsArIsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsArIsQInputOf C) : S.G.obj S.A.left ⟶ S.Y := ((CostructuredArrow.mapNatIso (T := S.Y) S.t).functor.obj ((CostructuredArrow.mapIso (S := S.F) S.i).functor.obj S.A)).hom
open Classical in
noncomputable abbrev JFCsArIsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsArIsQInputOf C) : S.G.obj S.A.left ⟶ S.Y := S.t.inv.app S.A.left ≫ S.A.hom ≫ S.i.hom
end CostructuredArrowDoubleTransport
section LeftExtensionEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfEtIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  L : D ⥤ E
  M : D ⥤ E
  e : L ≅ M
  F : D ⥤ C
  T : Functor.LeftExtension L F
  X : E
abbrev JFLfEtIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfEtIsQData C
open Classical in
noncomputable abbrev JFLfEtIsQTransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfEtIsQInputOf C) : C := ((Functor.leftExtensionEquivalenceOfIso₁ S.e S.F).functor.obj S.T).right.obj S.X
open Classical in
noncomputable abbrev JFLfEtIsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfEtIsQInputOf C) : C := S.T.right.obj S.X
end LeftExtensionEquivalence
section RightExtensionEquivalence
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtEtIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  L : D ⥤ E
  M : D ⥤ E
  e : L ≅ M
  F : D ⥤ C
  T : Functor.RightExtension L F
  X : E
abbrev JFRtEtIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRtEtIsQData C
open Classical in
noncomputable abbrev JFRtEtIsQTransportOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtEtIsQInputOf C) : C := ((Functor.rightExtensionEquivalenceOfIso₁ S.e S.F).functor.obj S.T).left.obj S.X
open Classical in
noncomputable abbrev JFRtEtIsQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtEtIsQInputOf C) : C := S.T.left.obj S.X
end RightExtensionEquivalence
section FunctorAdjunctionUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFnAdUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  X : C
abbrev JFFnAdUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFnAdUnQData C
open Classical in
noncomputable abbrev JFFnAdUnQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnAdUnQInputOf C) : S.X ⟶ S.G.obj (S.F.obj S.X) := S.a.toCat.unit.toNatTrans.app S.X
open Classical in
noncomputable abbrev JFFnAdUnQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFnAdUnQInputOf C) : S.X ⟶ S.G.obj (S.F.obj S.X) := S.a.unit.app S.X
end FunctorAdjunctionUnits
section LadderComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLdCpDrQTwoData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 2
  G : ComposableArrows C 2
  a : ∀ i : Fin 3, F.obj i ⟶ G.obj i
  w : ∀ (i : ℕ) (hi : i < 2), F.map' i (i + 1) ≫ a _ = a _ ≫ G.map' i (i + 1)
  i : Fin 3
abbrev JFLdCpDrQTwoOf (C : Type) [Leanify.Types.SmallCategory C] := JFLdCpDrQTwoData C
open Classical in
noncomputable abbrev JFLdCpDrQTwoAssembledOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQTwoOf C) : S.F.obj S.i ⟶ S.G.obj S.i := (ComposableArrows.homMk₂ (f := S.F) (g := S.G) (S.a 0) (S.a 1) (S.a 2) (S.w 0 (by decide)) (S.w 1 (by decide))).app S.i
open Classical in
noncomputable abbrev JFLdCpDrQTwoGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQTwoOf C) : S.F.obj S.i ⟶ S.G.obj S.i := S.a S.i
structure JFLdCpDrQThreeData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 3
  G : ComposableArrows C 3
  a : ∀ i : Fin 4, F.obj i ⟶ G.obj i
  w : ∀ (i : ℕ) (hi : i < 3), F.map' i (i + 1) ≫ a _ = a _ ≫ G.map' i (i + 1)
  i : Fin 4
abbrev JFLdCpDrQThreeOf (C : Type) [Leanify.Types.SmallCategory C] := JFLdCpDrQThreeData C
open Classical in
noncomputable abbrev JFLdCpDrQThreeAssembledOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQThreeOf C) : S.F.obj S.i ⟶ S.G.obj S.i := (ComposableArrows.homMk₃ (f := S.F) (g := S.G) (S.a 0) (S.a 1) (S.a 2) (S.a 3) (S.w 0 (by decide)) (S.w 1 (by decide)) (S.w 2 (by decide))).app S.i
open Classical in
noncomputable abbrev JFLdCpDrQThreeGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQThreeOf C) : S.F.obj S.i ⟶ S.G.obj S.i := S.a S.i
structure JFLdCpDrQFourData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 4
  G : ComposableArrows C 4
  a : ∀ i : Fin 5, F.obj i ⟶ G.obj i
  w : ∀ (i : ℕ) (hi : i < 4), F.map' i (i + 1) ≫ a _ = a _ ≫ G.map' i (i + 1)
  i : Fin 5
abbrev JFLdCpDrQFourOf (C : Type) [Leanify.Types.SmallCategory C] := JFLdCpDrQFourData C
open Classical in
noncomputable abbrev JFLdCpDrQFourAssembledOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQFourOf C) : S.F.obj S.i ⟶ S.G.obj S.i := (ComposableArrows.homMk₄ (f := S.F) (g := S.G) (S.a 0) (S.a 1) (S.a 2) (S.a 3) (S.a 4) (S.w 0 (by decide)) (S.w 1 (by decide)) (S.w 2 (by decide)) (S.w 3 (by decide))).app S.i
open Classical in
noncomputable abbrev JFLdCpDrQFourGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQFourOf C) : S.F.obj S.i ⟶ S.G.obj S.i := S.a S.i
structure JFLdCpDrQFiveData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ComposableArrows C 5
  G : ComposableArrows C 5
  a : ∀ i : Fin 6, F.obj i ⟶ G.obj i
  w : ∀ (i : ℕ) (hi : i < 5), F.map' i (i + 1) ≫ a _ = a _ ≫ G.map' i (i + 1)
  i : Fin 6
abbrev JFLdCpDrQFiveOf (C : Type) [Leanify.Types.SmallCategory C] := JFLdCpDrQFiveData C
open Classical in
noncomputable abbrev JFLdCpDrQFiveAssembledOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQFiveOf C) : S.F.obj S.i ⟶ S.G.obj S.i := (ComposableArrows.homMk₅ (f := S.F) (g := S.G) (S.a 0) (S.a 1) (S.a 2) (S.a 3) (S.a 4) (S.a 5) (S.w 0 (by decide)) (S.w 1 (by decide)) (S.w 2 (by decide)) (S.w 3 (by decide)) (S.w 4 (by decide))).app S.i
open Classical in
noncomputable abbrev JFLdCpDrQFiveGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLdCpDrQFiveOf C) : S.F.obj S.i ⟶ S.G.obj S.i := S.a S.i
end LadderComponents
section MappedChainObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMpChObQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  n : ℕ
  F : D ⥤ C
  X : ComposableArrows D n
  i : Fin (n+1)
abbrev JFMpChObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMpChObQData C
open Classical in
noncomputable abbrev JFMpChObQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMpChObQInputOf C) : C := ((S.F.mapComposableArrows S.n).obj S.X).obj S.i
open Classical in
noncomputable abbrev JFMpChObQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMpChObQInputOf C) : C := S.F.obj (S.X.obj S.i)
end MappedChainObjects
section FormalTerminalComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrTrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Limits.FormalCoproduct.{0} C
  i : X.I
  T : C
  h : Limits.IsTerminal T
abbrev JFFrTrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrTrCpQData C
open Classical in
noncomputable abbrev JFFrTrCpQIncludedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrTrCpQInputOf C) : S.X.obj S.i ⟶ S.T := ((Limits.FormalCoproduct.isTerminalIncl.{0} S.T S.h).from (S.X.toFun S.i)).φ PUnit.unit
open Classical in
noncomputable abbrev JFFrTrCpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrTrCpQInputOf C) : S.X.obj S.i ⟶ S.T := S.h.from (S.X.obj S.i)
end FormalTerminalComponents
section DirectedTopColimits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiTpClQData where
  k : Cardinal.{0}
  l : Cardinal.{0}
  [r : Fact k.IsRegular]
  [r2 : Fact l.IsRegular]
  J : CardinalDirectedPoset k
abbrev JFDiTpClQInputOf := JFDiTpClQData
open Classical in
noncomputable abbrev JFDiTpClQUnderlyingOf (S : JFDiTpClQInputOf) : Prop := letI := S.r; letI := S.r2; ∀ X, ((CardinalDirectedPoset.functorOfPredicateSet (S.J.PropSetWithTop S.l)).obj X).obj = (PartOrdEmb.functorOfPredicateSet (S.J.PropSetWithTop S.l)).obj X
open Classical in
noncomputable abbrev JFDiTpClQApexOf (S : JFDiTpClQInputOf) : Prop := letI := S.r; letI := S.r2; (S.J.coconeWithTop S.l).pt = S.J.withTop
open Classical in
noncomputable abbrev JFDiTpClQUniversalOf (S : JFDiTpClQInputOf) : Prop := letI := S.r; letI := S.r2; Nonempty (IsColimit (S.J.coconeWithTop S.l))
end DirectedTopColimits
section StructuredCommaTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStCmTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  T : Cat.{0,0}
  U : Cat.{0,0}
  L : A ⥤ T
  R : B ⥤ T
  P : C ⥤ U
  Q : D ⥤ U
  F : A ⥤ C
  G : B ⥤ D
  H : T ⥤ U
  a : F ⋙ P ⟶ L ⋙ H
  b : R ⋙ H ≅ G ⋙ Q
  X : Comma P Q
  Y : StructuredArrow X (Comma.map a b.hom)
abbrev JFStCmTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStCmTrQData C
open Classical in
noncomputable abbrev JFStCmTrQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCmTrQInputOf C) : S.X.left ⟶ S.F.obj S.Y.right.left := ((StructuredArrow.commaMapEquivalenceFunctor S.a S.b.hom S.X).obj S.Y).left.hom
open Classical in
noncomputable abbrev JFStCmTrQInverseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCmTrQInputOf C) : S.X.left ⟶ S.F.obj S.Y.right.left := ((StructuredArrow.commaMapEquivalenceInverse S.a S.b.hom S.X).obj ((StructuredArrow.commaMapEquivalenceFunctor S.a S.b.hom S.X).obj S.Y)).hom.left
open Classical in
noncomputable abbrev JFStCmTrQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCmTrQInputOf C) : S.X.left ⟶ S.F.obj S.Y.right.left := S.Y.hom.left
end StructuredCommaTransport
section JoinInterchangeSquares
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJnWhIxQData where
  A : Cat.{0,0}
  B : Cat.{0,0}
  C : Cat.{0,0}
  D : Cat.{0,0}
  F : A ⥤ C
  G : A ⥤ C
  H : B ⥤ D
  K : B ⥤ D
  a : F ⟶ G
  b : H ⟶ K
abbrev JFJnWhIxQInputOf := JFJnWhIxQData
open Classical in
noncomputable abbrev JFJnWhIxQCommuteOf (S : JFJnWhIxQInputOf) : Prop := Join.mapWhiskerLeft S.F S.b ≫ Join.mapWhiskerRight S.a S.K = Join.mapWhiskerRight S.a S.H ≫ Join.mapWhiskerLeft S.G S.b
open Classical in
noncomputable abbrev JFJnWhIxQReverseOf (S : JFJnWhIxQInputOf) : Prop := ∀ X, (Join.mapWhiskerLeft S.F S.b ≫ Join.mapWhiskerRight S.a S.K).app X = (Join.mapWhiskerRight S.a S.H ≫ Join.mapWhiskerLeft S.G S.b).app X
end JoinInterchangeSquares
section EndofunctorMateRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnMtRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  a : F ⊣ G
  A : Endofunctor.Algebra F
abbrev JFEnMtRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnMtRcQData C
open Classical in
noncomputable abbrev JFEnMtRcQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnMtRcQInputOf C) : S.F.obj S.A.a ⟶ S.A.a := ((Endofunctor.Adjunction.Coalgebra.toAlgebraOf S.a).obj ((Endofunctor.Adjunction.Algebra.toCoalgebraOf S.a).obj S.A)).str
open Classical in
noncomputable abbrev JFEnMtRcQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnMtRcQInputOf C) : S.F.obj S.A.a ⟶ S.A.a := S.A.str
end EndofunctorMateRecovery

section
open CategoryTheory MonoidalCategory SimplicialObject.Truncated Simplicial
open SSet.Truncated SSet.Truncated.HomotopyCategory
structure JBHoProductOf where
  X : SSet.Truncated.{0} 2
  Y : SSet.Truncated.{0} 2
  x : X _⦋0⦌₂
  x' : X _⦋0⦌₂
  y : Y _⦋0⦌₂
  y' : Y _⦋0⦌₂
  a : SSet.Truncated.Edge x x'
  b : SSet.Truncated.Edge y y'
  f : X ⟶ X
  g : Y ⟶ Y
  w : X _⦋1⦌₂ → ℝ
noncomputable abbrev JBHoProductWeightOf (z : JBHoProductOf) : ℝ :=
  z.w (z.a.tensor z.b).edge.1
noncomputable abbrev JBHoProductEdgeOf (z : JBHoProductOf) : ℝ :=
  z.w z.a.edge
noncomputable abbrev JBHoProductCompositionOf (z : JBHoProductOf) : Prop :=
  ((Edge.CompStruct.compId z.a).tensor (Edge.CompStruct.compId z.b)).simplex.1 = (Edge.CompStruct.compId z.a).simplex
noncomputable abbrev JBHoProductMapOf (z : JBHoProductOf) : Prop :=
  (BinaryProduct.functor z.X z.Y).map (homMk (z.a.tensor z.b)) = (homMk z.a, homMk z.b)
noncomputable abbrev JBHoProductInverseOf (z : JBHoProductOf) : Prop :=
  (BinaryProduct.inverse z.X z.Y).map (CategoryTheory.Prod.mkHom (homMk z.a) (homMk z.b)) = homMk (z.a.tensor z.b)
noncomputable abbrev JBHoProductEquivalenceOf (z : JBHoProductOf) : Prop :=
  (BinaryProduct.equivalence z.X z.Y).functor.obj (mk (z.x,z.y)) = (mk z.x,mk z.y)
noncomputable abbrev JBHoProductIsoOf (z : JBHoProductOf) : Prop :=
  (BinaryProduct.iso z.X z.Y).hom.toFunctor = BinaryProduct.functor z.X z.Y
noncomputable abbrev JBHoProductComponent0Of (z : JBHoProductOf) : Prop :=
  (BinaryProduct.functorCompInverseIso z.X z.Y).hom.app (mk (z.x, z.y)) = 𝟙 _
noncomputable abbrev JBHoProductComponent1Of (z : JBHoProductOf) : Prop :=
  (BinaryProduct.inverseCompFunctorIso z.X z.Y).hom.app (mk z.x, mk z.y) = 𝟙 _
noncomputable abbrev JBHoProductComponent2Of (z : JBHoProductOf) : Prop :=
  (BinaryProduct.mapHomotopyCategoryProdIdCompInverseIso z.Y z.f).hom.app (mk z.x, mk z.y) = 𝟙 _
noncomputable abbrev JBHoProductComponent3Of (z : JBHoProductOf) : Prop :=
  (BinaryProduct.idProdMapHomotopyCategoryCompInverseIso z.X z.g).hom.app (mk z.x, mk z.y) = 𝟙 _
noncomputable abbrev JBHoProductComponent4Of (z : JBHoProductOf) : Prop :=
  (BinaryProduct.inverseCompMapHomotopyCategoryFstIso z.X z.Y).hom.app (mk z.x, mk z.y) = 𝟙 _
noncomputable abbrev JBHoProductComponent5Of (z : JBHoProductOf) : Prop :=
  (BinaryProduct.inverseCompMapHomotopyCategorySndIso z.X z.Y).hom.app (mk z.x, mk z.y) = 𝟙 _

end
section
open SSet CategoryTheory Simplicial
structure JBInvertibleTriangleOf where
  X : SSet.{0}
  x : X _⦋0⦌
  y : X _⦋0⦌
  t : X _⦋0⦌
  a : X.Edge x y
  b : X.Edge y t
  c : X.Edge x t
  h : SSet.Edge.CompStruct a b c
  i : SSet.Edge.InvStruct a
  A : X.Subcomplex
  mem : h.simplex ∈ A.obj _
  f : X ⟶ X
  w : X _⦋2⦌ → ℝ
noncomputable abbrev JBInvertibleTriangleWeightOf (z : JBInvertibleTriangleOf) : ℝ :=
  z.w (z.h.toSubcomplex z.A z.mem).simplex.val
noncomputable abbrev JBInvertibleTriangleBaseOf (z : JBInvertibleTriangleOf) : ℝ :=
  z.w z.h.simplex
noncomputable abbrev JBInvertibleTriangleEdgeOf (z : JBInvertibleTriangleOf) : Prop :=
  SSet.Edge.ofTruncated (X := z.X) (x₀ := z.x) (x₁ := z.y) z.a.toTruncated = z.a
noncomputable abbrev JBInvertibleTriangleTriangleOf (z : JBInvertibleTriangleOf) : Prop :=
  SSet.Edge.CompStruct.ofTruncated z.h.toTruncated = z.h
noncomputable abbrev JBInvertibleTriangleRebuildOf (z : JBInvertibleTriangleOf) : Prop :=
  SSet.Edge.CompStruct.mk z.h.simplex z.h.d₂ z.h.d₀ z.h.d₁ = z.h
noncomputable abbrev JBInvertibleTriangleTransportOf (z : JBInvertibleTriangleOf) : Prop :=
  (z.h.ofEq (f₀₁ := SSet.Edge.mk z.a.edge z.a.src_eq z.a.tgt_eq) (f₁₂ := z.b) (f₀₂ := z.c) rfl rfl rfl).simplex = z.h.simplex
noncomputable abbrev JBInvertibleTriangleMapOf (z : JBInvertibleTriangleOf) : Prop :=
  (z.h.map z.f).simplex = z.f.app _ z.h.simplex
noncomputable abbrev JBInvertibleTriangleLeftOf (z : JBInvertibleTriangleOf) : Prop :=
  (SSet.Edge.CompStruct.idComp z.a).simplex = z.X.σ 0 z.a.edge
noncomputable abbrev JBInvertibleTriangleRightOf (z : JBInvertibleTriangleOf) : Prop :=
  (SSet.Edge.CompStruct.compId z.a).simplex = z.X.σ 1 z.a.edge
noncomputable abbrev JBInvertibleTriangleBothOf (z : JBInvertibleTriangleOf) : Prop :=
  (SSet.Edge.CompStruct.idCompId z.x).simplex = z.X.σ 0 (z.X.σ 0 z.x)
noncomputable abbrev JBInvertibleTriangleIdentityOf (z : JBInvertibleTriangleOf) : Prop :=
  (SSet.Edge.InvStruct.invStructId z.x).inv = SSet.Edge.id z.x
noncomputable abbrev JBInvertibleTriangleDoubleOf (z : JBInvertibleTriangleOf) : Prop :=
  z.i.invStructInv.inv = z.a
noncomputable abbrev JBInvertibleTriangleInvTransportOf (z : JBInvertibleTriangleOf) : Prop :=
  (z.i.ofEq (hom' := SSet.Edge.mk z.a.edge z.a.src_eq z.a.tgt_eq) rfl).inv.edge = z.i.inv.edge

end
section
open SSet CategoryTheory
open scoped Simplicial
structure JBSpinalPathOf where
  X : SSet.{0}
  n : ℕ
  p : X.Path (n + 2)
  i : Fin (n + 2)
  A : X.Subcomplex
  hv : ∀ j, p.vertex j ∈ A.obj _
  he : ∀ j, p.arrow j ∈ A.obj _
  f : X ⟶ X
  w : X _⦋1⦌ → ℝ
  k : Fin (n + 3)
  lo : 0 < k
  hi : k < Fin.last (n + 2)
noncomputable abbrev JBSpinalPathWeightOf (z : JBSpinalPathOf) : ℝ :=
  z.w ((z.p.map z.f).arrow z.i)
noncomputable abbrev JBSpinalPathEdgeOf (z : JBSpinalPathOf) : ℝ :=
  z.w (z.f.app _ (z.p.arrow z.i))
noncomputable abbrev JBSpinalPathSourceOf (z : JBSpinalPathOf) : Prop :=
  z.X.δ 1 (z.p.arrow z.i) = z.p.vertex z.i.castSucc
noncomputable abbrev JBSpinalPathTargetOf (z : JBSpinalPathOf) : Prop :=
  z.X.δ 0 (z.p.arrow z.i) = z.p.vertex z.i.succ
noncomputable abbrev JBSpinalPathLiftOf (z : JBSpinalPathOf) : Prop :=
  (z.A.liftPath z.p z.hv z.he).map z.A.ι = z.p
noncomputable abbrev JBSpinalPathIntervalOf (z : JBSpinalPathOf) : Prop :=
  (z.p.map z.f).interval 0 2 (by omega) = (z.p.interval 0 2 (by omega)).map z.f
noncomputable abbrev JBSpinalPathPairOf (z : JBSpinalPathOf) : Prop :=
  let u := SSet.Truncated.Path.mk₂ (X := (SSet.truncation 1).obj z.X) (z.p.interval 0 1 (by omega)) (z.p.interval 1 1 (by omega)) rfl
  u.arrow 0 = (z.p.interval 0 2 (by omega)).arrow 0 ∧ u.arrow 1 = (z.p.interval 0 2 (by omega)).arrow 1
noncomputable abbrev JBSpinalPathSpineOf (z : JBSpinalPathOf) : Prop :=
  (SSet.stdSimplex.spineId.{0} (z.n + 2)).arrow z.i 0 = z.i.castSucc
noncomputable abbrev JBSpinalPathEndOf (z : JBSpinalPathOf) : Prop :=
  (SSet.stdSimplex.spineId.{0} (z.n + 2)).arrow z.i 1 = z.i.succ
noncomputable abbrev JBSpinalPathHornOf (z : JBSpinalPathOf) : Prop :=
  SSet.Path.map (SSet.horn.spineId.{0} z.k z.lo z.hi) (SSet.horn (z.n + 2) z.k).ι = SSet.stdSimplex.spineId (z.n + 2)

end
section
open SSet CategoryTheory
open scoped Simplicial
structure JBNervePathOf (C : Type) [SmallCategory C] where
  n : ℕ
  p : (nerve C).Path (n + 1)
  d : (nerve C) _⦋n + 1⦌
  f : nerve C ⟶ nerve C
  w : (nerve C) _⦋1⦌ → ℝ
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBNervePathWeightOf (z : JBNervePathOf C) : ℝ :=
  z.w ((CategoryTheory.Nerve.strictSegal C).spineToDiagonal z.p)
noncomputable abbrev JBNervePathEdgeOf (z : JBNervePathOf C) : ℝ :=
  z.w (((CategoryTheory.Nerve.strictSegal C).truncation z.n).spineToDiagonal (z.n + 1) le_rfl z.p)
noncomputable abbrev JBNervePathPathOf (z : JBNervePathOf C) : Prop :=
  (nerve C).spine (z.n + 1) ((CategoryTheory.Nerve.strictSegal C).spineToSimplex z.p) = z.p
noncomputable abbrev JBNervePathSimplexOf (z : JBNervePathOf C) : Prop :=
  (CategoryTheory.Nerve.strictSegal C).spineToSimplex ((nerve C).spine (z.n + 1) z.d) = z.d
noncomputable abbrev JBNervePathMappedOf (z : JBNervePathOf C) : Prop :=
  (CategoryTheory.Nerve.strictSegal C).spineToSimplex (z.p.map z.f) = z.f.app _ ((CategoryTheory.Nerve.strictSegal C).spineToSimplex z.p)
noncomputable abbrev JBNervePathChoiceOf (z : JBNervePathOf C) : Prop :=
  (SSet.StrictSegal.ofIsStrictSegal (nerve C)).spineToSimplex z.p = (CategoryTheory.Nerve.strictSegal C).spineToSimplex z.p
noncomputable abbrev JBNervePathInjectiveOf (z : JBNervePathOf C) : Prop :=
  Function.Injective (((CategoryTheory.Nerve.strictSegal C).truncation z.n).spineEquiv (z.n + 1) le_rfl)
noncomputable abbrev JBNervePathSurjectiveOf (z : JBNervePathOf C) : Prop :=
  Function.Surjective (((CategoryTheory.Nerve.strictSegal C).truncation z.n).spineEquiv (z.n + 1) le_rfl)
noncomputable abbrev JBNervePathChosenOf (z : JBNervePathOf C) : Prop :=
  ((SSet.truncation (z.n + 1)).obj (nerve C)).spine (z.n + 1) le_rfl ((SSet.Truncated.StrictSegal.ofIsStrictSegal ((SSet.truncation (z.n + 1)).obj (nerve C))).spineToSimplex (z.n + 1) le_rfl z.p) = z.p

end
section
open CategoryTheory CompHausLike
structure JBCompactBijectionOf where
  P : TopCat.{0} → Prop
  Q : TopCat.{0} → Prop
  h : ∀ X : CompHausLike P, P X.toTop → Q X.toTop
  X : CompHausLike P
  Y : CompHausLike P
  f : X ⟶ Y
  bij : Function.Bijective f
  x : X
  w : Y → ℝ
noncomputable abbrev JBCompactBijectionWeightOf (z : JBCompactBijectionOf) : ℝ :=
  z.w (homeoOfIso (isoOfBijective z.f z.bij) z.x)
noncomputable abbrev JBCompactBijectionEdgeOf (z : JBCompactBijectionOf) : ℝ :=
  z.w (z.f z.x)
noncomputable abbrev JBCompactBijectionMapOf (z : JBCompactBijectionOf) : Prop :=
  isoOfHomeo (homeoOfIso (isoOfBijective z.f z.bij)) = isoOfBijective z.f z.bij
noncomputable abbrev JBCompactBijectionInverseOf (z : JBCompactBijectionOf) : Prop :=
  (homeoOfIso (isoOfBijective z.f z.bij)).symm (z.f z.x) = z.x
noncomputable abbrev JBCompactBijectionConstantOf (z : JBCompactBijectionOf) : Prop :=
  z.X.const z.x ≫ z.f = z.X.const (z.f z.x)
noncomputable abbrev JBCompactBijectionForgettingOf (z : JBCompactBijectionOf) : Prop :=
  (compHausLikeToTop z.P).map z.f = z.f.hom
noncomputable abbrev JBCompactBijectionUnderlyingOf (z : JBCompactBijectionOf) : Prop :=
  CompHausLike.ofHom z.P (X := z.X) (Y := z.Y) z.f.hom.hom = z.f
noncomputable abbrev JBCompactBijectionFaithfulOf (z : JBCompactBijectionOf) : Prop :=
  (fullyFaithfulCompHausLikeToTop z.P).preimage ((compHausLikeToTop z.P).map z.f) = z.f
noncomputable abbrev JBCompactBijectionWeakerOf (z : JBCompactBijectionOf) : Prop :=
  (toCompHausLike z.h).map z.f z.x = z.f z.x
noncomputable abbrev JBCompactBijectionWeakerFullOf (z : JBCompactBijectionOf) : Prop :=
  (fullyFaithfulToCompHausLike z.h).preimage ((toCompHausLike z.h).map z.f) = z.f

end
section
open CategoryTheory CompHausLike
structure JBCompactDiagramOf where
  P : TopCat.{0} → Prop
  [cop : HasExplicitFiniteCoproducts.{0} P]
  [pb : HasExplicitPullbacks P]
  [pt : HasProp P PUnit.{1}]
  n : ℕ
  X : Fin n → CompHausLike P
  i : Fin n
  B : CompHausLike P
  Y : CompHausLike P
  Z : CompHausLike P
  e : ∀ j, X j ⟶ B
  g : Y ⟶ B
  a : Z ⟶ X i
  b : Z ⟶ Y
  comm : a ≫ e i = b ≫ g
  x : Z
  w : B → ℝ
noncomputable abbrev JBCompactDiagramWeightOf (z : JBCompactDiagramOf) : ℝ :=
  let _ := z.cop
  z.w ((finiteCoproduct.desc z.X z.e) (finiteCoproduct.ι z.X z.i (z.a z.x)))
noncomputable abbrev JBCompactDiagramEdgeOf (z : JBCompactDiagramOf) : ℝ :=
  z.w (z.e z.i (z.a z.x))
noncomputable abbrev JBCompactDiagramInjectiveOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.cop
  Function.Injective (finiteCoproduct.ι z.X z.i)
noncomputable abbrev JBCompactDiagramRestrictionOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.cop
  finiteCoproduct.ι z.X z.i ≫ finiteCoproduct.desc z.X z.e = z.e z.i
noncomputable abbrev JBCompactDiagramColimitOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.cop
  (finiteCoproduct.isColimit z.X).desc (Limits.Cofan.mk z.B z.e) = finiteCoproduct.desc z.X z.e
noncomputable abbrev JBCompactDiagramTerminalOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.pt
  z.a ≫ (isTerminalPUnit (P := z.P)).from (z.X z.i) = (isTerminalPUnit (P := z.P)).from z.Z
noncomputable abbrev JBCompactDiagramSquareOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.pb
  pullback.fst (z.e z.i) z.g ≫ z.e z.i = pullback.snd (z.e z.i) z.g ≫ z.g
noncomputable abbrev JBCompactDiagramFirstOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.pb
  pullback.lift (z.e z.i) z.g z.a z.b z.comm ≫ pullback.fst (z.e z.i) z.g = z.a
noncomputable abbrev JBCompactDiagramSecondOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.pb
  pullback.lift (z.e z.i) z.g z.a z.b z.comm ≫ pullback.snd (z.e z.i) z.g = z.b
noncomputable abbrev JBCompactDiagramLimitOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.pb
  (pullback.isLimit (z.e z.i) z.g).lift (Limits.PullbackCone.mk z.a z.b z.comm) = pullback.lift (z.e z.i) z.g z.a z.b z.comm
noncomputable abbrev JBCompactDiagramInclusionOf (z : JBCompactDiagramOf) : Prop :=
  let _ := z.cop
  HasExplicitPullbacksOfInclusions z.P

end
section
open ContinuousAlgHom
structure JBAlgebraPairOf where
  R : Type
  [r : CommSemiring R]
  S : Type
  [s : CommSemiring S]
  [rs : Algebra R S]
  A : Type
  [a : Ring A]
  [t : TopologicalSpace A]
  [ra : Algebra R A]
  [sa : Algebra S A]
  [h : IsScalarTower R S A]
  f : A →A[S] A
  g : A →A[S] A
  B : Subalgebra S A
  mem : ∀ x, f x ∈ B
  x : A
  y : A
  w : A → ℝ
noncomputable abbrev JBAlgebraPairWeightOf (z : JBAlgebraPairOf) : ℝ :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  z.w ((z.f.prod z.g) z.x).1
noncomputable abbrev JBAlgebraPairEdgeOf (z : JBAlgebraPairOf) : ℝ :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  z.w (z.f z.x)
noncomputable abbrev JBAlgebraPairFirstOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  (ContinuousAlgHom.fst z.S z.A z.A).comp (z.f.prod z.g) = z.f
noncomputable abbrev JBAlgebraPairSecondOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  (ContinuousAlgHom.snd z.S z.A z.A).comp (z.f.prod z.g) = z.g
noncomputable abbrev JBAlgebraPairProductOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  (z.f.prodMap z.g) (z.x,z.y) = (z.f z.x,z.g z.y)
noncomputable abbrev JBAlgebraPairEquivalenceOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  ContinuousAlgHom.prodEquiv.symm (z.f.prod z.g) = (z.f,z.g)
noncomputable abbrev JBAlgebraPairSubalgebraOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  z.B.valA.comp (z.f.codRestrict z.B z.mem) = z.f
noncomputable abbrev JBAlgebraPairRangeOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  (z.f.rangeRestrict z.x).val = z.f z.x
noncomputable abbrev JBAlgebraPairTowerOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  let _ := z.r
  let _ := z.rs
  let _ := z.ra
  let _ := z.h
  z.f.restrictScalars z.R z.x = z.f z.x
noncomputable abbrev JBAlgebraPairForgetOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  ContinuousAlgHom.toAlgHomMonoidHom z.f = z.f.toAlgHom
noncomputable abbrev JBAlgebraPairCopyOf (z : JBAlgebraPairOf) : Prop :=
  let _ := z.s
  let _ := z.a
  let _ := z.t
  let _ := z.sa
  z.f.copy (fun a ↦ z.f a) rfl = z.f

end
section
open CategoryTheory AlgebraicTopology.DoldKan.Compatibility
structure JBDoldSquareOf where
  A : Type
  A' : Type
  B : Type
  B' : Type
  [ac : SmallCategory A]
  [ad : SmallCategory A']
  [bc : SmallCategory B]
  [bd : SmallCategory B']
  a : A ≌ A'
  b : B ≌ B'
  t : A' ≌ B'
  F : A ⥤ B'
  G : B ⥤ A
  u : a.functor ⋙ t.functor ≅ F
  v : b.functor ⋙ t.inverse ≅ G ⋙ a.functor
  η : G ⋙ F ≅ b.functor
  x : A
  w : B → ℝ
noncomputable abbrev JBDoldSquareWeightOf (z : JBDoldSquareOf) : ℝ :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  z.w ((equivalence z.u z.v).functor.obj z.x)
noncomputable abbrev JBDoldSquareEdgeOf (z : JBDoldSquareOf) : ℝ :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  z.w (z.b.inverse.obj (z.F.obj z.x))
noncomputable abbrev JBDoldSquareInitialOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence₀ z.a z.t).functor = z.a.functor ⋙ z.t.functor
noncomputable abbrev JBDoldSquareFirstOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence₁ z.u).functor = z.F
noncomputable abbrev JBDoldSquareUnitOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence₁ z.u).unitIso = equivalence₁UnitIso z.u
noncomputable abbrev JBDoldSquareCounitOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence₁ z.u).counitIso = equivalence₁CounitIso z.u
noncomputable abbrev JBDoldSquareSecondOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence₂ z.b z.u).inverse = z.b.functor ⋙ z.t.inverse ⋙ z.a.inverse
noncomputable abbrev JBDoldSquareSecondUnitOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence₂ z.b z.u).unitIso = equivalence₂UnitIso z.b z.u
noncomputable abbrev JBDoldSquareSecondCounitOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence₂ z.b z.u).counitIso = equivalence₂CounitIso z.b z.u
noncomputable abbrev JBDoldSquareInverseOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence z.u z.v).inverse = z.G
noncomputable abbrev JBDoldSquareFinalUnitOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  (equivalence z.u z.v).unitIso = equivalenceUnitIso z.v (υ z.u)
noncomputable abbrev JBDoldSquareFinalCounitOf (z : JBDoldSquareOf) : Prop :=
  let _ := z.ac
  let _ := z.ad
  let _ := z.bc
  let _ := z.bd
  τ₀ = τ₁ z.u z.v z.η → (equivalence z.u z.v).counitIso = equivalenceCounitIso z.η

end
section SheafYonedaSections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShYnScLtQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : J.Subcanonical]
  F : Sheaf J (Type 0)
  X : C
  x : F.obj.obj (op X)
abbrev JFShYnScLtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShYnScLtQData C
open Classical in
noncomputable abbrev JFShYnScLtQStandardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYnScLtQInputOf C) : Prop := letI := S.h; let E := S.J.yonedaEquiv (X := S.X) (F := S.F); E (E.symm S.x) = S.x
open Classical in
noncomputable abbrev JFShYnScLtQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShYnScLtQInputOf C) : Prop := letI := S.h; let E := GrothendieckTopology.uliftYonedaEquiv.{0} S.J (X := S.X) (F := S.F); E (E.symm S.x) = S.x
end SheafYonedaSections
section LaxMonoidArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFLxMoArQMonOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Arrow (CategoryTheory.Mon C)
open Classical in
noncomputable abbrev JFLxMoArQMonRestoredOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQMonOf C) : S.left.X ⟶ S.right.X := let e := CategoryTheory.Mon.equivLaxMonoidalFunctorPUnit.{0,0,0} (C := C); (e.functor.map (e.inverse.map S.hom)).hom
open Classical in
noncomputable abbrev JFLxMoArQMonGivenOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQMonOf C) : S.left.X ⟶ S.right.X := S.hom.hom
abbrev JFLxMoArQAddMonOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := Arrow (CategoryTheory.AddMon C)
open Classical in
noncomputable abbrev JFLxMoArQAddMonRestoredOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQAddMonOf C) : S.left.X ⟶ S.right.X := let e := CategoryTheory.AddMon.equivLaxMonoidalFunctorPUnit.{0,0,0} (C := C); (e.functor.map (e.inverse.map S.hom)).hom
open Classical in
noncomputable abbrev JFLxMoArQAddMonGivenOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQAddMonOf C) : S.left.X ⟶ S.right.X := S.hom.hom
end LaxMonoidArrowRecovery
section BraidedMonoidArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBrMoArQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  [h : BraidedCategory C]
  f : Arrow (CategoryTheory.CommMon C)
abbrev JFBrMoArQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFBrMoArQData C
open Classical in
noncomputable abbrev JFBrMoArQRestoredOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFBrMoArQInputOf C) : letI := S.h; S.f.left.X ⟶ S.f.right.X := letI := S.h; ((CategoryTheory.CommMon.EquivLaxBraidedFunctorPUnit.laxBraidedToCommMon.{0,0,0} C).map ((CategoryTheory.CommMon.EquivLaxBraidedFunctorPUnit.commMonToLaxBraided C).map S.f.hom)).hom.hom
open Classical in
noncomputable abbrev JFBrMoArQGivenOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFBrMoArQInputOf C) : letI := S.h; S.f.left.X ⟶ S.f.right.X := letI := S.h; S.f.hom.hom.hom
end BraidedMonoidArrowRecovery
section SpectralTruncationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpTrVlQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  t : Triangulated.TStructure C
  D : ComposableArrows EInt 1
  X : C
abbrev JFSpTrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFSpTrVlQData C
open Classical in
noncomputable abbrev JFSpTrVlQSpectralOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpTrVlQInputOf C) : C := (S.t.ω₁.obj S.D).obj S.X
open Classical in
noncomputable abbrev JFSpTrVlQIteratedOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpTrVlQInputOf C) : C := ((S.t.eTriangleLTGE.obj (S.D.obj 0)).obj (((S.t.eTriangleLTGE.obj (S.D.obj 1)).obj S.X).obj₁)).obj₃
end SpectralTruncationValues
section PrehypercoverIntersections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHyIxQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasPullbacks C]
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  i : E.I₀
  j : F.I₀
abbrev JFPrHyIxQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHyIxQData C
open Classical in
noncomputable abbrev JFPrHyIxQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyIxQInputOf C) : Prop := letI := S.h; (S.E.inter S.F).f (S.i,S.j) = pullback.fst (S.E.f S.i) (S.F.f S.j) ≫ S.E.f S.i
open Classical in
noncomputable abbrev JFPrHyIxQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyIxQInputOf C) : Prop := letI := S.h; (S.E.inter S.F).f (S.i,S.j) = pullback.snd (S.E.f S.i) (S.F.f S.j) ≫ S.F.f S.j
end PrehypercoverIntersections
section PrehypercoverRefinements
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHyRfQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  G : PreOneHypercover.{0} X
  f : E.Hom F
  g : F.Hom G
  i : E.I₀
  j : E.I₀
  k : E.I₁ i j
abbrev JFPrHyRfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHyRfQData C
open Classical in
noncomputable abbrev JFPrHyRfQCombinedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyRfQInputOf C) : S.E.Y S.k ⟶ S.G.Y (S.g.s₁ (S.f.s₁ S.k)) := (S.f.comp S.g).h₁ S.k
open Classical in
noncomputable abbrev JFPrHyRfQPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyRfQInputOf C) : S.E.Y S.k ⟶ S.G.Y (S.g.s₁ (S.f.s₁ S.k)) := S.f.h₁ S.k ≫ S.g.h₁ (S.f.s₁ S.k)
end PrehypercoverRefinements
section DenseHypercoverLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDnHyLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⥤ C
  X : C
  d : Functor.PreOneHypercoverDenseData.{0} F X
  j : d.I₁'
abbrev JFDnHyLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDnHyLgQData C
open Classical in
noncomputable abbrev JFDnHyLgQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnHyLgQInputOf C) : S.F.obj (S.d.Y S.j.2) ⟶ S.X := S.F.map (S.d.p₁ S.j.2) ≫ S.d.f (S.d.multicospanShape.fst S.j)
open Classical in
noncomputable abbrev JFDnHyLgQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDnHyLgQInputOf C) : S.F.obj (S.d.Y S.j.2) ⟶ S.X := S.F.map (S.d.p₂ S.j.2) ≫ S.d.f (S.d.multicospanShape.snd S.j)
end DenseHypercoverLegs
section ContinuousPushforwardComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtPsCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  J : GrothendieckTopology A
  K : GrothendieckTopology B
  F : A ⥤ B
  G : A ⥤ B
  [h : F.IsContinuous J K]
  [k : G.IsContinuous J K]
  t : F ⟶ G
  M : Sheaf K C
  X : A
abbrev JFCtPsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtPsCpQData C
open Classical in
noncomputable abbrev JFCtPsCpQPushOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtPsCpQInputOf C) : S.M.obj.obj (op (S.G.obj S.X)) ⟶ S.M.obj.obj (op (S.F.obj S.X)) := letI := S.h; letI := S.k; ((Functor.sheafPushforwardContinuousNatTrans S.t C S.J S.K).app S.M).hom.app (op S.X)
open Classical in
noncomputable abbrev JFCtPsCpQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtPsCpQInputOf C) : S.M.obj.obj (op (S.G.obj S.X)) ⟶ S.M.obj.obj (op (S.F.obj S.X)) := S.M.obj.map (S.t.app S.X).op
end ContinuousPushforwardComponents
section CohomologyRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.Abelian
structure JFCoRsAdQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [a : HasSheafify J AddCommGrpCat.{0}]
  [b : HasExt.{1} (Sheaf J AddCommGrpCat.{0})]
  M : Sheaf J AddCommGrpCat.{0}
  n : ℕ
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFCoRsAdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoRsAdQData C
open Classical in
noncomputable abbrev JFCoRsAdQAdditiveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoRsAdQInputOf C) : Prop := letI := S.a; letI := S.b; let g := (Sheaf.cohomologyPresheaf.{1} S.M S.n).map S.f.op; ∀ x y : Sheaf.H'.{1} S.M S.n S.Y, g (x+y) = g x + g y
open Classical in
noncomputable abbrev JFCoRsAdQZeroOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoRsAdQInputOf C) : Prop := letI := S.a; letI := S.b; let g := (Sheaf.cohomologyPresheaf.{1} S.M S.n).map S.f.op; g (0 : Sheaf.H'.{1} S.M S.n S.Y) = 0
end CohomologyRestrictions
section AccessibleSubcolimits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAcSbClQData (C : Type) [Leanify.Types.SmallCategory C] where
  k : Cardinal.{0}
  l : Cardinal.{0}
  [r : Fact k.IsRegular]
  [r2 : Fact l.IsRegular]
  [h : IsCardinalAccessibleCategory C k]
  J : Type
  [o : PartialOrder J]
  X : C
  p : (isCardinalPresentable C k).ColimitOfShape J X
  A : Subtype (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT k l J)
  i : J
  hi : i ∈ A.val
abbrev JFAcSbClQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAcSbClQData C
open Classical in
noncomputable abbrev JFAcSbClQRestrictedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcSbClQInputOf C) : C := letI := S.r; letI := S.r2; letI := S.h; letI := S.o; Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit S.k S.l S.p S.A
open Classical in
noncomputable abbrev JFAcSbClQFunctorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcSbClQInputOf C) : C := letI := S.r; letI := S.r2; letI := S.h; letI := S.o; (Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.functor S.k S.l S.p).obj S.A
open Classical in
noncomputable abbrev JFAcSbClQPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcSbClQInputOf C) : letI := S.r; letI := S.o; S.p.diag.obj S.i ⟶ S.X := letI := S.r; letI := S.r2; letI := S.h; letI := S.o; Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.ι S.k S.l S.p S.A S.i S.hi ≫ Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT.colimit.π S.k S.l S.p S.A
open Classical in
noncomputable abbrev JFAcSbClQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAcSbClQInputOf C) : letI := S.r; letI := S.o; S.p.diag.obj S.i ⟶ S.X := letI := S.r; letI := S.o; S.p.ι.app S.i
end AccessibleSubcolimits
section PrelaxIsomorphismImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrLxIsImQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : PrelaxFunctor C D
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  a : f ≅ g
abbrev JFPrLxIsImQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPrLxIsImQData C
open Classical in
noncomputable abbrev JFPrLxIsImQForwardOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPrLxIsImQInputOf C) : Prop := letI := S.d; (S.F.map₂Iso S.a).hom = S.F.map₂ S.a.hom
open Classical in
noncomputable abbrev JFPrLxIsImQBackwardOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPrLxIsImQInputOf C) : Prop := letI := S.d; (S.F.map₂Iso S.a).inv = S.F.map₂ S.a.inv
end PrelaxIsomorphismImages
section OplaxTransformationRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpLxTcRcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  t : Pseudofunctor.StrongTrans F G
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFOpLxTcRcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpLxTcRcQData C
open Classical in
noncomputable abbrev JFOpLxTcRcQComponentOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpLxTcRcQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.mkOfOplax (F := S.F) (G := S.G) S.t.toOplax).app S.X = S.t.app S.X
open Classical in
noncomputable abbrev JFOpLxTcRcQNaturalityOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpLxTcRcQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.mkOfOplax (F := S.F) (G := S.G) S.t.toOplax).naturality S.f = S.t.naturality S.f
end OplaxTransformationRecovery
section RestrictedPseudofunctorCells
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsPsClQData (C : Type) [Leanify.Types.SmallBicategory C] where
  F : Pseudofunctor C Cat.{0,0}
  P : F.ObjectProperty
  [h : P.IsClosedUnderMapObj]
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  a : f ⟶ g
  M : P.Obj X
abbrev JFRsPsClQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRsPsClQData C
open Classical in
noncomputable abbrev JFRsPsClQObjectOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRsPsClQInputOf C) : Prop := letI := S.h; ((S.P.map S.f).obj S.M).obj = (S.F.map S.f).toFunctor.obj S.M.obj
open Classical in
noncomputable abbrev JFRsPsClQCellOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRsPsClQInputOf C) : Prop := letI := S.h; ((S.P.map₂ S.a).app S.M).hom = (S.F.map₂ S.a).toNatTrans.app S.M.obj
open Classical in
noncomputable abbrev JFRsPsClQIdentityOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRsPsClQInputOf C) : Prop := letI := S.h; ((S.P.mapId S.X).hom.app S.M).hom = (S.F.mapId S.X).hom.toNatTrans.app S.M.obj
end RestrictedPseudofunctorCells
section ChosenImageComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChImCmQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  [h : HasImage f]
  M : MonoFactorisation f
abbrev JFChImCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChImCmQData C
open Classical in
noncomputable abbrev JFChImCmQPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChImCmQInputOf C) : letI := S.h; Limits.image S.f ⟶ S.Y := letI := S.h; Limits.image.lift S.M ≫ S.M.m
open Classical in
noncomputable abbrev JFChImCmQInclusionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChImCmQInputOf C) : letI := S.h; Limits.image S.f ⟶ S.Y := letI := S.h; Limits.image.ι S.f
end ChosenImageComparisons
section ChangedShiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChSfCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  A : Type
  B : Type
  [a : AddMonoid A]
  [b : AddMonoid B]
  p : A →+ B
  [c : HasShift C B]
  [d : HasShift D B]
  F : C ⥤ D
  G : C ⥤ D
  t : F ⟶ G
  X : C
abbrev JFChSfCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChSfCpQData C
open Classical in
noncomputable abbrev JFChSfCpQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChSfCpQInputOf C) : Prop := letI := S.b; letI := S.c; letI := S.d; letI := S.a; ((PullbackShift.natTrans S.p S.t).app S.X : (PullbackShift.functor S.p S.F).obj S.X ⟶ (PullbackShift.functor S.p S.G).obj S.X) = S.t.app S.X
open Classical in
noncomputable abbrev JFChSfCpQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChSfCpQInputOf C) : Prop := letI := S.b; letI := S.c; letI := S.d; ((OppositeShift.natTrans S.B S.t).app (op S.X) : (OppositeShift.functor S.B S.G).obj (op S.X) ⟶ (OppositeShift.functor S.B S.F).obj (op S.X)) = (S.t.app S.X).op
end ChangedShiftComponents
section TerminalCommaArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCmPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  L : C ⥤ Discrete PUnit.{1}
  R : D ⥤ Discrete PUnit.{1}
  f : Arrow (Comma L R)
abbrev JFTrCmPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCmPrQData C
open Classical in
noncomputable abbrev JFTrCmPrQProjectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCmPrQInputOf C) : S.f.left.left ⟶ S.f.right.left := ((Comma.equivProd S.L S.R).functor.map S.f.hom).1
open Classical in
noncomputable abbrev JFTrCmPrQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCmPrQInputOf C) : S.f.left.left ⟶ S.f.right.left := ((Comma.fromProd S.L S.R).map ((Comma.equivProd S.L S.R).functor.map S.f.hom)).left
open Classical in
noncomputable abbrev JFTrCmPrQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCmPrQInputOf C) : S.f.left.left ⟶ S.f.right.left := S.f.hom.left
end TerminalCommaArrows
section YonedaElementBases
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYnElBsQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  e : F.Elements
abbrev JFYnElBsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYnElBsQData C
open Classical in
noncomputable abbrev JFYnElBsQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnElBsQInputOf C) : C := ((Functor.Elements.costructuredArrowYonedaEquivalence S.F).functor.obj (op S.e)).left
open Classical in
noncomputable abbrev JFYnElBsQProjectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnElBsQInputOf C) : C := (Functor.Elements.π S.F).leftOp.obj (op S.e)
open Classical in
noncomputable abbrev JFYnElBsQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnElBsQInputOf C) : C := S.e.obj.unop
end YonedaElementBases
section GrothendieckBaseChanges
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrBsChQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : C ⥤ Type
  G : D ⥤ C
  X : Grothendieck (G ⋙ F ⋙ typeToCat)
abbrev JFGrBsChQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGrBsChQData C
open Classical in
noncomputable abbrev JFGrBsChQChangedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrBsChQInputOf C) : C := ((Grothendieck.grothendieckTypeToCat S.F).functor.obj ((Grothendieck.pre (S.F ⋙ typeToCat) S.G).obj S.X)).obj
open Classical in
noncomputable abbrev JFGrBsChQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGrBsChQInputOf C) : C := S.G.obj S.X.base
end GrothendieckBaseChanges
section FiberColimitEvaluation
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFbClEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : D ⥤ Cat.{0,0}
  G : Grothendieck F ⥤ C
  X : D
  [h : ∀ i, HasColimitsOfShape (F.obj i) C]
abbrev JFFbClEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFbClEvQData C
open Classical in
noncomputable abbrev JFFbClEvQEvaluatedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFbClEvQInputOf C) : C := letI := S.h; ((Limits.fiberwiseColim S.F C).obj S.G).obj S.X
open Classical in
noncomputable abbrev JFFbClEvQDiagramOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFbClEvQInputOf C) : C := letI := S.h; (Limits.fiberwiseColimit S.G).obj S.X
open Classical in
noncomputable abbrev JFFbClEvQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFbClEvQInputOf C) : C := letI := S.h; Limits.colimit (Grothendieck.ι S.F S.X ⋙ S.G)
end FiberColimitEvaluation
section CospanTransformationUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsTrUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  F : A ⥤ B
  G : D ⥤ B
  L : E ⥤ C
  R : H ⥤ C
  t : CatCospanTransform F G L R
  X : B
abbrev JFCsTrUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsTrUnQData C
open Classical in
noncomputable abbrev JFCsTrUnQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsTrUnQInputOf C) : S.t.base.obj S.X ⟶ S.t.base.obj S.X := (Limits.CatCospanTransform.leftUnitor S.t).hom.base.app S.X
open Classical in
noncomputable abbrev JFCsTrUnQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsTrUnQInputOf C) : S.t.base.obj S.X ⟶ S.t.base.obj S.X := (Limits.CatCospanTransform.rightUnitor S.t).hom.base.app S.X
open Classical in
noncomputable abbrev JFCsTrUnQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsTrUnQInputOf C) : S.t.base.obj S.X ⟶ S.t.base.obj S.X := 𝟙 (S.t.base.obj S.X)
end CospanTransformationUnits
section SpectralTriangleEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpTrEvQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  [h : IsTriangulated C]
  t : Triangulated.TStructure C
  a : EInt
  b : EInt
  c : EInt
  hab : a ≤ b
  hbc : b ≤ c
  X : C
abbrev JFSpTrEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFSpTrEvQData C
open Classical in
noncomputable abbrev JFSpTrEvQBoundaryOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpTrEvQInputOf C) : Prop := letI := S.h; ((S.t.triangleω₁δ S.a S.b S.c S.hab S.hbc).obj S.X).mor₃ = (S.t.ω₁δ S.a S.b S.c S.hab S.hbc).app S.X
open Classical in
noncomputable abbrev JFSpTrEvQComparisonOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpTrEvQInputOf C) : Prop := letI := S.h; let e := S.t.eTruncLTGEIsoGELT S.a S.c; e.hom.app S.X ≫ e.inv.app S.X = 𝟙 _
end SpectralTriangleEvaluations
section SectionGeneratedSieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFScGnSvQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : C
  Y : C
  Z : C
  x : F.obj (op X)
  y : F.obj (op Y)
  f : Z ⟶ Y
abbrev JFScGnSvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFScGnSvQData C
open Classical in
noncomputable abbrev JFScGnSvQSieveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFScGnSvQInputOf C) : Prop := ((Subfunctor.ofSection S.x).sieveOfSection S.y) S.f
open Classical in
noncomputable abbrev JFScGnSvQRestrictionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFScGnSvQInputOf C) : Prop := ∃ g : op S.X ⟶ op S.Z, S.F.map g S.x = S.F.map S.f.op S.y
end SectionGeneratedSieves
section SquareConstructorComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqCtCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  T : A ⥤ D
  L : A ⥤ E
  R : D ⥤ C
  B : E ⥤ C
  t : T ⋙ R ⟶ L ⋙ B
  X : A
abbrev JFSqCtCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqCtCpQData C
open Classical in
noncomputable abbrev JFSqCtCpQSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqCtCpQInputOf C) : S.R.obj (S.T.obj S.X) ⟶ S.B.obj (S.L.obj S.X) := (TwoSquare.mk S.T S.L S.R S.B S.t).natTrans.app S.X
open Classical in
noncomputable abbrev JFSqCtCpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqCtCpQInputOf C) : S.R.obj (S.T.obj S.X) ⟶ S.B.obj (S.L.obj S.X) := S.t.app S.X
end SquareConstructorComponents
section StructuredArrowPostcomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPoMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  D : Cat.{0,0}
  F : A ⥤ D
  G : D ⥤ C
  X : D
  f : StructuredArrow X F
abbrev JFStPoMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPoMpQData C
open Classical in
noncomputable abbrev JFStPoMpQPostedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPoMpQInputOf C) : S.G.obj S.X ⟶ S.G.obj (S.F.obj S.f.right) := ((StructuredArrow.post S.X S.F S.G).obj S.f).hom
open Classical in
noncomputable abbrev JFStPoMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPoMpQInputOf C) : S.G.obj S.X ⟶ S.G.obj (S.F.obj S.f.right) := S.G.map S.f.hom
end StructuredArrowPostcomposition
section CostructuredArrowPostcomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsPoMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  D : Cat.{0,0}
  F : A ⥤ D
  G : D ⥤ C
  X : D
  f : CostructuredArrow F X
abbrev JFCsPoMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsPoMpQData C
open Classical in
noncomputable abbrev JFCsPoMpQPostedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsPoMpQInputOf C) : S.G.obj (S.F.obj S.f.left) ⟶ S.G.obj S.X := ((CostructuredArrow.post S.F S.G S.X).obj S.f).hom
open Classical in
noncomputable abbrev JFCsPoMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsPoMpQInputOf C) : S.G.obj (S.F.obj S.f.left) ⟶ S.G.obj S.X := S.G.map S.f.hom
end CostructuredArrowPostcomposition

section
open CategoryTheory CategoryTheory.Limits TopCat
structure JBTopFamilyOf where
  I : Type
  X : I → TopCat.{0}
  i : I
  j : I
  p : ∀ a, X a
  w : X i → ℝ
noncomputable abbrev JBTopFamilyWeightOf (z : JBTopFamilyOf) : ℝ :=
  z.w ((Limits.Pi.π z.X z.i :) ((piIsoPi z.X).inv z.p))
noncomputable abbrev JBTopFamilyEdgeOf (z : JBTopFamilyOf) : ℝ :=
  z.w (z.p z.i)
noncomputable abbrev JBTopFamilyProjectionOf (z : JBTopFamilyOf) : Prop :=
  (piIsoPi z.X).inv ≫ Limits.Pi.π z.X z.i = piπ z.X z.i
noncomputable abbrev JBTopFamilyFanOf (z : JBTopFamilyOf) : Prop :=
  (piFan z.X).proj z.i = piπ z.X z.i
noncomputable abbrev JBTopFamilyInclusionOf (z : JBTopFamilyOf) : Prop :=
  Limits.Sigma.ι z.X z.i ≫ (sigmaIsoSigma z.X).hom = sigmaι z.X z.i
noncomputable abbrev JBTopFamilyCofanOf (z : JBTopFamilyOf) : Prop :=
  (sigmaCofan z.X).inj z.i = sigmaι z.X z.i
noncomputable abbrev JBTopFamilyFirstOf (z : JBTopFamilyOf) : Prop :=
  (prodIsoProd (z.X z.i) (z.X z.j)).hom ≫ prodFst = Limits.prod.fst
noncomputable abbrev JBTopFamilySecondOf (z : JBTopFamilyOf) : Prop :=
  (prodIsoProd (z.X z.i) (z.X z.j)).hom ≫ prodSnd = Limits.prod.snd
noncomputable abbrev JBTopFamilyConcreteOf (z : JBTopFamilyOf) : Prop :=
  (prodBinaryFan (z.X z.i) (z.X z.j)).fst = prodFst
noncomputable abbrev JBTopFamilyLeftOf (z : JBTopFamilyOf) : Prop :=
  (TopCat.binaryCofan (z.X z.i) (z.X z.j)).inl (z.p z.i) = Sum.inl (z.p z.i)
noncomputable abbrev JBTopFamilyRightOf (z : JBTopFamilyOf) : Prop :=
  (TopCat.binaryCofan (z.X z.i) (z.X z.j)).inr (z.p z.j) = Sum.inr (z.p z.j)

end
section
open CategoryTheory TopologicalSpace OpenNhds
structure JBMarkedOpenEmbeddingOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  h : _root_.Topology.IsOpenEmbedding f
  x : X
  U : OpenNhds x
  V : OpenNhds x
  W : OpenNhds (f x)
  w : X → ℝ
noncomputable abbrev JBMarkedOpenEmbeddingWeightOf (z : JBMarkedOpenEmbeddingOf) : ℝ :=
  z.w ((infLELeft z.U z.V) ⟨z.x, (z.U ⊓ z.V : OpenNhds z.x).2⟩).val
noncomputable abbrev JBMarkedOpenEmbeddingEdgeOf (z : JBMarkedOpenEmbeddingOf) : ℝ :=
  z.w ((infLERight z.U z.V) ⟨z.x, (z.U ⊓ z.V : OpenNhds z.x).2⟩).val
noncomputable abbrev JBMarkedOpenEmbeddingAmbientOf (z : JBMarkedOpenEmbeddingOf) : Prop :=
  (inclusion z.x).obj ((OpenNhds.map z.f z.x).obj z.W) = (Opens.map z.f).obj z.W.val
noncomputable abbrev JBMarkedOpenEmbeddingIdentityOf (z : JBMarkedOpenEmbeddingOf) : Prop :=
  (inclusionMapIso z.f z.x).hom = 𝟙 _
noncomputable abbrev JBMarkedOpenEmbeddingImageOf (z : JBMarkedOpenEmbeddingOf) : Prop :=
  z.h.functorNhds z.x = z.h.isOpenMap.functorNhds z.x
noncomputable abbrev JBMarkedOpenEmbeddingUnitOf (z : JBMarkedOpenEmbeddingOf) : Prop :=
  z.U ≤ (OpenNhds.map z.f z.x).obj ((z.h.functorNhds z.x).obj z.U)
noncomputable abbrev JBMarkedOpenEmbeddingCounitOf (z : JBMarkedOpenEmbeddingOf) : Prop :=
  (z.h.functorNhds z.x).obj ((OpenNhds.map z.f z.x).obj z.W) ≤ z.W
noncomputable abbrev JBMarkedOpenEmbeddingRightUnitOf (z : JBMarkedOpenEmbeddingOf) : Prop :=
  z.W ≤ (z.h.isInducing.functorNhds z.x).obj ((OpenNhds.map z.f z.x).obj z.W)
noncomputable abbrev JBMarkedOpenEmbeddingRightCounitOf (z : JBMarkedOpenEmbeddingOf) : Prop :=
  (OpenNhds.map z.f z.x).obj ((z.h.isInducing.functorNhds z.x).obj z.U) ≤ z.U

end
section
open CategoryTheory CategoryTheory.Limits FintypeCat
open Profinite.Extend
structure JBDiscreteFiniteOf where
  S : Profinite.{0}
  i : DiscreteQuotient S
  t : StructuredArrow S toProfinite
  x : S
  w : toProfinite.obj t.right → ℝ
noncomputable abbrev JBDiscreteFiniteWeightOf (z : JBDiscreteFiniteOf) : ℝ :=
  z.w ((z.S.asLimitCone'.π.app z.t) z.x)
noncomputable abbrev JBDiscreteFiniteEdgeOf (z : JBDiscreteFiniteOf) : ℝ :=
  z.w (z.t.hom z.x)
noncomputable abbrev JBDiscreteFiniteIndexOf (z : JBDiscreteFiniteOf) : Prop :=
  ((functor z.S.asLimitCone).obj z.i).hom = z.S.asLimitCone.π.app z.i
noncomputable abbrev JBDiscreteFiniteDualOf (z : JBDiscreteFiniteOf) : Prop :=
  ((functorOp z.S.asLimitCone).obj (Opposite.op z.i)).hom = (z.S.asLimitCone.π.app z.i).op
noncomputable abbrev JBDiscreteFiniteFiniteOf (z : JBDiscreteFiniteOf) : Prop :=
  z.S.fintypeDiagram'.obj z.t = z.t.right
noncomputable abbrev JBDiscreteFiniteSpaceOf (z : JBDiscreteFiniteOf) : Prop :=
  z.S.diagram'.obj z.t = toProfinite.obj z.t.right
noncomputable abbrev JBDiscreteFiniteConeOf (z : JBDiscreteFiniteOf) : Prop :=
  (cone (𝟭 Profinite) z.S).pt = z.S
noncomputable abbrev JBDiscreteFiniteLimitOf (z : JBDiscreteFiniteOf) : Prop :=
  z.S.asLimit'.lift z.S.asLimitCone' = 𝟙 _
noncomputable abbrev JBDiscreteFiniteBundleOf (z : JBDiscreteFiniteOf) : Prop :=
  z.S.lim'.cone = z.S.asLimitCone'
noncomputable abbrev JBDiscreteFiniteExtensionOf (z : JBDiscreteFiniteOf) : Prop :=
  (isLimitCone z.S.asLimitCone (𝟭 Profinite) z.S.asLimit z.S.asLimit).lift z.S.asLimitCone' = z.S.lim'.isLimit.lift z.S.asLimitCone'
noncomputable abbrev JBDiscreteFiniteColimitOf (z : JBDiscreteFiniteOf) : Prop :=
  (isColimitCocone z.S.asLimitCone (𝟭 Profiniteᵒᵖ) z.S.asLimit z.S.asLimit.op).desc (cocone (𝟭 Profiniteᵒᵖ) z.S) = 𝟙 _

end
section
open CategoryTheory CategoryTheory.Limits FintypeCat
open LightProfinite.Extend
structure JBSequentialFiniteOf where
  S : LightProfinite.{0}
  i : ℕᵒᵖ
  t : StructuredArrow S toLightProfinite
  x : S
  w : toLightProfinite.obj t.right → ℝ
noncomputable abbrev JBSequentialFiniteWeightOf (z : JBSequentialFiniteOf) : ℝ :=
  z.w ((z.S.asLimitCone'.π.app z.t) z.x)
noncomputable abbrev JBSequentialFiniteEdgeOf (z : JBSequentialFiniteOf) : ℝ :=
  z.w (z.t.hom z.x)
noncomputable abbrev JBSequentialFiniteIndexOf (z : JBSequentialFiniteOf) : Prop :=
  ((functor z.S.asLimitCone).obj z.i).hom = z.S.asLimitCone.π.app z.i
noncomputable abbrev JBSequentialFiniteDualOf (z : JBSequentialFiniteOf) : Prop :=
  ((functorOp z.S.asLimitCone).obj (z.i.unop)).hom = (z.S.asLimitCone.π.app z.i).op
noncomputable abbrev JBSequentialFiniteFiniteOf (z : JBSequentialFiniteOf) : Prop :=
  z.S.fintypeDiagram'.obj z.t = z.t.right
noncomputable abbrev JBSequentialFiniteSpaceOf (z : JBSequentialFiniteOf) : Prop :=
  z.S.diagram'.obj z.t = toLightProfinite.obj z.t.right
noncomputable abbrev JBSequentialFiniteConeOf (z : JBSequentialFiniteOf) : Prop :=
  (cone (𝟭 LightProfinite) z.S).pt = z.S
noncomputable abbrev JBSequentialFiniteLimitOf (z : JBSequentialFiniteOf) : Prop :=
  z.S.asLimit'.lift z.S.asLimitCone' = 𝟙 _
noncomputable abbrev JBSequentialFiniteBundleOf (z : JBSequentialFiniteOf) : Prop :=
  z.S.lim'.cone = z.S.asLimitCone'
noncomputable abbrev JBSequentialFiniteExtensionOf (z : JBSequentialFiniteOf) : Prop :=
  (isLimitCone z.S.asLimitCone (𝟭 LightProfinite) z.S.asLimit z.S.asLimit).lift z.S.asLimitCone' = z.S.lim'.isLimit.lift z.S.asLimitCone'
noncomputable abbrev JBSequentialFiniteColimitOf (z : JBSequentialFiniteOf) : Prop :=
  (isColimitCocone z.S.asLimitCone (𝟭 LightProfiniteᵒᵖ) z.S.asLimit z.S.asLimit.op).desc (cocone (𝟭 LightProfiniteᵒᵖ) z.S) = 𝟙 _

end
section
open SSet CategoryTheory Nerve SimplicialObject.Truncated
open SSet.Truncated SSet.Truncated.HomotopyCategory
open scoped Simplicial
structure JBNerveComparisonOf (C : Type) [SmallCategory C] where
  X : SSet.Truncated.{0} 2
  x : X _⦋0⦌₂
  y : X _⦋0⦌₂
  e : SSet.Truncated.Edge x y
  p : X ⟶ (SSet.truncation 2).obj (nerve C)
  F : X.HomotopyCategory ⥤ C
  G : C ⥤ C
  w : C → ℝ
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBNerveComparisonWeightOf (z : JBNerveComparisonOf C) : ℝ :=
  z.w ((descOfTruncation z.p).obj (mk z.x))
noncomputable abbrev JBNerveComparisonEdgeOf (z : JBNerveComparisonOf C) : ℝ :=
  z.w (nerveEquiv (z.p.app _ z.x))
noncomputable abbrev JBNerveComparisonDescentOf (z : JBNerveComparisonOf C) : Prop :=
  (descOfTruncation z.p).map (homMk z.e) = nerve.homEquiv (z.e.map z.p)
noncomputable abbrev JBNerveComparisonLiftOf (z : JBNerveComparisonOf C) : Prop :=
  (homToNerveMk z.F).app _ z.e.edge = ComposableArrows.mk₁ (z.F.map (homMk z.e))
noncomputable abbrev JBNerveComparisonSourceOf (z : JBNerveComparisonOf C) : Prop :=
  (homToNerveMk z.F).app _ z.x = nerveEquiv.symm (z.F.obj (mk z.x))
noncomputable abbrev JBNerveComparisonForwardOf (z : JBNerveComparisonOf C) : Prop :=
  homToNerveMk (descOfTruncation z.p) = z.p
noncomputable abbrev JBNerveComparisonBackwardOf (z : JBNerveComparisonOf C) : Prop :=
  descOfTruncation (homToNerveMk z.F) = z.F
noncomputable abbrev JBNerveComparisonAdjointOf (z : JBNerveComparisonOf C) : Prop :=
  nerve₂Adj.homEquiv z.X (Cat.of C) z.F.toCatHom = homToNerveMk z.F
noncomputable abbrev JBNerveComparisonReconstructionOf (z : JBNerveComparisonOf C) : Prop :=
  nerve.functorOfNerveMap ((SSet.truncation 2).map (nerveMap z.G)) = z.G
noncomputable abbrev JBNerveComparisonFaithfulnessOf (z : JBNerveComparisonOf C) : Prop :=
  nerve.fullyFaithfulNerveFunctor₂.preimage (nerveFunctor₂.map z.G.toCatHom) = z.G.toCatHom
noncomputable abbrev JBNerveComparisonCounitOf (z : JBNerveComparisonOf C) : Prop :=
  nerveFunctorCompHoFunctorIso.hom.app (Cat.of C) ≫ z.G.toCatHom = nerveAdjunction.counit.app (Cat.of C) ≫ z.G.toCatHom

end
section
structure JBAffineCoordinatesOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  x : E
  y : E
  p : Homogenization ℝ E
  f : E →ᵃ[ℝ] E
  e : E ≃ᵃ[ℝ] E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineCoordinatesWeightOf (z : JBAffineCoordinatesOf E) : ℝ :=
  Homogenization.weight (Homogenization.map z.f z.p)
noncomputable abbrev JBAffineCoordinatesBaseOf (z : JBAffineCoordinatesOf E) : ℝ :=
  Homogenization.weight z.p
noncomputable abbrev JBAffineCoordinatesPointOf (z : JBAffineCoordinatesOf E) : Prop :=
  Homogenization.toProd (Homogenization.ofPoint (R := ℝ) z.x) = (z.x, 1)
noncomputable abbrev JBAffineCoordinatesVectorOf (z : JBAffineCoordinatesOf E) : Prop :=
  Homogenization.toProd (Homogenization.ofVector (R := ℝ) (P := E) z.y) = (z.y, 0)
noncomputable abbrev JBAffineCoordinatesDifferenceOf (z : JBAffineCoordinatesOf E) : Prop :=
  Homogenization.ofVector (R := ℝ) (P := E) (z.x -ᵥ z.y) = Homogenization.ofPoint z.x - Homogenization.ofPoint z.y
noncomputable abbrev JBAffineCoordinatesLiftOf (z : JBAffineCoordinatesOf E) : Prop :=
  Homogenization.lift z.f (Homogenization.ofPoint z.x) = z.f z.x
noncomputable abbrev JBAffineCoordinatesLinearOf (z : JBAffineCoordinatesOf E) : Prop :=
  Homogenization.liftₗ ℝ z.f (Homogenization.ofVector z.y) = z.f.linear z.y
noncomputable abbrev JBAffineCoordinatesCompositionOf (z : JBAffineCoordinatesOf E) : Prop :=
  Homogenization.lift z.f (Homogenization.map z.e.toAffineMap z.p) = Homogenization.lift (z.f.comp z.e.toAffineMap) z.p
noncomputable abbrev JBAffineCoordinatesInverseOf (z : JBAffineCoordinatesOf E) : Prop :=
  (Homogenization.congr z.e).symm = Homogenization.congr z.e.symm

end
section MappedPresieveFamilies
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMpPsFmQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  Q : Cᵒᵖ ⥤ Type
  X : C
  R : Presieve X
  f : P ⟶ Q
  x : Presieve.FamilyOfElements P R
  t : P.obj (op X)
abbrev JFMpPsFmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMpPsFmQData C
open Classical in
noncomputable abbrev JFMpPsFmQCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMpPsFmQInputOf C) : Prop := S.x.Compatible
open Classical in
noncomputable abbrev JFMpPsFmQImageCompatibleOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMpPsFmQInputOf C) : Prop := (S.x.map S.f).Compatible
open Classical in
noncomputable abbrev JFMpPsFmQGluedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMpPsFmQInputOf C) : Prop := S.x.IsAmalgamation S.t
open Classical in
noncomputable abbrev JFMpPsFmQImageGluedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMpPsFmQInputOf C) : Prop := (S.x.map S.f).IsAmalgamation (S.f.app (op S.X) S.t)
end MappedPresieveFamilies
section InjectiveExtRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInExRcQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  [h : HasExt.{0} C]
  X : C
  Y : C
  R : InjectiveResolution Y
  n : ℕ
  f : X ⟶ R.cocomplex.X n
  w : f ≫ R.cocomplex.d n (n+1) = 0
abbrev JFInExRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFInExRcQData C
open Classical in
noncomputable abbrev JFInExRcQNegatedOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFInExRcQInputOf C) : Prop := letI := S.h; let x := S.R.extMk S.f (S.n+1) rfl S.w; -x = S.R.extMk (-S.f) (S.n+1) rfl (by simp [S.w])
open Classical in
noncomputable abbrev JFInExRcQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFInExRcQInputOf C) : Prop := letI := S.h; let x := S.R.extMk S.f (S.n+1) rfl S.w; let e := S.R.extEquivCohomologyClass (X := S.X) (n := S.n); e.symm (e x) = x
end InjectiveExtRepresentatives
section ProjectiveExtRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrExRcQData (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] where
  [h : HasExt.{0} C]
  X : C
  Y : C
  R : ProjectiveResolution X
  n : ℕ
  f : R.complex.X n ⟶ Y
  w : R.complex.d (n+1) n ≫ f = 0
abbrev JFPrExRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Abelian C] := JFPrExRcQData C
open Classical in
noncomputable abbrev JFPrExRcQNegatedOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrExRcQInputOf C) : Prop := letI := S.h; let x := S.R.extMk S.f (S.n+1) rfl S.w; -x = S.R.extMk (-S.f) (S.n+1) rfl (by simp [S.w])
open Classical in
noncomputable abbrev JFPrExRcQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] [Abelian C] (S : JFPrExRcQInputOf C) : Prop := letI := S.h; let x := S.R.extMk S.f (S.n+1) rfl S.w; let e := S.R.extEquivCohomologyClass (Y := S.Y) (n := S.n); e.symm (e x) = x
end ProjectiveExtRepresentatives
section RepresentedCharacteristicMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRpChMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [a : HasPullbacks C]
  T : C
  h : SubobjectRepresentableBy T
  U : C
  X : C
  m : U ⟶ X
  [b : Mono m]
abbrev JFRpChMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRpChMpQData C
open Classical in
noncomputable abbrev JFRpChMpQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRpChMpQInputOf C) : Prop := letI := S.a; letI := S.b; S.h.homEquiv (S.h.χ S.m) = Subobject.mk S.m
open Classical in
noncomputable abbrev JFRpChMpQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRpChMpQInputOf C) : Prop := letI := S.a; letI := S.b; (Subobject.pullback (S.h.χ S.m)).obj S.h.Ω₀ = Subobject.mk S.m
end RepresentedCharacteristicMaps
section DirectedTerminalPieces
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFDiTrPcQSingletonOf (S : JFUMdDirectedOf) : Prop := letI := S.regular; ∀ i : S.poset.obj, S.poset.PropSet {i}
open Classical in
noncomputable abbrev JFDiTrPcQUniversalOf (S : JFUMdDirectedOf) : Prop := letI := S.regular; Nonempty (IsColimit S.poset.cocone)
end DirectedTerminalPieces
section PithCellRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPtClRcQData (C : Type) [Leanify.Types.SmallBicategory C] where
  [h : Bicategory.IsLocallyGroupoid C]
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  t : f ⟶ g
abbrev JFPtClRcQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPtClRcQData C
open Classical in
noncomputable abbrev JFPtClRcQArrowOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPtClRcQInputOf C) : Prop := letI := S.d; letI := S.h; ((Bicategory.Pith.pseudofunctorToPith S.F).comp (Bicategory.Pith.inclusion S.D)).map S.f = S.F.map S.f
open Classical in
noncomputable abbrev JFPtClRcQCellOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPtClRcQInputOf C) : Prop := letI := S.d; letI := S.h; ((Bicategory.Pith.pseudofunctorToPith S.F).comp (Bicategory.Pith.inclusion S.D)).map₂ S.t = S.F.map₂ S.t
end PithCellRecovery
section RestrictedSliceConstructors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsSlCtQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [h : Q.IsMultiplicative]
  X : C
  Y : C
  f : X ⟶ Y
  w : P f
abbrev JFRsSlCtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsSlCtQData C
open Classical in
noncomputable abbrev JFRsSlCtQOverOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsSlCtQInputOf C) : S.X ⟶ S.Y := letI := S.h; (MorphismProperty.Over.mk (P := S.P) S.Q S.f S.w).hom
open Classical in
noncomputable abbrev JFRsSlCtQUnderOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsSlCtQInputOf C) : S.X ⟶ S.Y := letI := S.h; (MorphismProperty.Under.mk (P := S.P) S.Q S.f S.w).hom
open Classical in
noncomputable abbrev JFRsSlCtQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsSlCtQInputOf C) : S.X ⟶ S.Y := S.f
end RestrictedSliceConstructors
section SheafImageFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShImFaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : Sheaf J (Type 0)
  Y : Sheaf J (Type 0)
  f : X ⟶ Y
abbrev JFShImFaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShImFaQData C
open Classical in
noncomputable abbrev JFShImFaQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShImFaQInputOf C) : Prop := (Sheaf.toImage S.f : S.X ⟶ Sheaf.image S.f) ≫ Sheaf.imageι S.f = S.f
open Classical in
noncomputable abbrev JFShImFaQEpicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShImFaQInputOf C) : Prop := Epi (Sheaf.toImage S.f)
open Classical in
noncomputable abbrev JFShImFaQMonicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShImFaQInputOf C) : Prop := Mono (Sheaf.imageι S.f)
end SheafImageFactorizations
section IncludedSummandArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInSmArQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : FormalCoproduct.{0} C
  i : Y.I
  f : X ⟶ Y.obj i
abbrev JFInSmArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInSmArQData C
open Classical in
noncomputable abbrev JFInSmArQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSmArQInputOf C) : S.X ⟶ S.Y.obj S.i := (Limits.FormalCoproduct.Hom.asSigma (Limits.FormalCoproduct.Hom.fromIncl (Y := S.Y) S.i S.f)).2
open Classical in
noncomputable abbrev JFInSmArQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInSmArQInputOf C) : S.X ⟶ S.Y.obj S.i := S.f
end IncludedSummandArrows
section FormalPowerReindexing
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFoPwRiQData (C : Type) [Leanify.Types.SmallCategory C] where
  U : FormalCoproduct.{0} C
  V : FormalCoproduct.{0} C
  f : U ⟶ V
  A : Type
  B : Type
  [a : HasProductsOfShape A C]
  [b : HasProductsOfShape B C]
  g : A → B
  i : A
abbrev JFFoPwRiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFoPwRiQData C
open Classical in
noncomputable abbrev JFFoPwRiQSquareOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoPwRiQInputOf C) : Prop := letI := S.a; letI := S.b; S.U.mapPower S.g ≫ FormalCoproduct.powerMap S.f S.A = FormalCoproduct.powerMap S.f S.B ≫ S.V.mapPower S.g
open Classical in
noncomputable abbrev JFFoPwRiQProjectionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFoPwRiQInputOf C) : Prop := letI := S.a; letI := S.b; S.U.mapPower S.g ≫ S.U.powerπ S.i = S.U.powerπ (S.g S.i)
end FormalPowerReindexing
section ComponentwiseFormalPullbacks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCpFmPbQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : FormalCoproduct.{0} C
  Y : FormalCoproduct.{0} C
  Z : FormalCoproduct.{0} C
  f : X ⟶ Z
  g : Y ⟶ Z
  pb : ∀ i : Function.Pullback f.f g.f,
    PullbackCone (f.φ i.1.1 ≫ eqToHom (by rw [i.2])) (g.φ i.1.2)
  h : ∀ i, IsLimit (pb i)
abbrev JFCpFmPbQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCpFmPbQData C
open Classical in
noncomputable abbrev JFCpFmPbQCommutesOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCpFmPbQInputOf C) : Prop := let c := FormalCoproduct.pullbackCone S.f S.g S.pb; c.fst ≫ S.f = c.snd ≫ S.g
open Classical in
noncomputable abbrev JFCpFmPbQUniversalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCpFmPbQInputOf C) : Prop := Nonempty (IsLimit (FormalCoproduct.pullbackCone S.f S.g S.pb))
end ComponentwiseFormalPullbacks
section MappedMatrixEntries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMpMtEnQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  D : Cat.{0,0}
  [a : Preadditive D]
  F : D ⥤ C
  [h : F.Additive]
  M : Mat_ D
  N : Mat_ D
  f : M ⟶ N
  i : M.ι
  j : N.ι
abbrev JFMpMtEnQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFMpMtEnQData C
open Classical in
noncomputable abbrev JFMpMtEnQMatrixOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFMpMtEnQInputOf C) : letI := S.a; S.F.obj (S.M.X S.i) ⟶ S.F.obj (S.N.X S.j) := letI := S.a; letI := S.h; S.F.mapMat_.map S.f S.i S.j
open Classical in
noncomputable abbrev JFMpMtEnQEntryOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFMpMtEnQInputOf C) : letI := S.a; S.F.obj (S.M.X S.i) ⟶ S.F.obj (S.N.X S.j) := letI := S.a; S.F.map (S.f S.i S.j)
end MappedMatrixEntries
section MayerVietorisExactness
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMvSqExQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [a : HasWeakSheafify J (Type 0)]
  [b : HasSheafify J AddCommGrpCat.{0}]
  M : J.MayerVietorisSquare
abbrev JFMvSqExQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMvSqExQData C
open Classical in
noncomputable abbrev JFMvSqExQExactOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMvSqExQInputOf C) : Prop := letI := S.a; letI := S.b; S.M.shortComplex.Exact
open Classical in
noncomputable abbrev JFMvSqExQShortOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMvSqExQInputOf C) : Prop := letI := S.a; letI := S.b; S.M.shortComplex.ShortExact
end MayerVietorisExactness
section SheafFiberInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFbInQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  J : GrothendieckTopology C
  X : C
  f : Arrow (Sheaf (J.over X) A)
abbrev JFShFbInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFbInQData C
open Classical in
noncomputable abbrev JFShFbInQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFbInQInputOf C) : S.X ⟶ S.X := ((Pseudofunctor.CoGrothendieck.ι (S.J.pseudofunctorOver S.A) S.X).map S.f.hom).base
open Classical in
noncomputable abbrev JFShFbInQBaseOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFbInQInputOf C) : S.X ⟶ S.X := 𝟙 S.X
end SheafFiberInclusions
section SingleArrowDescentCoalgebras
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiArDcQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) (Bicategory.Adj Cat.{0,0})
  I : Type
  [h : Unique I]
  X : C
  Y : C
  f : X ⟶ Y
  D : F.DescentDataAsCoalgebra (fun (_ : I) => f)
abbrev JFSiArDcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiArDcQData C
open Classical in
noncomputable abbrev JFSiArDcQObjectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiArDcQInputOf C) : Prop := letI := S.h; let A := (Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence S.F S.I S.f).functor.obj S.D; A.A = S.D.obj default
open Classical in
noncomputable abbrev JFSiArDcQStructureOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiArDcQInputOf C) : Prop := letI := S.h; let A := (Pseudofunctor.DescentDataAsCoalgebra.coalgebraEquivalence S.F S.I S.f).functor.obj S.D; A.a = S.D.hom default default
end SingleArrowDescentCoalgebras
section SubpresheafGeneratorImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSbGnImQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  f : F ⟶ G
  P : Subfunctor F
  I : Type
  X : I → Cᵒᵖ
  x : ∀ i, F.obj (X i)
  i : I
abbrev JFSbGnImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSbGnImQData C
open Classical in
noncomputable abbrev JFSbGnImQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbGnImQInputOf C) : Prop := S.P.IsGeneratedBy S.x
open Classical in
noncomputable abbrev JFSbGnImQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbGnImQInputOf C) : Prop := (S.P.image S.f).IsGeneratedBy (fun i => S.f.app (S.X i) (S.x i))
open Classical in
noncomputable abbrev JFSbGnImQMemberOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSbGnImQInputOf C) : Prop := S.x S.i ∈ S.P.obj (S.X S.i)
end SubpresheafGeneratorImages
section YonedaCollectionProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYnCoPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cᵒᵖ ⥤ Type
  X : C
  F : (CostructuredArrow yoneda A)ᵒᵖ ⥤ Type
  s : yoneda.obj X ⟶ A
  x : F.obj (op (CostructuredArrow.mk s))
abbrev JFYnCoPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYnCoPrQData C
open Classical in
noncomputable abbrev JFYnCoPrQArrowOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnCoPrQInputOf C) : Prop := (OverPresheafAux.YonedaCollection.mk (F := S.F) S.s S.x).fst = S.s
open Classical in
noncomputable abbrev JFYnCoPrQElementOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnCoPrQInputOf C) : Prop := yonedaEquiv (OverPresheafAux.YonedaCollection.mk (F := S.F) S.s S.x).fst = yonedaEquiv S.s
end YonedaCollectionProjections
section LeftKanLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfKnEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  D : Cat.{0,0}
  L : A ⥤ D
  F : A ⥤ C
  E : Functor.LeftExtension L F
  Y : D
  f : CostructuredArrow L Y
abbrev JFLfKnEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfKnEvQData C
open Classical in
noncomputable abbrev JFLfKnEvQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfKnEvQInputOf C) : S.F.obj S.f.left ⟶ S.E.right.obj S.Y := (S.E.coconeAt S.Y).ι.app S.f
open Classical in
noncomputable abbrev JFLfKnEvQPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfKnEvQInputOf C) : S.F.obj S.f.left ⟶ S.E.right.obj S.Y := S.E.hom.app S.f.left ≫ S.E.right.map S.f.hom
end LeftKanLegs
section RightKanLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtKnEvQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  D : Cat.{0,0}
  L : A ⥤ D
  F : A ⥤ C
  E : Functor.RightExtension L F
  Y : D
  f : StructuredArrow Y L
abbrev JFRtKnEvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRtKnEvQData C
open Classical in
noncomputable abbrev JFRtKnEvQLegOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtKnEvQInputOf C) : S.E.left.obj S.Y ⟶ S.F.obj S.f.right := (S.E.coneAt S.Y).π.app S.f
open Classical in
noncomputable abbrev JFRtKnEvQPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtKnEvQInputOf C) : S.E.left.obj S.Y ⟶ S.F.obj S.f.right := S.E.left.map S.f.hom ≫ S.E.hom.app S.f.right
end RightKanLegs
section EnrichedIdentityMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnIdHmQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : Type
  [h : EnrichedCategory C D]
  X : D
  Y : D
abbrev JFEnIdHmQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEnIdHmQData C
open Classical in
noncomputable abbrev JFEnIdHmQActionOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnIdHmQInputOf C) : letI := S.h; (S.X ⟶[C] S.Y) ⟶ (S.X ⟶[C] S.Y) := letI := S.h; (EnrichedFunctor.id C S.D).map S.X S.Y
open Classical in
noncomputable abbrev JFEnIdHmQIdentityOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnIdHmQInputOf C) : letI := S.h; (S.X ⟶[C] S.Y) ⟶ (S.X ⟶[C] S.Y) := letI := S.h; 𝟙 (S.X ⟶[C] S.Y)
end EnrichedIdentityMaps
section SumJoinMorphismImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmJnMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSmJnMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmJnMpQData C
open Classical in
noncomputable abbrev JFSmJnMpQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmJnMpQInputOf C) : Prop := (Join.fromSum C S.D).map ((Sum.inl_ C S.D).map S.f) = (Join.inclLeft C S.D).map S.f
open Classical in
noncomputable abbrev JFSmJnMpQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmJnMpQInputOf C) : Prop := (Join.fromSum S.D C).map ((Sum.inr_ S.D C).map S.f) = (Join.inclRight S.D C).map S.f
end SumJoinMorphismImages
section OppositeFractionRelations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFrRlQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  f : W.RightFraction X Y
  g : W.RightFraction X Y
abbrev JFOpFrRlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpFrRlQData C
open Classical in
noncomputable abbrev JFOpFrRlQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpFrRlQInputOf C) : Prop := MorphismProperty.RightFractionRel S.f S.g
open Classical in
noncomputable abbrev JFOpFrRlQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpFrRlQInputOf C) : Prop := MorphismProperty.LeftFractionRel S.f.op S.g.op
end OppositeFractionRelations
section UniversalLocalizationLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnLoLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  W : MorphismProperty C
  G : C ⥤ D
  h : W.IsInvertedBy G
abbrev JFUnLoLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnLoLfQData C
open Classical in
noncomputable abbrev JFUnLoLfQFactorOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnLoLfQInputOf C) : Prop := S.W.Q ⋙ Localization.Construction.lift S.G S.h = S.G
open Classical in
noncomputable abbrev JFUnLoLfQUniqueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnLoLfQInputOf C) : Prop := ∀ H : S.W.Localization ⥤ S.D, S.W.Q ⋙ H = S.G → H = Localization.Construction.lift S.G S.h
end UniversalLocalizationLifts
section MonoOverLiftComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoOvLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  X : C
  Y : D
  F : Over Y ⥤ Over X
  h : ∀ f : MonoOver Y, Mono (F.obj ((MonoOver.forget Y).obj f)).hom
  M : MonoOver Y
abbrev JFMoOvLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoOvLfQData C
open Classical in
noncomputable abbrev JFMoOvLfQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoOvLfQInputOf C) : (S.F.obj ((MonoOver.forget S.Y).obj S.M)).left ⟶ S.X := ((MonoOver.forget S.X).obj ((MonoOver.lift S.F S.h).obj S.M)).hom
open Classical in
noncomputable abbrev JFMoOvLfQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoOvLfQInputOf C) : (S.F.obj ((MonoOver.forget S.Y).obj S.M)).left ⟶ S.X := (S.F.obj ((MonoOver.forget S.Y).obj S.M)).hom
end MonoOverLiftComponents
section LocalizationTensorComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFLoTnCmQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : Cat.{0,0}
  L : C ⥤ D
  W : MorphismProperty C
  [a : W.IsMonoidal]
  [b : L.IsLocalization W]
  U : D
  e : L.obj (𝟙_ C) ≅ U
  X : C
  Y : C
abbrev JFLoTnCmQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFLoTnCmQData C
open Classical in
noncomputable abbrev JFLoTnCmQForwardOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLoTnCmQInputOf C) : Prop := letI := S.a; letI := S.b; let f := Localization.Monoidal.μ S.L S.W S.e S.X S.Y; f.hom ≫ f.inv = 𝟙 _
open Classical in
noncomputable abbrev JFLoTnCmQReverseOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLoTnCmQInputOf C) : Prop := letI := S.a; letI := S.b; let f := Localization.Monoidal.μ S.L S.W S.e S.X S.Y; f.inv ≫ f.hom = 𝟙 _
end LocalizationTensorComparisons
section SheafTruthPullbacks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShTrPbQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : Sheaf J (Type 0)
  Y : Sheaf J (Type 0)
  m : X ⟶ Y
  [h : Mono m]
abbrev JFShTrPbQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShTrPbQData C
open Classical in
noncomputable abbrev JFShTrPbQPullbackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShTrPbQInputOf C) : Prop := letI := S.h; IsPullback S.m ((Sheaf.isTerminalTerminal S.J _).from S.X) (Sheaf.χ S.m) (Sheaf.truth S.J)
open Classical in
noncomputable abbrev JFShTrPbQUniqueOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShTrPbQInputOf C) : Prop := letI := S.h; ∀ t : S.Y ⟶ Sheaf.Ω S.J, IsPullback S.m ((Sheaf.isTerminalTerminal S.J _).from S.X) t (Sheaf.truth S.J) → t = Sheaf.χ S.m
end SheafTruthPullbacks
section StrongHypercoverGluing
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStHyGlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : Cᵒᵖ ⥤ Type
  x : ∀ i, F.obj (op (E.X i))
  w : ∀ ⦃i j : E.I₀⦄ (k : E.I₁ i j), F.map (E.p₁ k).op (x i) = F.map (E.p₂ k).op (x j)
abbrev JFStHyGlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStHyGlQData C
open Classical in
noncomputable abbrev JFStHyGlQConditionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStHyGlQInputOf C) : Prop := S.E.IsStronglySheafFor S.F
open Classical in
noncomputable abbrev JFStHyGlQGluedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStHyGlQInputOf C) : Prop := ∃ h : S.E.IsStronglySheafFor S.F, ∀ i, S.F.map (S.E.f i).op (h.amalgamate S.x S.w) = S.x i
open Classical in
noncomputable abbrev JFStHyGlQLimitOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStHyGlQInputOf C) : Prop := Nonempty (IsLimit (S.E.multifork S.F))
end StrongHypercoverGluing
section CoverOverlapProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCvOvPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  i : V.Arrow
  j : V.Arrow
  k : i.Relation j
  [h : HasPullback (V.preOneHypercover.f i) (V.preOneHypercover.f j)]
abbrev JFCvOvPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCvOvPrQData C
open Classical in
noncomputable abbrev JFCvOvPrQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvOvPrQInputOf C) : Prop := letI := S.h; S.V.preOneHypercover.toPullback S.k ≫ pullback.fst (S.V.preOneHypercover.f S.i) (S.V.preOneHypercover.f S.j) = S.k.g₁
open Classical in
noncomputable abbrev JFCvOvPrQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCvOvPrQInputOf C) : Prop := letI := S.h; S.V.preOneHypercover.toPullback S.k ≫ pullback.snd (S.V.preOneHypercover.f S.i) (S.V.preOneHypercover.f S.j) = S.k.g₂
end CoverOverlapProjections
section CocontinuousSheafImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCtShImQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  G : A ⥤ B
  J : GrothendieckTopology A
  K : GrothendieckTopology B
  [h : G.IsCocontinuous J K]
  [r : ∀ F : Aᵒᵖ ⥤ C, G.op.HasPointwiseRightKanExtension F]
  M : Sheaf J C
  Y : B
abbrev JFCoCtShImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCtShImQData C
open Classical in
noncomputable abbrev JFCoCtShImQPushOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCtShImQInputOf C) : C := letI := S.h; letI := S.r; ((S.G.sheafPushforwardCocontinuous C S.J S.K).obj S.M).obj.obj (op S.Y)
open Classical in
noncomputable abbrev JFCoCtShImQExtensionOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCtShImQInputOf C) : C := letI := S.r; (S.G.op.ran.obj S.M.obj).obj (op S.Y)
end CocontinuousSheafImages
section ParametrizedSquareMates
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaSqMtQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ B ⥤ C
  G : Aᵒᵖ ⥤ C ⥤ B
  h : ParametrizedAdjunction F G
  f : Arrow A
  g : Arrow B
  k : Arrow C
  p : F.PushoutObjObj f.hom g.hom
  q : G.PullbackObjObj f.hom k.hom
  t : Arrow.mk p.ι ⟶ Arrow.mk k.hom
abbrev JFPaSqMtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaSqMtQData C
open Classical in
noncomputable abbrev JFPaSqMtQForwardOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaSqMtQInputOf C) : Prop := ((S.h.arrowHomEquiv S.p S.q) S.t).left = S.h.homEquiv (S.p.inl ≫ S.t.left)
open Classical in
noncomputable abbrev JFPaSqMtQRecoveredOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaSqMtQInputOf C) : Prop := let e := S.h.arrowHomEquiv S.p S.q; e.symm (e S.t) = S.t
end ParametrizedSquareMates
section PushoutRelationSymmetry
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoReSyQData where
  A : Type
  B : Type
  D : Type
  f : D ⟶ A
  g : D ⟶ B
  x : A ⊕ B
  y : A ⊕ B
abbrev JFPoReSyQInputOf := JFPoReSyQData
open Classical in
noncomputable abbrev JFPoReSyQForwardOf (S : JFPoReSyQInputOf) : Prop := Limits.Types.Pushout.Rel' S.f S.g S.x S.y
open Classical in
noncomputable abbrev JFPoReSyQBackwardOf (S : JFPoReSyQInputOf) : Prop := Limits.Types.Pushout.Rel' S.f S.g S.y S.x
end PushoutRelationSymmetry
section PointedGaloisArrows
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.PreGaloisCategory
structure JFPtGaArQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : GaloisCategory C]
  F : C ⥤ FintypeCat.{0}
  A : PointedGaloisObject F
  B : PointedGaloisObject F
  f : A ⟶ B
abbrev JFPtGaArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPtGaArQData C
open Classical in
noncomputable abbrev JFPtGaArQIncludedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtGaArQInputOf C) : letI := S.h; S.A.obj ⟶ S.B.obj := letI := S.h; (PreGaloisCategory.PointedGaloisObject.incl S.F).map S.f
open Classical in
noncomputable abbrev JFPtGaArQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPtGaArQInputOf C) : letI := S.h; S.A.obj ⟶ S.B.obj := letI := S.h; S.f.val
end PointedGaloisArrows
section TransportedMonoidalUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrMoUnQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  D : Cat.{0,0}
  e : C ≌ D
  X : C
abbrev JFTrMoUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFTrMoUnQData C
open Classical in
noncomputable abbrev JFTrMoUnQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTrMoUnQInputOf C) : S.X ⟶ S.e.inverse.obj (S.e.functor.obj S.X) := (Monoidal.equivalenceTransported S.e).unit.app S.X
open Classical in
noncomputable abbrev JFTrMoUnQGivenOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFTrMoUnQInputOf C) : S.X ⟶ S.e.inverse.obj (S.e.functor.obj S.X) := S.e.unit.app S.X
end TransportedMonoidalUnits
section ContinuousActionChanges
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtAcChQData (G : Type) [Monoid G] [TopologicalSpace G] where
  V : Type 1
  [cat : Category.{0} V]
  F : V → V → Type
  U : V → Type
  [fl : ∀ X Y, FunLike (F X Y) (U X) (U Y)]
  [cc : ConcreteCategory V F]
  [ft : HasForget₂ V TopCat.{0}]

  W : Type 1
  [cat2 : Category.{0} W]
  F2 : W → W → Type
  U2 : W → Type
  [fl2 : ∀ X Y, FunLike (F2 X Y) (U2 X) (U2 Y)]
  [cc2 : ConcreteCategory W F2]
  [ft2 : HasForget₂ W TopCat.{0}]
  H : Type
  [m : Monoid H]
  [t : TopologicalSpace H]
  p : G →ₜ* H
  a : G
  X : ContAction V H
  L : V ⥤ W
  h : ∀ Y : ContAction V G, ((L.mapAction G).obj Y.obj).IsContinuous
abbrev JFCtAcChQInputOf (C : Type) [Monoid C] [TopologicalSpace C] := JFCtAcChQData C
open Classical in
noncomputable abbrev JFCtAcChQRestrictedOf {C : Type} [Monoid C] [TopologicalSpace C] (S : JFCtAcChQInputOf C) : Prop := letI := S.cat; letI := S.fl; letI := S.cc; letI := S.ft; letI := S.m; letI := S.t; let A := (ContAction.res S.V S.p).obj S.X; A.obj.ρ S.a = S.X.obj.ρ (S.p S.a)
open Classical in
noncomputable abbrev JFCtAcChQMappedOf {C : Type} [Monoid C] [TopologicalSpace C] (S : JFCtAcChQInputOf C) : Prop := letI := S.cat; letI := S.fl; letI := S.cc; letI := S.ft; letI := S.m; letI := S.t; let A := (ContAction.res S.V S.p).obj S.X; letI := S.cat2; letI := S.fl2; letI := S.cc2; letI := S.ft2; ((S.L.mapContAction C S.h).obj A).obj.ρ S.a = S.L.map (S.X.obj.ρ (S.p S.a))
end ContinuousActionChanges
section JoinPseudofunctorCompositors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJnPsCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  F : A ⟶ B
  G : B ⟶ D
abbrev JFJnPsCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJnPsCpQData C
open Classical in
noncomputable abbrev JFJnPsCpQLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnPsCpQInputOf C) : Prop := ((Join.pseudofunctorLeft C).mapComp S.F S.G).hom.toNatTrans = (Join.mapCompLeft C S.F.toFunctor S.G.toFunctor).hom
open Classical in
noncomputable abbrev JFJnPsCpQRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJnPsCpQInputOf C) : Prop := ((Join.pseudofunctorRight C).mapComp S.F S.G).hom.toNatTrans = (Join.mapCompRight C S.F.toFunctor S.G.toFunctor).hom
end JoinPseudofunctorCompositors
section JoinPairComparisons
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJnPrCmQData where
  A : Cat.{0,0}
  B : Cat.{0,0}
  C : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  U : Cat.{0,0}
  F : A ⥤ B
  G : D ⥤ E
  H : B ⥤ C
  K : E ⥤ U
abbrev JFJnPrCmQInputOf := JFJnPrCmQData
open Classical in
noncomputable abbrev JFJnPrCmQForwardOf (S : JFJnPrCmQInputOf) : Prop := let h := Join.mapPairComp S.F S.G S.H S.K; h.hom ≫ h.inv = 𝟙 _
open Classical in
noncomputable abbrev JFJnPrCmQReverseOf (S : JFJnPrCmQInputOf) : Prop := let h := Join.mapPairComp S.F S.G S.H S.K; h.inv ≫ h.hom = 𝟙 _
end JoinPairComparisons
section GrothendieckTransportBases
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGtTrBsQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  X : Grothendieck F
  Y : C
  e : X.base ≅ Y
abbrev JFGtTrBsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGtTrBsQData C
open Classical in
noncomputable abbrev JFGtTrBsQCarriedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGtTrBsQInputOf C) : C := (S.X.transport S.e.hom).base
open Classical in
noncomputable abbrev JFGtTrBsQSourceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGtTrBsQInputOf C) : C := (Arrow.mk (S.X.transportIso S.e).hom).left.base
open Classical in
noncomputable abbrev JFGtTrBsQTargetOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGtTrBsQInputOf C) : C := S.Y
end GrothendieckTransportBases

section
structure JBSLCoordinateFrameOf (K : Type) [Field K] where
  n : ℕ
  b : Module.Basis (Fin n) K (Fin n → K)
  A : Matrix.SpecialLinearGroup (Fin n) K
  g : SpecialLinearGroup K (Fin n → K)
  x : Fin n → K
  f : Module.Dual K (Fin n → K)
  u : Subgroup.center (SpecialLinearGroup K (Fin n → K))
variable {K : Type} [Field K]
noncomputable abbrev JBSLCoordinateFrameValueOf (z : JBSLCoordinateFrameOf K) : K :=
  z.g.dualMap.toLinearEquiv z.f z.x
noncomputable abbrev JBSLCoordinateFrameBaseOf (z : JBSLCoordinateFrameOf K) : K :=
  z.f (z.g.toLinearEquiv z.x)
noncomputable abbrev JBSLCoordinateFrameGeneralOf (z : JBSLCoordinateFrameOf K) : Prop :=
  z.g.toGeneralLinearGroup.val z.x = z.g.toLinearEquiv z.x
noncomputable abbrev JBSLCoordinateFrameInverseOf (z : JBSLCoordinateFrameOf K) : Prop :=
  z.g.toLinearEquiv.symm z.x = (z.g⁻¹).toLinearEquiv z.x
noncomputable abbrev JBSLCoordinateFrameMatrixOf (z : JBSLCoordinateFrameOf K) : Prop :=
  (Matrix.SpecialLinearGroup.toLin_equiv z.b z.A).toLinearEquiv.toLinearMap = Matrix.toLin z.b z.b (z.A : Matrix (Fin z.n) (Fin z.n) K)
noncomputable abbrev JBSLCoordinateFrameTransportOf (z : JBSLCoordinateFrameOf K) : Prop :=
  Matrix.SpecialLinearGroup.toLin_equiv z.b z.A = SpecialLinearGroup.congr_linearEquiv z.b.equivFun.symm (Matrix.SpecialLinearGroup.toLin'_equiv z.A)
noncomputable abbrev JBSLCoordinateFrameStandardOf (z : JBSLCoordinateFrameOf K) : Prop :=
  Matrix.SpecialLinearGroup.toLin'_equiv.symm (Matrix.SpecialLinearGroup.toLin'_equiv z.A) = z.A
noncomputable abbrev JBSLCoordinateFramePolynomialOf (z : JBSLCoordinateFrameOf K) : Prop :=
  SpecialLinearGroup.baseChange (S := Polynomial K) z.g⁻¹ = (SpecialLinearGroup.baseChange (S := Polynomial K) z.g)⁻¹
noncomputable abbrev JBSLCoordinateFrameCentreOf (z : JBSLCoordinateFrameOf K) : Prop :=
  SpecialLinearGroup.centerEquivRootsOfUnity_invFun (SpecialLinearGroup.centerEquivRootsOfUnity z.u) = z.u

end
section
open BoxIntegral BoxIntegral.IntegrationParams Filter
open scoped NNReal
structure JBBoxFilterOf where
  n : ℕ
  I : Box (Fin n)
  π : Prepartition I
  l : IntegrationParams
  m : IntegrationParams
  h : l ≤ m
  c : ℝ≥0
  f : (Fin n → ℝ) → ℝ
  vol : BoxIntegral.BoxAdditiveMap (Fin n) (ℝ →L[ℝ] ℝ) ⊤
  y : ℝ
noncomputable abbrev JBBoxFilterValueOf (z : JBBoxFilterOf) : ℝ :=
  if (equivProd z.l).1 then 1 else 0
noncomputable abbrev JBBoxFilterBaseOf (z : JBBoxFilterOf) : ℝ :=
  if z.l.bRiemann then 1 else 0
noncomputable abbrev JBBoxFilterOrderOf (z : JBBoxFilterOf) : Prop :=
  isoProd z.l ≤ isoProd z.m
noncomputable abbrev JBBoxFilterCoordinatesOf (z : JBBoxFilterOf) : Prop :=
  equivProd.symm (equivProd z.l) = z.l
noncomputable abbrev JBBoxFilterBoundOf (z : JBBoxFilterOf) : Prop :=
  z.l.toFilterDistortion z.I z.c ≤ z.m.toFilterDistortion z.I z.c
noncomputable abbrev JBBoxFilterTotalOf (z : JBBoxFilterOf) : Prop :=
  z.l.toFilter z.I ≤ z.m.toFilter z.I
noncomputable abbrev JBBoxFilterBasisOf (z : JBBoxFilterOf) : Prop :=
  (z.l.toFilterDistortion z.I z.c).HasBasis z.l.RCond fun r ↦ {π | z.l.MemBaseSet z.I z.c r π}
noncomputable abbrev JBBoxFilterUnionOf (z : JBBoxFilterOf) : Prop :=
  (z.l.toFilterDistortioniUnion z.I z.c z.π).HasBasis z.l.RCond fun r ↦ {π | z.l.MemBaseSet z.I z.c r π ∧ π.iUnion = z.π.iUnion}
noncomputable abbrev JBBoxFilterPartitionOf (z : JBBoxFilterOf) : Prop :=
  ∀ᶠ π in z.l.toFilteriUnion z.I ⊤, TaggedPrepartition.IsPartition π
noncomputable abbrev JBBoxFilterIntegralOf (z : JBBoxFilterOf) : Prop :=
  BoxIntegral.HasIntegral z.I z.m z.f z.vol z.y → BoxIntegral.HasIntegral z.I z.l z.f z.vol z.y

end
section
open BoxIntegral
structure JBBoxMeasureOf where
  n : ℕ
  I : Box (Fin (n + 1))
  J : Box (Fin (n + 1))
  sub : J ≤ I
  i : Fin (n + 1)
  π : Prepartition I
  hp : π.IsPartition
  μ : MeasureTheory.Measure (Fin (n + 1) → ℝ)
  [fin : MeasureTheory.IsLocallyFiniteMeasure μ]
  l : IntegrationParams
  f : (Fin (n + 1) → ℝ) → ℝ
  hf : BoxIntegral.Integrable I l f μ.toBoxAdditive.toSMul
  g : ℝ → BoxAdditiveMap (Fin n) ℝ ⊤
noncomputable abbrev JBBoxMeasureValueOf (z : JBBoxMeasureOf) : ℝ :=
  let _ := z.fin
  z.μ.toBoxAdditive z.J
noncomputable abbrev JBBoxMeasureBaseOf (z : JBBoxMeasureOf) : ℝ :=
  z.μ.real z.J
noncomputable abbrev JBBoxMeasureRestrictionOf (z : JBBoxMeasureOf) : Prop :=
  let _ := z.fin
  (z.μ.toBoxAdditive.restrict z.I le_top) z.J = z.μ.real z.J
noncomputable abbrev JBBoxMeasureOperatorOf (z : JBBoxMeasureOf) : Prop :=
  let _ := z.fin
  (z.μ.toBoxAdditive.toSMul z.J (1 : ℝ)) = z.μ.real z.J
noncomputable abbrev JBBoxMeasureMappedOf (z : JBBoxMeasureOf) : Prop :=
  let _ := z.fin
  (z.μ.toBoxAdditive.map (-(AddMonoidHom.id ℝ))) z.J = -z.μ.real z.J
noncomputable abbrev JBBoxMeasureSplitOf (z : JBBoxMeasureOf) : Prop :=
  let _ := z.fin
  (BoxAdditiveMap.ofMapSplitAdd z.μ.toBoxAdditive ⊤ (fun _I h {i x} _ ↦ z.μ.toBoxAdditive.map_split_add h i x)) z.J = z.μ.real z.J
noncomputable abbrev JBBoxMeasureMeasureOf (z : JBBoxMeasureOf) : Prop :=
  let _ := z.fin
  (∑ J ∈ z.π.boxes, z.μ.toBoxAdditive J) = z.μ.toBoxAdditive z.I
noncomputable abbrev JBBoxMeasureIntegralOf (z : JBBoxMeasureOf) : Prop :=
  let _ := z.fin
  (∑ J ∈ z.π.boxes, z.hf.toBoxAdditive J) = z.hf.toBoxAdditive z.I
noncomputable abbrev JBBoxMeasureSubboxOf (z : JBBoxMeasureOf) : Prop :=
  let _ := z.fin
  BoxIntegral.Integrable z.J z.l z.f z.μ.toBoxAdditive.toSMul
noncomputable abbrev JBBoxMeasureFluxOf (z : JBBoxMeasureOf) : Prop :=
  let b := BoxAdditiveMap.upperSubLower z.I z.i (fun x J ↦ z.g x J) (fun x ↦ (z.g x.val).restrict (z.I.face z.i) le_top) (fun _ _ _ ↦ rfl)
  (∑ J ∈ z.π.boxes, b J) = b z.I

end
section
open Matrix
open scoped Matrix
structure JBBlockPivotOf (K : Type) [CommRing K] where
  m : ℕ
  n : ℕ
  A : Matrix (Fin m) (Fin m) K
  B : Matrix (Fin m) (Fin n) K
  C : Matrix (Fin n) (Fin m) K
  D : Matrix (Fin n) (Fin n) K
  r : Equiv.Perm (Fin m)
  c : Equiv.Perm (Fin m)
variable {K : Type} [CommRing K]
noncomputable abbrev JBBlockPivotValueOf (z : JBBlockPivotOf K) : K :=
  (fromBlocks z.A z.B 0 z.D).det
noncomputable abbrev JBBlockPivotBaseOf (z : JBBlockPivotOf K) : K :=
  z.A.det * z.D.det
noncomputable abbrev JBBlockPivotLowerOf (z : JBBlockPivotOf K) : Prop :=
  (fromBlocks z.A 0 z.C z.D).det = z.A.det * z.D.det
noncomputable abbrev JBBlockPivotUpperInvertibleOf (z : JBBlockPivotOf K) : Prop :=
  (Nonempty (Invertible (fromBlocks z.A z.B 0 z.D)) ↔ Nonempty (Invertible z.A × Invertible z.D)) ∧
  Function.Bijective (Matrix.fromBlocksZero₂₁InvertibleEquiv z.A z.B z.D)
noncomputable abbrev JBBlockPivotLowerInvertibleOf (z : JBBlockPivotOf K) : Prop :=
  (Nonempty (Invertible (fromBlocks z.A 0 z.C z.D)) ↔ Nonempty (Invertible z.A × Invertible z.D)) ∧
  Function.Bijective (Matrix.fromBlocksZero₁₂InvertibleEquiv z.A z.C z.D)
noncomputable abbrev JBBlockPivotAOf (z : JBBlockPivotOf K) : Prop :=
  ∀ [_h : Invertible z.A], (Nonempty (Invertible (fromBlocks z.A z.B z.C z.D)) ↔ Nonempty (Invertible (z.D - z.C * ⅟z.A * z.B))) ∧
  Function.Bijective (Matrix.invertibleEquivFromBlocks₁₁Invertible z.A z.B z.C z.D)
noncomputable abbrev JBBlockPivotDOf (z : JBBlockPivotOf K) : Prop :=
  ∀ [_h : Invertible z.D], (Nonempty (Invertible (fromBlocks z.A z.B z.C z.D)) ↔ Nonempty (Invertible (z.A - z.B * ⅟z.D * z.C))) ∧
  Function.Bijective (Matrix.invertibleEquivFromBlocks₂₂Invertible z.A z.B z.C z.D)
noncomputable abbrev JBBlockPivotDetOf (z : JBBlockPivotOf K) : Prop :=
  (Nonempty (Invertible (fromBlocks z.A z.B z.C z.D)) ↔ Nonempty (Invertible (fromBlocks z.A z.B z.C z.D).det)) ∧
  Function.Bijective (Matrix.invertibleEquivDetInvertible (fromBlocks z.A z.B z.C z.D))
noncomputable abbrev JBBlockPivotTransposeOf (z : JBBlockPivotOf K) : Prop :=
  (Nonempty (Invertible (fromBlocks z.A z.B z.C z.D)ᵀ) ↔ Nonempty (Invertible (fromBlocks z.A z.B z.C z.D))) ∧
  Function.Bijective (Matrix.transposeInvertibleEquivInvertible (fromBlocks z.A z.B z.C z.D))
noncomputable abbrev JBBlockPivotReindexOf (z : JBBlockPivotOf K) : Prop :=
  (Nonempty (Invertible (z.A.submatrix z.r z.c)) ↔ Nonempty (Invertible z.A)) ∧
  Function.Bijective (Matrix.submatrixEquivInvertibleEquivInvertible z.A z.r z.c)
noncomputable abbrev JBBlockPivotDiagonalOf (z : JBBlockPivotOf K) : Prop :=
  (Nonempty (Invertible (diagonal z.A.diag)) ↔ Nonempty (Invertible z.A.diag)) ∧
  Function.Bijective (Matrix.diagonalInvertibleEquivInvertible z.A.diag)

end
section
structure JBTransvectionFrameOf (K : Type) [Field K] where
  n : ℕ
  m : ℕ
  t : Matrix.TransvectionStruct (Fin n) K
  e : Equiv.Perm (Fin n)
  b : Module.Basis (Fin n) K (Fin n → K)
  A : Matrix (Fin n) (Fin n) K
  h : Invertible A
variable {K : Type} [Field K]
noncomputable abbrev JBTransvectionFrameValueOf (z : JBTransvectionFrameOf K) : K :=
  (z.t.toSpecialLinearGroup : Matrix (Fin z.n) (Fin z.n) K) z.t.i z.t.j
noncomputable abbrev JBTransvectionFrameBaseOf (z : JBTransvectionFrameOf K) : K :=
  z.t.toMatrix z.t.i z.t.j
noncomputable abbrev JBTransvectionFrameInverseOf (z : JBTransvectionFrameOf K) : Prop :=
  z.t.inv.toMatrix * z.t.toMatrix = 1
noncomputable abbrev JBTransvectionFrameRightOf (z : JBTransvectionFrameOf K) : Prop :=
  z.t.toMatrix * z.t.inv.toMatrix = 1
noncomputable abbrev JBTransvectionFrameExtendOf (z : JBTransvectionFrameOf K) : Prop :=
  (z.t.sumInl (Fin z.m)).toMatrix = Matrix.fromBlocks z.t.toMatrix 0 0 1
noncomputable abbrev JBTransvectionFrameReindexOf (z : JBTransvectionFrameOf K) : Prop :=
  (z.t.reindexEquiv z.e).toMatrix = Matrix.reindexAlgEquiv K _ z.e z.t.toMatrix
noncomputable abbrev JBTransvectionFrameUnderlyingOf (z : JBTransvectionFrameOf K) : Prop :=
  (Matrix.GeneralLinearGroup.mk' z.A (Matrix.invertibleEquivDetInvertible z.A z.h)).val = z.A
noncomputable abbrev JBTransvectionFrameActionOf (z : JBTransvectionFrameOf K) : Prop :=
  (Matrix.GeneralLinearGroup.toLin (Matrix.GeneralLinearGroup.mk' z.A (Matrix.invertibleEquivDetInvertible z.A z.h))).val = Matrix.toLin' z.A
noncomputable abbrev JBTransvectionFrameEquivalenceOf (z : JBTransvectionFrameOf K) : Prop :=
  (Matrix.toLinearEquiv' z.A z.h).toLinearMap = Matrix.toLin' z.A
noncomputable abbrev JBTransvectionFrameBasisOf (z : JBTransvectionFrameOf K) : Prop :=
  (Matrix.GeneralLinearGroup.toLin' z.b).symm (Matrix.GeneralLinearGroup.toLin' z.b (Matrix.GeneralLinearGroup.mk' z.A (Matrix.invertibleEquivDetInvertible z.A z.h))) = (Matrix.GeneralLinearGroup.mk' z.A (Matrix.invertibleEquivDetInvertible z.A z.h))

end
section
open scoped MatrixGroups
open Matrix
structure JBProjectiveLiftOf where
  m : ℕ
  h : Even (m + 1)
  g : GL (Fin (m + 1)) ℝ
  f : GL (Fin (m + 1)) ℝ →* ℝ
  scalars : f.comp (Matrix.GeneralLinearGroup.scalar (Fin (m + 1))) = 1
  t : Matrix.SpecialLinearGroup (Fin (m + 1)) ℂ
noncomputable abbrev JBProjectiveLiftValueOf (z : JBProjectiveLiftOf) : ℝ :=
  Matrix.ProjGenLinGroup.lift z.f z.scalars (Matrix.ProjGenLinGroup.mk z.g)
noncomputable abbrev JBProjectiveLiftBaseOf (z : JBProjectiveLiftOf) : ℝ :=
  z.f z.g
noncomputable abbrev JBProjectiveLiftLiftOf (z : JBProjectiveLiftOf) : Prop :=
  (Matrix.ProjGenLinGroup.lift z.f z.scalars).comp Matrix.ProjGenLinGroup.mk = z.f
noncomputable abbrev JBProjectiveLiftSignOf (z : JBProjectiveLiftOf) : Prop :=
  let _ : Fact (Even (Fintype.card (Fin (z.m + 1)))) := ⟨by simpa using z.h⟩
  (Matrix.ProjGenLinGroup.signDet (Matrix.ProjGenLinGroup.mk z.g) : SignType) = .sign z.g.det.val
noncomputable abbrev JBProjectiveLiftScalarOf (z : JBProjectiveLiftOf) : Prop :=
  Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) (Matrix.ProjGenLinGroup.mk z.g) = Matrix.ProjGenLinGroup.mk (Matrix.GeneralLinearGroup.map (algebraMap ℝ ℂ) z.g)
noncomputable abbrev JBProjectiveLiftSpecialOf (z : JBProjectiveLiftOf) : Prop :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL z.t = Matrix.ProjGenLinGroup.mk (Matrix.SpecialLinearGroup.toGL z.t)
noncomputable abbrev JBProjectiveLiftGeneralOf (z : JBProjectiveLiftOf) : Prop :=
  Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed.symm (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosed (Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) (Matrix.ProjGenLinGroup.mk z.g))) = Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) (Matrix.ProjGenLinGroup.mk z.g)
noncomputable abbrev JBProjectiveLiftExplicitOf (z : JBProjectiveLiftOf) : Prop :=
  Matrix.ProjectiveSpecialLinearGroup.toPGL (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosedOfNonempty (Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) (Matrix.ProjGenLinGroup.mk z.g))) = Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) (Matrix.ProjGenLinGroup.mk z.g)
noncomputable abbrev JBProjectiveLiftInverseOf (z : JBProjectiveLiftOf) : Prop :=
  Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosedOfNonempty (Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) (Matrix.ProjGenLinGroup.mk z.g))⁻¹ = (Matrix.ProjectiveSpecialLinearGroup.isoPSLOfAlgClosedOfNonempty (Matrix.ProjGenLinGroup.map (algebraMap ℝ ℂ) (Matrix.ProjGenLinGroup.mk z.g)))⁻¹

end
section FreeReflexiveArrowImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrRfArQData where
  V : Type
  [r : ReflQuiver.{0} V]
  X : V
  Y : V
  f : X ⟶ Y
abbrev JFFrRfArQInputOf := JFFrRfArQData
open Classical in
noncomputable abbrev JFFrRfArQQuotientOf (S : JFFrRfArQInputOf) : Prop := letI := S.r; Cat.FreeRefl.homMk S.f = (Cat.FreeRefl.quotientFunctor S.V).map S.f.toPath
open Classical in
noncomputable abbrev JFFrRfArQReflexiveOf (S : JFFrRfArQInputOf) : Prop := letI := S.r; Cat.FreeRefl.homMk (𝟙rq S.X) = 𝟙 _
end FreeReflexiveArrowImages
section YonedaElementArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYnElArQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : F.Elements
  Y : F.Elements
  f : X.obj ⟶ Y.obj
  h : F.map f X.val = Y.val
abbrev JFYnElArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYnElArQData C
open Classical in
noncomputable abbrev JFYnElArQBasicOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnElArQInputOf C) : S.Y.obj.unop ⟶ S.X.obj.unop := ((Functor.Elements.toCostructuredArrow S.F).map (Functor.Elements.homMk (x := S.X) (y := S.Y) S.f S.h).op).left
open Classical in
noncomputable abbrev JFYnElArQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnElArQInputOf C) : S.Y.obj.unop ⟶ S.X.obj.unop := ((Functor.Elements.costructuredArrowULiftYonedaEquivalence.{0} S.F).functor.map (Functor.Elements.homMk (x := S.X) (y := S.Y) S.f S.h).op).left
open Classical in
noncomputable abbrev JFYnElArQUnderlyingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYnElArQInputOf C) : S.Y.obj.unop ⟶ S.X.obj.unop := S.f.unop
end YonedaElementArrows
section ReversedChainVertices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRvChVeQData (C : Type) [Leanify.Types.SmallCategory C] where
  n : ℕ
  X : ComposableArrows C n
  i : Fin (n+1)
abbrev JFRvChVeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRvChVeQData C
open Classical in
noncomputable abbrev JFRvChVeQReversedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRvChVeQInputOf C) : C := (((ComposableArrows.opEquivalence C S.n).functor.obj (op S.X)).obj S.i).unop
open Classical in
noncomputable abbrev JFRvChVeQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRvChVeQInputOf C) : C := S.X.obj S.i.rev
end ReversedChainVertices
section LeftExtensionPrecomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfKnPcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  L : A ⥤ D
  F : A ⥤ C
  G : B ⥤ A
  E : Functor.LeftExtension L F
  X : B
abbrev JFLfKnPcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfKnPcQData C
open Classical in
noncomputable abbrev JFLfKnPcQPrecomposedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfKnPcQInputOf C) : S.F.obj (S.G.obj S.X) ⟶ S.E.right.obj (S.L.obj (S.G.obj S.X)) := ((Functor.LeftExtension.precomp S.L S.F S.G).obj S.E).hom.app S.X
open Classical in
noncomputable abbrev JFLfKnPcQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfKnPcQInputOf C) : S.F.obj (S.G.obj S.X) ⟶ S.E.right.obj (S.L.obj (S.G.obj S.X)) := S.E.hom.app (S.G.obj S.X)
end LeftExtensionPrecomposition
section RightExtensionPrecomposition
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtKnPcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  L : A ⥤ D
  F : A ⥤ C
  G : B ⥤ A
  E : Functor.RightExtension L F
  X : B
abbrev JFRtKnPcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRtKnPcQData C
open Classical in
noncomputable abbrev JFRtKnPcQPrecomposedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtKnPcQInputOf C) : S.E.left.obj (S.L.obj (S.G.obj S.X)) ⟶ S.F.obj (S.G.obj S.X) := ((Functor.RightExtension.precomp S.L S.F S.G).obj S.E).hom.app S.X
open Classical in
noncomputable abbrev JFRtKnPcQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtKnPcQInputOf C) : S.E.left.obj (S.L.obj (S.G.obj S.X)) ⟶ S.F.obj (S.G.obj S.X) := S.E.hom.app (S.G.obj S.X)
end RightExtensionPrecomposition
section EquivalentSiteSheafValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqStShVlQCoherentData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  [h : Precoherent A]
  e : A ≌ B
  M : Sheaf (coherentTopology A) C
  X : B
abbrev JFEqStShVlQCoherentOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqStShVlQCoherentData C
open Classical in
noncomputable abbrev JFEqStShVlQCoherentLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqStShVlQCoherentOf C) : C := letI := S.h; ((S.e.sheafCongrPrecoherent C).functor.obj S.M).obj.obj (op S.X)
open Classical in
noncomputable abbrev JFEqStShVlQCoherentGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqStShVlQCoherentOf C) : C := letI := S.h; S.M.obj.obj (op (S.e.inverse.obj S.X))
structure JFEqStShVlQRegularData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  [h : Preregular A]
  e : A ≌ B
  M : Sheaf (regularTopology A) C
  X : B
abbrev JFEqStShVlQRegularOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqStShVlQRegularData C
open Classical in
noncomputable abbrev JFEqStShVlQRegularLiftedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqStShVlQRegularOf C) : C := letI := S.h; ((S.e.sheafCongrPreregular C).functor.obj S.M).obj.obj (op S.X)
open Classical in
noncomputable abbrev JFEqStShVlQRegularGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqStShVlQRegularOf C) : C := letI := S.h; S.M.obj.obj (op (S.e.inverse.obj S.X))
end EquivalentSiteSheafValues
section BinaryFanFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiFnLfQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  W : C
  c : BinaryFan X Y
  h : IsLimit c
  f : W ⟶ X
  g : W ⟶ Y
abbrev JFBiFnLfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiFnLfQData C
open Classical in
noncomputable abbrev JFBiFnLfQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFnLfQInputOf C) : Prop := Limits.BinaryFan.IsLimit.lift S.h S.f S.g ≫ S.c.fst = S.f
open Classical in
noncomputable abbrev JFBiFnLfQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiFnLfQInputOf C) : Prop := Limits.BinaryFan.IsLimit.lift S.h S.f S.g ≫ S.c.snd = S.g
end BinaryFanFactorizations
section BinaryCofanFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCfDsQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  W : C
  c : BinaryCofan X Y
  h : IsColimit c
  f : X ⟶ W
  g : Y ⟶ W
abbrev JFBiCfDsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiCfDsQData C
open Classical in
noncomputable abbrev JFBiCfDsQFirstOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCfDsQInputOf C) : Prop := S.c.inl ≫ Limits.BinaryCofan.IsColimit.desc S.h S.f S.g = S.f
open Classical in
noncomputable abbrev JFBiCfDsQSecondOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCfDsQInputOf C) : Prop := S.c.inr ≫ Limits.BinaryCofan.IsColimit.desc S.h S.f S.g = S.g
end BinaryCofanFactorizations
section GrothendieckTransformationBases
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsGtMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete C) Cat.{0,0}
  G : Pseudofunctor (LocallyDiscrete C) Cat.{0,0}
  t : Pseudofunctor.StrongTrans F G
  X : Pseudofunctor.Grothendieck F
abbrev JFPsGtMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsGtMpQData C
open Classical in
noncomputable abbrev JFPsGtMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsGtMpQInputOf C) : C := ((Pseudofunctor.Grothendieck.map S.t).obj S.X).base
open Classical in
noncomputable abbrev JFPsGtMpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsGtMpQInputOf C) : C := S.X.base
end GrothendieckTransformationBases
section CoGrothendieckTransformationBases
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoGtMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  G : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
  t : Pseudofunctor.StrongTrans F G
  X : Pseudofunctor.CoGrothendieck F
abbrev JFCoGtMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoGtMpQData C
open Classical in
noncomputable abbrev JFCoGtMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGtMpQInputOf C) : C := ((Pseudofunctor.CoGrothendieck.map S.t).obj S.X).base
open Classical in
noncomputable abbrev JFCoGtMpQOriginalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoGtMpQInputOf C) : C := S.X.base
end CoGrothendieckTransformationBases
section SheafLocalEquality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShLcEqQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  F : Sheaf J (Type 0)
  G : Sheaf J (Type 0)
  f : F ⟶ G
  X : Cᵒᵖ
  x : F.obj.obj X
  y : F.obj.obj X
  w : f.hom.app X x = f.hom.app X y
abbrev JFShLcEqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShLcEqQData C
open Classical in
noncomputable abbrev JFShLcEqQLocalOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLcEqQInputOf C) : Prop := Sheaf.IsLocallyInjective S.f
open Classical in
noncomputable abbrev JFShLcEqQSieveOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLcEqQInputOf C) : Prop := Presheaf.equalizerSieve (F := S.F.obj) (X := S.X) S.x S.y ∈ S.J S.X.unop
open Classical in
noncomputable abbrev JFShLcEqQEqualOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShLcEqQInputOf C) : Prop := S.x = S.y
end SheafLocalEquality
section SkyscraperSheafComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSkShCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasProducts.{0} C]
  D : Cat.{0,0}
  J : GrothendieckTopology D
  p : GrothendieckTopology.Point.{0} J
  X : D
  A : C
  B : C
  f : A ⟶ B
abbrev JFSkShCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSkShCpQData C
open Classical in
noncomputable abbrev JFSkShCpQSheafOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkShCpQInputOf C) : letI := S.h; (S.p.skyscraperPresheaf S.A).obj (op S.X) ⟶ (S.p.skyscraperPresheaf S.B).obj (op S.X) := letI := S.h; (S.p.skyscraperSheafFunctor.map S.f).hom.app (op S.X)
open Classical in
noncomputable abbrev JFSkShCpQPresheafOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSkShCpQInputOf C) : letI := S.h; (S.p.skyscraperPresheaf S.A).obj (op S.X) ⟶ (S.p.skyscraperPresheaf S.B).obj (op S.X) := letI := S.h; (S.p.skyscraperPresheafFunctor.map S.f).app (op S.X)
end SkyscraperSheafComponents
section HorizontalSquarePaths
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHzSqPaQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  T : A ⥤ B
  L : A ⥤ D
  R : B ⥤ E
  M : D ⥤ E
  N : B ⥤ H
  U : H ⥤ C
  V : E ⥤ C
  a : TwoSquare T L R M
  b : TwoSquare N R U V
  X : A
abbrev JFHzSqPaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHzSqPaQData C
open Classical in
noncomputable abbrev JFHzSqPaQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHzSqPaQInputOf C) : S.U.obj (S.N.obj (S.T.obj S.X)) ⟶ S.V.obj (S.M.obj (S.L.obj S.X)) := (S.a.hComp S.b).natTrans.app S.X
open Classical in
noncomputable abbrev JFHzSqPaQPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHzSqPaQInputOf C) : S.U.obj (S.N.obj (S.T.obj S.X)) ⟶ S.V.obj (S.M.obj (S.L.obj S.X)) := S.b.natTrans.app (S.T.obj S.X) ≫ S.V.map (S.a.natTrans.app S.X)
end HorizontalSquarePaths
section VerticalSquarePaths
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVtSqPaQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  E : Cat.{0,0}
  H : Cat.{0,0}
  T : A ⥤ B
  L : A ⥤ D
  R : B ⥤ E
  M : D ⥤ E
  N : D ⥤ H
  U : H ⥤ C
  V : E ⥤ C
  a : TwoSquare T L R M
  b : TwoSquare M N V U
  X : A
abbrev JFVtSqPaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFVtSqPaQData C
open Classical in
noncomputable abbrev JFVtSqPaQCompositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVtSqPaQInputOf C) : S.V.obj (S.R.obj (S.T.obj S.X)) ⟶ S.U.obj (S.N.obj (S.L.obj S.X)) := (S.a.vComp S.b).natTrans.app S.X
open Classical in
noncomputable abbrev JFVtSqPaQPathOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVtSqPaQInputOf C) : S.V.obj (S.R.obj (S.T.obj S.X)) ⟶ S.U.obj (S.N.obj (S.L.obj S.X)) := S.V.map (S.a.natTrans.app S.X) ≫ S.b.natTrans.app (S.L.obj S.X)
end VerticalSquarePaths
section UnderCommaProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSdCmInQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  F : C ⥤ E
  G : D ⥤ E
  X : C
  Y : Comma (Under.forget X ⋙ F) G
abbrev JFSdCmInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSdCmInQData C
open Classical in
noncomputable abbrev JFSdCmInQProjectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSdCmInQInputOf C) : S.X ⟶ S.Y.left.right := ((StructuredArrow.ofCommaSndEquivalenceInverse S.F S.G S.X).obj S.Y).hom
open Classical in
noncomputable abbrev JFSdCmInQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSdCmInQInputOf C) : S.X ⟶ S.Y.left.right := S.Y.left.hom
end UnderCommaProjections
section OverCommaProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCdCmInQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  E : Cat.{0,0}
  F : C ⥤ E
  G : D ⥤ E
  X : C
  Y : Comma (Over.forget X ⋙ F) G
abbrev JFCdCmInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCdCmInQData C
open Classical in
noncomputable abbrev JFCdCmInQProjectedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCdCmInQInputOf C) : S.Y.left.left ⟶ S.X := ((CostructuredArrow.ofCommaFstEquivalenceInverse S.F S.G S.X).obj S.Y).hom
open Classical in
noncomputable abbrev JFCdCmInQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCdCmInQInputOf C) : S.Y.left.left ⟶ S.X := S.Y.left.hom
end OverCommaProjections
section SliceImageArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSlImArQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasImages C]
  X : C
  A : Over X
abbrev JFSlImArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSlImArQData C
open Classical in
noncomputable abbrev JFSlImArQSliceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlImArQInputOf C) : letI := S.h; Limits.image S.A.hom ⟶ S.X := letI := S.h; (MonoOver.image.obj S.A).arrow
open Classical in
noncomputable abbrev JFSlImArQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlImArQInputOf C) : letI := S.h; Limits.image S.A.hom ⟶ S.X := letI := S.h; (MonoOver.imageMonoOver S.A.hom).arrow
end SliceImageArrows
section MatrixLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMtLfVlQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] where
  [h : HasFiniteBiproducts C]
  D : Cat.{0,0}
  [a : Preadditive D]
  F : D ⥤ C
  [b : F.Additive]
  M : Mat_ D
abbrev JFMtLfVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] := JFMtLfVlQData C
open Classical in
noncomputable abbrev JFMtLfVlQLiftedOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFMtLfVlQInputOf C) : C := letI := S.h; letI := S.a; letI := S.b; (Mat_.lift S.F).obj S.M
open Classical in
noncomputable abbrev JFMtLfVlQSumOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] (S : JFMtLfVlQInputOf C) : C := letI := S.h; letI := S.a; biproduct (fun i => S.F.obj (S.M.X i))
end MatrixLiftValues
section LaxMonoidalSourceValues
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFLxMoSrQMonImageOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQMonOf C) : C := (CategoryTheory.Mon.EquivLaxMonoidalFunctorPUnit.monToLaxMonoidalObj.{0,0,0} S.left).obj ⟨PUnit.unit⟩
open Classical in
noncomputable abbrev JFLxMoSrQMonSourceOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQMonOf C) : C := S.left.X
open Classical in
noncomputable abbrev JFLxMoSrQAddMonImageOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQAddMonOf C) : C := (CategoryTheory.AddMon.EquivLaxMonoidalFunctorPUnit.addMonToLaxMonoidalObj.{0,0,0} S.left).obj ⟨PUnit.unit⟩
open Classical in
noncomputable abbrev JFLxMoSrQAddMonSourceOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFLxMoArQAddMonOf C) : C := S.left.X
end LaxMonoidalSourceValues
section BundledMonoidArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBuMoArQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  M : CategoryTheory.Mon C
  N : CategoryTheory.Mon C
  f : M.X ⟶ N.X
  [h : IsMonHom f]
abbrev JFBuMoArQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFBuMoArQData C
open Classical in
noncomputable abbrev JFBuMoArQBundledOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFBuMoArQInputOf C) : S.M.X ⟶ S.N.X := letI := S.h; (Mon.Hom.mk' (M := S.M) (N := S.N) S.f (IsMonHom.one_hom S.f) (IsMonHom.mul_hom S.f)).hom
open Classical in
noncomputable abbrev JFBuMoArQGivenOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFBuMoArQInputOf C) : S.M.X ⟶ S.N.X := S.f
end BundledMonoidArrows
section AlgebraCoalgebraArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAlCoMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ C
  G : C ⥤ C
  a : F ⊣ G
  X : Endofunctor.Algebra F
  Y : Endofunctor.Algebra F
  f : X ⟶ Y
abbrev JFAlCoMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAlCoMpQData C
open Classical in
noncomputable abbrev JFAlCoMpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlCoMpQInputOf C) : S.X.a ⟶ S.Y.a := ((Endofunctor.Adjunction.algebraCoalgebraEquiv S.a).functor.map S.f).f
open Classical in
noncomputable abbrev JFAlCoMpQGivenOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAlCoMpQInputOf C) : S.X.a ⟶ S.Y.a := S.f.f
end AlgebraCoalgebraArrows
section SpectralBoundaryComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpBnCpQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  I : Cat.{0,0}
  F : Triangulated.SpectralObject C I
  X : ComposableArrows I 2
abbrev JFSpBnCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFSpBnCpQData C
open Classical in
noncomputable abbrev JFSpBnCpQThirdOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpBnCpQInputOf C) : (S.F.ω₂.obj S.X).obj₃ ⟶ (shiftFunctor C (1 : ℤ)).obj (S.F.ω₂.obj S.X).obj₁ := (S.F.ω₂.obj S.X).mor₃
open Classical in
noncomputable abbrev JFSpBnCpQBoundaryOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFSpBnCpQInputOf C) : (S.F.ω₂.obj S.X).obj₃ ⟶ (shiftFunctor C (1 : ℤ)).obj (S.F.ω₂.obj S.X).obj₁ := S.F.δ'.app S.X
end SpectralBoundaryComponents

section
structure JBSpinePairingOf where
  X : SSet.{0}
  A : X.Subcomplex
  c : A.PairingCore
  s : c.ι
  t : c.ι
  w : A.N → ℝ
noncomputable abbrev JBSpinePairingValueOf (z : JBSpinePairingOf) : ℝ :=
  z.w (z.c.type₁ z.s)
noncomputable abbrev JBSpinePairingBaseOf (z : JBSpinePairingOf) : ℝ :=
  z.w (z.c.pairing.p (z.c.equivII z.s)).val
noncomputable abbrev JBSpinePairingUpperOf (z : JBSpinePairingOf) : Prop :=
  Function.Injective z.c.type₁
noncomputable abbrev JBSpinePairingLowerOf (z : JBSpinePairingOf) : Prop :=
  Function.Injective z.c.type₂
noncomputable abbrev JBSpinePairingSeparateOf (z : JBSpinePairingOf) : Prop :=
  z.c.type₁ z.s ≠ z.c.type₂ z.t
noncomputable abbrev JBSpinePairingCoverOf (z : JBSpinePairingOf) : Prop :=
  ∀ x : z.A.N, x ∈ z.c.I ∨ x ∈ z.c.II
noncomputable abbrev JBSpinePairingReverseOf (z : JBSpinePairingOf) : Prop :=
  z.c.pairing.p.symm (z.c.equivI z.s) = z.c.equivII z.s
noncomputable abbrev JBSpinePairingAncestryOf (z : JBSpinePairingOf) : Prop :=
  z.c.AncestralRel z.s z.t ↔ z.c.pairing.AncestralRel (z.c.equivII z.s) (z.c.equivII z.t)
noncomputable abbrev JBSpinePairingProperOf (z : JBSpinePairingOf) : Prop :=
  z.c.pairing.IsProper ↔ z.c.IsProper
noncomputable abbrev JBSpinePairingRegularOf (z : JBSpinePairingOf) : Prop :=
  z.c.pairing.IsRegular ↔ z.c.IsRegular
noncomputable abbrev JBSpinePairingInnerOf (z : JBSpinePairingOf) : Prop :=
  z.c.IsInner → z.c.index z.s ≠ 0 ∧ z.c.index z.s ≠ Fin.last _
noncomputable abbrev JBSpinePairingDimensionOf (z : JBSpinePairingOf) : Prop :=
  ∀ [_h : z.c.pairing.IsProper], z.c.pairing.pairingCore.dim (z.c.equivII z.s) = (z.c.type₂ z.s).dim

end
section
open SSet SSet.prodStdSimplex SSet.prodStdSimplex.pairingCore
open scoped Simplicial
structure JBProductHornOf where
  m : ℕ
  k : Fin (m + 1)
  n : ℕ
  s : SSet.prodStdSimplex.pairingCore.Type₁.{0} k n
  w : ℕ → ℝ
noncomputable abbrev JBProductHornValueOf (z : JBProductHornOf) : ℝ :=
  z.w (SSet.prodStdSimplex.pairingCore.min z.s.δ rfl).val
noncomputable abbrev JBProductHornBaseOf (z : JBProductHornOf) : ℝ :=
  z.w z.s.index.val
noncomputable abbrev JBProductHornIndexOf (z : JBProductHornOf) : Prop :=
  SSet.prodStdSimplex.pairingCore.min z.s.x z.s.hd = z.s.index.succ
noncomputable abbrev JBProductHornRecoverOf (z : JBProductHornOf) : Prop :=
  z.s.isIndex.type₁ = z.s
noncomputable abbrev JBProductHornLowerOf (z : JBProductHornOf) : Prop :=
  IsType₂ z.s.δ
noncomputable abbrev JBProductHornInsertionOf (z : JBProductHornOf) : Prop :=
  z.s.isType₂_δ.type₁ rfl = z.s
noncomputable abbrev JBProductHornPathOf (z : JBProductHornOf) : Prop :=
  StrictMono (SSet.prodStdSimplex.pairingCore.IsType₂.φ z.s.δ rfl)
noncomputable abbrev JBProductHornCoordinateOf (z : JBProductHornOf) : Prop :=
  (SSet.prodStdSimplex.pairingCore.IsType₂.φ z.s.δ rfl (SSet.prodStdSimplex.pairingCore.min z.s.δ rfl).succ).2 = (SSet.prodStdSimplex.pairingCore.IsType₂.φ z.s.δ rfl (SSet.prodStdSimplex.pairingCore.min z.s.δ rfl).castSucc).2
noncomputable abbrev JBProductHornUpperOf (z : JBProductHornOf) : Prop :=
  (SSet.prodStdSimplex.pairingCore z.k z.n).type₁ z.s = z.s.x
noncomputable abbrev JBProductHornRankOf (z : JBProductHornOf) : Prop :=
  (SSet.prodStdSimplex.weakRankFunction z.k z.n).rank z.s = (SSet.prodStdSimplex.pairingCore.finset z.s.x rfl).card
noncomputable abbrev JBProductHornCanonicalOf (z : JBProductHornOf) : Prop :=
  SSet.prodStdSimplex.pairing.{0} z.k.castSucc z.n = (SSet.prodStdSimplex.pairingCore z.k z.n).pairing

end
section
open TopologicalSpace TopCat Opposite CategoryTheory CategoryTheory.Limits
open TopCat.Presheaf.SheafCondition
structure JBOpenOverlapOf (C : Type) [SmallCategory C] where
  X : TopCat.{0}
  I : Type
  U : I → Opens X
  a : I
  b : I
  w : Opens X → ℝ
  F : X.Sheaf C
  t : PullbackCone (F.1.map (homOfLE inf_le_left : U a ⊓ U b ⟶ _).op)
      (F.1.map (homOfLE inf_le_right).op)
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBOpenOverlapValueOf (z : JBOpenOverlapOf C) : ℝ :=
  z.w (((pairwiseToOpensLeCover z.U).obj (CategoryTheory.Pairwise.pair z.a z.b)).obj)
noncomputable abbrev JBOpenOverlapBaseOf (z : JBOpenOverlapOf C) : ℝ :=
  z.w ((z.U z.a) ⊓ (z.U z.b))
noncomputable abbrev JBOpenOverlapArrowOf (z : JBOpenOverlapOf C) : Prop :=
  (pairwiseToOpensLeCoverMap z.U (CategoryTheory.Pairwise.Hom.left z.a z.b)).hom = (homOfLE inf_le_left : (z.U z.a) ⊓ (z.U z.b) ⟶ (z.U z.a))
noncomputable abbrev JBOpenOverlapDiagramOf (z : JBOpenOverlapOf C) : Prop :=
  (pairwiseDiagramIso z.U).hom.app (CategoryTheory.Pairwise.pair z.a z.b) = 𝟙 _
noncomputable abbrev JBOpenOverlapConeOf (z : JBOpenOverlapOf C) : Prop :=
  (pairwiseCoconeIso z.U).hom.hom = 𝟙 _
noncomputable abbrev JBOpenOverlapComparisonOf (z : JBOpenOverlapOf C) : Prop :=
  Function.Bijective (TopCat.Presheaf.isLimitOpensLeCoverEquivPairwise z.F.1 z.U)
noncomputable abbrev JBOpenOverlapPairwiseOf (z : JBOpenOverlapOf C) : Prop :=
  TopCat.Presheaf.IsSheafPairwiseIntersections z.F.1
noncomputable abbrev JBOpenOverlapPreservingOf (z : JBOpenOverlapOf C) : Prop :=
  TopCat.Presheaf.IsSheafPreservesLimitPairwiseIntersections z.F.1
noncomputable abbrev JBOpenOverlapFirstOf (z : JBOpenOverlapOf C) : Prop :=
  TopCat.Sheaf.interUnionPullbackConeLift z.F (z.U z.a) (z.U z.b) z.t ≫ (TopCat.Sheaf.interUnionPullbackCone z.F (z.U z.a) (z.U z.b)).fst = z.t.fst
noncomputable abbrev JBOpenOverlapSecondOf (z : JBOpenOverlapOf C) : Prop :=
  TopCat.Sheaf.interUnionPullbackConeLift z.F (z.U z.a) (z.U z.b) z.t ≫ (TopCat.Sheaf.interUnionPullbackCone z.F (z.U z.a) (z.U z.b)).snd = z.t.snd
noncomputable abbrev JBOpenOverlapIntegralOf (z : JBOpenOverlapOf C) : Prop :=
  (TopCat.Sheaf.isLimitPullbackCone z.F (z.U z.a) (z.U z.b)).lift (TopCat.Sheaf.interUnionPullbackCone z.F (z.U z.a) (z.U z.b)) = 𝟙 _
noncomputable abbrev JBOpenOverlapProductOf (z : JBOpenOverlapOf C) : Prop :=
  ∀ h : (z.U z.a) ⊓ (z.U z.b) = ⊥, (TopCat.Sheaf.isProductOfDisjoint z.F (z.U z.a) (z.U z.b) h).lift (BinaryFan.mk (z.F.1.map (homOfLE le_sup_left : _ ⟶ (z.U z.a) ⊔ (z.U z.b)).op) (z.F.1.map (homOfLE le_sup_right : _ ⟶ (z.U z.a) ⊔ (z.U z.b)).op)) = 𝟙 _

end
section
open TopologicalSpace TopCat Opposite CategoryTheory CategoryTheory.Limits
open TopCat.Presheaf TopCat.Presheaf.SheafCondition
structure JBSubordinateSieveOf (C : Type) [SmallCategory C] where
  X : TopCat.{0}
  I : Type
  U : I → Opens X
  V : OpensLeCover U
  w : Opens X → ℝ
  R : Presieve (iSup U)
  hR : Sieve.generate R ∈ Opens.grothendieckTopology X (iSup U)
  F : TopCat.Presheaf C X
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBSubordinateSieveValueOf (z : JBSubordinateSieveOf C) : ℝ :=
  z.w (opensLeCoverCocone z.U).pt
noncomputable abbrev JBSubordinateSieveBaseOf (z : JBSubordinateSieveOf C) : ℝ :=
  z.w (iSup z.U)
noncomputable abbrev JBSubordinateSieveChosenOf (z : JBSubordinateSieveOf C) : Prop :=
  z.V.obj ≤ z.U z.V.index
noncomputable abbrev JBSubordinateSieveConeOf (z : JBSubordinateSieveOf C) : Prop :=
  (opensLeCoverCocone z.U).ι.app z.V = z.V.homToIndex ≫ Opens.leSupr z.U z.V.index
noncomputable abbrev JBSubordinateSieveReturnOf (z : JBSubordinateSieveOf C) : Prop :=
  ((generateEquivalenceOpensLe z.U rfl).functor.obj ((generateEquivalenceOpensLe z.U rfl).inverse.obj z.V)).obj = z.V.obj
noncomputable abbrev JBSubordinateSieveInverseOf (z : JBSubordinateSieveOf C) : Prop :=
  (generateEquivalenceOpensLe z.U rfl).inverse = generateEquivalenceOpensLe_inverse' z.U rfl
noncomputable abbrev JBSubordinateSieveForwardOf (z : JBSubordinateSieveOf C) : Prop :=
  (generateEquivalenceOpensLe z.U rfl).functor = generateEquivalenceOpensLe_functor' z.U
noncomputable abbrev JBSubordinateSieveComparisonOf (z : JBSubordinateSieveOf C) : Prop :=
  (whiskerIsoMapGenerateCocone z.F z.U rfl).hom.hom = 𝟙 _
noncomputable abbrev JBSubordinateSieveLimitOf (z : JBSubordinateSieveOf C) : Prop :=
  Function.Bijective (isLimitOpensLeEquivGenerate₁ z.F z.U rfl)
noncomputable abbrev JBSubordinateSievePresieveOf (z : JBSubordinateSieveOf C) : Prop :=
  Function.Bijective (isLimitOpensLeEquivGenerate₂ z.F z.R z.hR)
noncomputable abbrev JBSubordinateSieveSheafOf (z : JBSubordinateSieveOf C) : Prop :=
  z.F.IsSheaf ↔ z.F.IsSheafOpensLeCover

end
section
open _root_.Topology
structure JBOrderTopologyPairOf (E : Type) [Preorder E] where
  x : E
  y : E
  f : E →o E
variable {E : Type} [Preorder E]
noncomputable abbrev JBOrderTopologyPairValueOf (z : JBOrderTopologyPairOf E) : E :=
  WithUpperSet.ofUpperSetOrderIso (WithUpperSet.map z.f (WithUpperSet.toUpperSetOrderIso z.x))
noncomputable abbrev JBOrderTopologyPairBaseOf (z : JBOrderTopologyPairOf E) : E :=
  WithLowerSet.ofLowerSetOrderIso (WithLowerSet.map z.f (WithLowerSet.toLowerSetOrderIso z.x))
noncomputable abbrev JBOrderTopologyPairUpperOf (z : JBOrderTopologyPairOf E) : Prop :=
  WithUpperSet.map z.f (WithUpperSet.toUpperSetOrderIso z.x) = WithUpperSet.toUpperSetOrderIso (z.f z.x)
noncomputable abbrev JBOrderTopologyPairLowerOf (z : JBOrderTopologyPairOf E) : Prop :=
  WithLowerSet.map z.f (WithLowerSet.toLowerSetOrderIso z.x) = WithLowerSet.toLowerSetOrderIso (z.f z.x)
noncomputable abbrev JBOrderTopologyPairOrderOf (z : JBOrderTopologyPairOf E) : Prop :=
  (WithUpperSet.toUpperSetOrderIso z.x) ≤ (WithUpperSet.toUpperSetOrderIso z.y) ↔ z.x ≤ z.y
noncomputable abbrev JBOrderTopologyPairReverseOf (z : JBOrderTopologyPairOf E) : Prop :=
  (WithLowerSet.toLowerSetOrderIso z.x) ≤ (WithLowerSet.toLowerSetOrderIso z.y) ↔ z.x ≤ z.y
noncomputable abbrev JBOrderTopologyPairUpperPointOf (z : JBOrderTopologyPairOf E) : Prop :=
  let _ : TopologicalSpace E := _root_.Topology.upperSet E
  _root_.Topology.IsUpperSet.WithUpperSetHomeomorph (α := E) (WithUpperSet.toUpperSetOrderIso z.x) = z.x
noncomputable abbrev JBOrderTopologyPairLowerPointOf (z : JBOrderTopologyPairOf E) : Prop :=
  let _ : TopologicalSpace E := _root_.Topology.lowerSet E
  _root_.Topology.IsLowerSet.WithLowerSetHomeomorph (α := E) (WithLowerSet.toLowerSetOrderIso z.x) = z.x
noncomputable abbrev JBOrderTopologyPairDualOf (z : JBOrderTopologyPairOf E) : Prop :=
  WithUpperSet.toDualHomeomorph (WithUpperSet.toUpperSetOrderIso z.x) = WithLowerSet.toLowerSetOrderIso (OrderDual.toDual z.x)

end
section
structure JBCoreTransitionOf where
  B : Type
  F : Type
  [hb : TopologicalSpace B]
  [hf : TopologicalSpace F]
  I : Type
  Z : FiberBundleCore I B F
  i : I
  j : I
  p : Z.TotalSpace
  w : B → ℝ
noncomputable abbrev JBCoreTransitionValueOf (z : JBCoreTransitionOf) : ℝ :=
  let _ := z.hb
  let _ := z.hf
  z.w (z.Z.proj z.p)
noncomputable abbrev JBCoreTransitionBaseOf (z : JBCoreTransitionOf) : ℝ :=
  let _ := z.hb
  let _ := z.hf
  z.w (((z.Z.localTrivAt z.p.1) z.p).1)
noncomputable abbrev JBCoreTransitionCoordinateOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  (z.Z.localTrivAt z.p.1) z.p = (z.p.1,z.p.2)
noncomputable abbrev JBCoreTransitionBaseSetOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  z.Z.baseSet z.i = (z.Z.localTriv z.i).baseSet
noncomputable abbrev JBCoreTransitionSourceOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  z.p ∈ (z.Z.localTrivAsPartialEquiv z.i).source ↔ z.p.1 ∈ z.Z.baseSet z.i
noncomputable abbrev JBCoreTransitionTransitionOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  (z.p.1,z.p.2) ∈ (z.Z.trivChange z.i z.j).source ↔ z.p.1 ∈ z.Z.baseSet z.i ∩ z.Z.baseSet z.j
noncomputable abbrev JBCoreTransitionChangeOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  (z.Z.localTrivAsPartialEquiv z.i).symm.trans (z.Z.localTrivAsPartialEquiv z.j) ≈ (z.Z.trivChange z.i z.j).toPartialEquiv
noncomputable abbrev JBCoreTransitionPreferredOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  (FiberBundle.trivializationAt z.F z.Z.Fiber z.p.1) = z.Z.localTrivAt z.p.1
noncomputable abbrev JBCoreTransitionMembershipOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  z.p.1 ∈ (FiberBundle.trivializationAt z.F z.Z.Fiber z.p.1).baseSet
noncomputable abbrev JBCoreTransitionAtlasOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  (FiberBundle.trivializationAt z.F z.Z.Fiber z.p.1) ∈ FiberBundle.trivializationAtlas z.F z.Z.Fiber
noncomputable abbrev JBCoreTransitionRegistrationOf (z : JBCoreTransitionOf) : Prop :=
  let _ := z.hb
  let _ := z.hf
  MemTrivializationAtlas (FiberBundle.trivializationAt z.F z.Z.Fiber z.p.1)

end
section
structure JBValuationCarrierOf where
  K : Type
  [k : Field K]
  [ch : CharZero K]
  Γ : Type
  [g : LinearOrderedCommGroupWithZero Γ]
  v : Valuation K Γ
  w : Valuation K Γ
  h : v.IsEquiv w
  e : K ≃+* K
  x : K
  u : K → ℝ
noncomputable abbrev JBValuationCarrierValueOf (z : JBValuationCarrierOf) : ℝ :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  z.u (WithVal.linearEquiv ℚ z.v (WithVal.toVal z.v z.x))
noncomputable abbrev JBValuationCarrierBaseOf (z : JBValuationCarrierOf) : ℝ :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  z.u (WithVal.algEquiv ℚ z.v (WithVal.toVal z.v z.x))
noncomputable abbrev JBValuationCarrierEvaluationOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  WithVal.valuation z.v (WithVal.toVal z.v z.x) = z.v z.x
noncomputable abbrev JBValuationCarrierGroupOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  WithVal.valueGroupOrderIso₀ z.v ((WithVal.valuation z.v).restrict (WithVal.toVal z.v z.x)) = z.v.restrict z.x
noncomputable abbrev JBValuationCarrierCongruenceOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  WithVal.congr z.v z.w z.e (WithVal.toVal z.v z.x) = WithVal.toVal z.w (z.e z.x)
noncomputable abbrev JBValuationCarrierRingMapOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  WithVal.map z.v z.w z.e.toRingHom (WithVal.toVal z.v z.x) = WithVal.congr z.v z.w z.e (WithVal.toVal z.v z.x)
noncomputable abbrev JBValuationCarrierOrderOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  z.h.orderRingIso (WithVal.toVal z.v z.x) = WithVal.toVal z.w z.x
noncomputable abbrev JBValuationCarrierUniformOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  z.h.uniformEquiv (WithVal.toVal z.v z.x) = z.h.orderRingIso (WithVal.toVal z.v z.x)
noncomputable abbrev JBValuationCarrierForgetOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  let _ := Valued.mk' z.w
  WithVal.uniformEquiv (w := z.w) rfl z.h (WithVal.toVal z.v z.x) = z.x
noncomputable abbrev JBValuationCarrierIntegersOf (z : JBValuationCarrierOf) : Prop :=
  let _ := z.k
  let _ := z.ch
  let _ := z.g
  (Rat.ringOfIntegersWithValEquiv (z.v.comap (algebraMap ℚ z.K))) 1 = 1

end
section
open CategoryTheory
structure JBCompactAlgebraOf where
  X : Compactum.{0}
  x : X
  u : Ultrafilter X
  v : Ultrafilter (Ultrafilter X)
  f : X ⟶ X
  w : X → ℝ
noncomputable abbrev JBCompactAlgebraValueOf (z : JBCompactAlgebraOf) : ℝ :=
  z.w (z.X.str (z.X.incl z.x))
noncomputable abbrev JBCompactAlgebraBaseOf (z : JBCompactAlgebraOf) : ℝ :=
  z.w z.x
noncomputable abbrev JBCompactAlgebraAlgebraOf (z : JBCompactAlgebraOf) : Prop :=
  z.X.str (z.X.join z.v) = z.X.str (Ultrafilter.map z.X.str z.v)
noncomputable abbrev JBCompactAlgebraLimitOf (z : JBCompactAlgebraOf) : Prop :=
  z.u.lim = z.X.str z.u
noncomputable abbrev JBCompactAlgebraMapOf (z : JBCompactAlgebraOf) : Prop :=
  z.f (z.X.str z.u) = z.X.str (Ultrafilter.map z.f z.u)
noncomputable abbrev JBCompactAlgebraReconstructionOf (z : JBCompactAlgebraOf) : Prop :=
  (Compactum.ofTopologicalSpace z.X).str z.u = z.X.str z.u
noncomputable abbrev JBCompactAlgebraHomOf (z : JBCompactAlgebraOf) : Prop :=
  (Compactum.homOfContinuous (X := z.X) (Y := z.X) z.f (Compactum.continuous_of_hom z.f)) z.x = z.f z.x
noncomputable abbrev JBCompactAlgebraTopOf (z : JBCompactAlgebraOf) : Prop :=
  (compactumToCompHaus.map z.f) z.x = z.f z.x
noncomputable abbrev JBCompactAlgebraForgottenOf (z : JBCompactAlgebraOf) : Prop :=
  (compactumToCompHausCompForget.hom.app z.X) z.x = z.x
noncomputable abbrev JBCompactAlgebraFreeOf (z : JBCompactAlgebraOf) : Prop :=
  Compactum.forget.obj (Compactum.free.obj (Compactum.forget.obj z.X)) = Ultrafilter z.X
noncomputable abbrev JBCompactAlgebraUnitOf (z : JBCompactAlgebraOf) : Prop :=
  Compactum.adj.unit.app (Compactum.forget.obj z.X) z.x = z.X.incl z.x

end
section ExtendedTruncationBoundaries
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExTrBdQData (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] where
  t : Triangulated.TStructure C
  i : EInt
  X : C
abbrev JFExTrBdQInputOf (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] := JFExTrBdQData C
open Classical in
noncomputable abbrev JFExTrBdQThirdOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFExTrBdQInputOf C) : ((S.t.eTriangleLTGE.obj S.i).obj S.X).obj₃ ⟶ (shiftFunctor C (1 : ℤ)).obj ((S.t.eTriangleLTGE.obj S.i).obj S.X).obj₁ := ((S.t.eTriangleLTGE.obj S.i).obj S.X).mor₃
open Classical in
noncomputable abbrev JFExTrBdQBoundaryOf {C : Type} [Leanify.Types.SmallCategory C] [Preadditive C] [HasZeroObject C] [Leanify.Types.PretriangulatedCat C] (S : JFExTrBdQInputOf C) : ((S.t.eTriangleLTGE.obj S.i).obj S.X).obj₃ ⟶ (shiftFunctor C (1 : ℤ)).obj ((S.t.eTriangleLTGE.obj S.i).obj S.X).obj₁ := (S.t.eTruncGEδLT.app S.i).app S.X
end ExtendedTruncationBoundaries
section RefinedSieveInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfSiInQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  T : ∀ i : V.Arrow, J.Cover i.Y
abbrev JFRfSiInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfSiInQData C
open Classical in
noncomputable abbrev JFRfSiInQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfSiInQInputOf C) : Prop := S.V.bind S.T ≤ S.V
end RefinedSieveInclusions
section PullbackOverlapSieves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyPlSvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  V : PreOneHypercover.{0} X
  i : V.I₀
  j : V.I₀
  [h : HasPullback (V.f i) (V.f j)]
abbrev JFHyPlSvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyPlSvQData C
open Classical in
noncomputable abbrev JFHyPlSvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyPlSvQInputOf C) : Prop := letI := S.h; S.V.sieve₁' S.i S.j = S.V.sieve₁ (pullback.fst (S.V.f S.i) (S.V.f S.j)) (pullback.snd (S.V.f S.i) (S.V.f S.j))
end PullbackOverlapSieves
section ConstantTerminalSheaves
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCtTmShQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  A : Cat.{0,0}
  X : A
  h : IsTerminal X
  F : Sheaf J A
  f : F ⟶ Sheaf.terminal J h
  g : F ⟶ Sheaf.terminal J h
abbrev JFCtTmShQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCtTmShQData C
open Classical in
noncomputable abbrev JFCtTmShQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCtTmShQInputOf C) : Prop := (S.f : S.F ⟶ Sheaf.terminal S.J S.h) = S.g
end ConstantTerminalSheaves
section EqualSlicePullbacks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqSlPbQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  A : Cat.{0,0}
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  h : f = g
abbrev JFEqSlPbQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqSlPbQData C
open Classical in
noncomputable abbrev JFEqSlPbQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqSlPbQInputOf C) : Prop := S.J.overMapPullbackCongr S.A S.h = eqToIso (congrArg (S.J.overMapPullback S.A) S.h)
end EqualSlicePullbacks
section YonedaSheafReconstruction
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFYoShRcQSheafOf := Sheaf typesGrothendieckTopology.{0} (Type 0)
open Classical in
noncomputable abbrev JFYoShRcQRepresentedOf (S : JFYoShRcQSheafOf) : JFYoShRcQSheafOf := yoneda'.{0}.obj (S.obj.obj (op PUnit.{1}))
open Classical in
noncomputable abbrev JFYoShRcQRestoredOf (S : JFYoShRcQSheafOf) : JFYoShRcQSheafOf := typeEquiv.{0}.functor.obj (typeEquiv.{0}.inverse.obj S)
end YonedaSheafReconstruction
section PointedPartialConversions
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFPoPaCnQForwardOf (S : JCPartialFunOf) : JCPointedOf := partialFunEquivPointed.functor.obj S
open Classical in
noncomputable abbrev JFPoPaCnQBackwardOf (S : JCPointedOf) : JCPartialFunOf := partialFunEquivPointed.inverse.obj S
open Classical in
noncomputable abbrev JFPoPaCnQAdjoinOf (S : JCPartialFunOf) : JCPointedOf := partialFunToPointed.obj S
open Classical in
noncomputable abbrev JFPoPaCnQRemoveOf (S : JCPointedOf) : JCPartialFunOf := pointedToPartialFun.obj S
end PointedPartialConversions
section CostructuredSourceIsomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoStScQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  F : C ⥤ D
  Y : D
  a : CostructuredArrow F Y
  b : CostructuredArrow F Y
  g : a.left ≅ b.left
  w : F.map g.hom ≫ b.hom = a.hom
abbrev JFCoStScQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoStScQData C
open Classical in
noncomputable abbrev JFCoStScQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoStScQInputOf C) : Prop := (CostructuredArrow.isoMk (f := S.a) (f' := S.b) S.g S.w).hom.left = S.g.hom
end CostructuredSourceIsomorphisms
section CommaFibreInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmFiInQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  L : A ⥤ C
  R : B ⥤ C
  b : B
  X : CostructuredArrow L (R.obj b)
abbrev JFCmFiInQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmFiInQData C
open Classical in
noncomputable abbrev JFCmFiInQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmFiInQInputOf C) : Prop := ((Comma.costructuredArrowSndInclusion S.L S.R S.b).obj S.X).hom = 𝟙 S.b
end CommaFibreInclusions
section NaturalFibreActions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNtFiAcQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ FintypeCat.{0}
  G : Type
  [g : Group G]
  [a : ∀ X, MulAction G (F.obj X)]
  [h : PreGaloisCategory.IsNaturalSMul F G]
  t : G
  X : C
  x : F.obj X
abbrev JFNtFiAcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFNtFiAcQData C
open Classical in
noncomputable abbrev JFNtFiAcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFNtFiAcQInputOf C) : Prop := letI := S.g; letI := S.a; letI := S.h; (PreGaloisCategory.toAut S.F S.G S.t).hom.app S.X S.x = S.t • S.x
end NaturalFibreActions
section SquarePrecompositionComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqPcCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ C
  G : B ⥤ C
  X : Cat.{0,0}
  i : X
  Y : Cat.{0,0}
  Z : Cat.{0,0}
  U : X ⥤ Y
  V : Y ⥤ Z
  D : CategoricalPullback.CatCommSqOver F G Z
abbrev JFSqPcCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqPcCpQData C
open Classical in
noncomputable abbrev JFSqPcCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqPcCpQInputOf C) : Prop := let f := (CategoricalPullback.CatCommSqOver.precomposeObjComp S.F S.G S.U S.V).hom.app S.D; f.fst.app S.i = 𝟙 _ ∧ f.snd.app S.i = 𝟙 _
end SquarePrecompositionComponents
section SquareTransformationComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSqTfCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ C
  G : B ⥤ C
  X : Cat.{0,0}
  i : X
  D : CategoricalPullback.CatCommSqOver F G X
  A₁ : Cat.{0,0}
  B₁ : Cat.{0,0}
  C₁ : Cat.{0,0}
  F₁ : A₁ ⥤ C₁
  G₁ : B₁ ⥤ C₁
  A₂ : Cat.{0,0}
  B₂ : Cat.{0,0}
  C₂ : Cat.{0,0}
  F₂ : A₂ ⥤ C₂
  G₂ : B₂ ⥤ C₂
  U : CatCospanTransform F G F₁ G₁
  V : CatCospanTransform F₁ G₁ F₂ G₂
abbrev JFSqTfCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSqTfCpQData C
open Classical in
noncomputable abbrev JFSqTfCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSqTfCpQInputOf C) : Prop := let f := (CategoricalPullback.CatCommSqOver.transformObjComp S.X S.U S.V).hom.app S.D; f.fst.app S.i = 𝟙 _ ∧ f.snd.app S.i = 𝟙 _
end SquareTransformationComponents
section MarkedCellAttachments
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaCeAtQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  A : I → C
  B : I → C
  f : ∀ i, A i ⟶ B i
  X : C
  Y : C
  p : X ⟶ Y
  [h : HasColimitsOfShape (Discrete (SmallObject.FunctorObjIndex f p)) C]
  [g : HasPushout (SmallObject.functorObjTop f p) (SmallObject.functorObjLeft f p)]
abbrev JFMaCeAtQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaCeAtQData C
open Classical in
noncomputable abbrev JFMaCeAtQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaCeAtQInputOf C) : Prop := letI := S.h; letI := S.g; (SmallObject.attachCellsιFunctorObj S.f S.p).g₁ = SmallObject.functorObjTop S.f S.p
end MarkedCellAttachments
section BicategoricalYonedaPostcomposition
open CategoryTheory CategoryTheory.Limits Opposite
open Bicategory.Opposite Pseudofunctor StrongTrans
structure JFBiYoPoQData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  f : a ⟶ b
abbrev JFBiYoPoQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiYoPoQData C
open Classical in
noncomputable abbrev JFBiYoPoQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiYoPoQInputOf C) : Prop := (Bicategory.postcomposing₂ S.a S.b).obj S.f = Bicategory.yoneda.map S.f
end BicategoricalYonedaPostcomposition
section NormalisedFreeComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFNoFrCpQData (C : Type) [Leanify.Types.SmallQuiver C] where
  a : C
  b : C
  c : C
  d : C
  p : Quiver.Path a b
  f : FreeBicategory.Hom b c
  g : FreeBicategory.Hom c d
abbrev JFNoFrCpQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFNoFrCpQData C
open Classical in
noncomputable abbrev JFNoFrCpQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFNoFrCpQInputOf C) : Prop := FreeBicategory.normalizeAux S.p (FreeBicategory.Hom.comp S.f S.g) = FreeBicategory.normalizeAux (FreeBicategory.normalizeAux S.p S.f) S.g
end NormalisedFreeComposites
section FreeBicategoryCompositeImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrBiCIQData (C : Type) [Leanify.Types.SmallBicategory C] where
  B : Type
  [h : Quiver.{0} B]
  F : Prefunctor B C
  a : B
  b : B
  c : B
  f : FreeBicategory.Hom a b
  g : FreeBicategory.Hom b c
abbrev JFFrBiCIQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFFrBiCIQData C
open Classical in
noncomputable abbrev JFFrBiCIQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFFrBiCIQInputOf C) : Prop := letI := S.h; FreeBicategory.liftHom S.F (FreeBicategory.Hom.comp S.f S.g) = (FreeBicategory.lift S.F).map S.f ≫ (FreeBicategory.lift S.F).map S.g
end FreeBicategoryCompositeImages
section LeftExtensionUnitRemoval
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfExUmQData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  f : a ⟶ b
  g : a ⟶ c
  L : Bicategory.LeftExtension f (g ≫ 𝟙 c)
abbrev JFLfExUmQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLfExUmQData C
open Classical in
noncomputable abbrev JFLfExUmQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLfExUmQInputOf C) : Prop := Bicategory.LeftExtension.unit (Bicategory.LeftExtension.ofCompId S.L) = (Bicategory.rightUnitor S.g).inv ≫ Bicategory.LeftExtension.unit S.L
end LeftExtensionUnitRemoval
section LeftLiftUnitRemoval
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfLiUmQData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  f : b ⟶ a
  g : c ⟶ a
  L : Bicategory.LeftLift f (𝟙 c ≫ g)
abbrev JFLfLiUmQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLfLiUmQData C
open Classical in
noncomputable abbrev JFLfLiUmQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLfLiUmQInputOf C) : Prop := Bicategory.LeftLift.unit (Bicategory.LeftLift.ofIdComp S.L) = (Bicategory.leftUnitor S.g).inv ≫ Bicategory.LeftLift.unit S.L
end LeftLiftUnitRemoval
section RightLiftUnitRemoval
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtLiUmQData (C : Type) [Leanify.Types.SmallBicategory C] where
  a : C
  b : C
  c : C
  f : b ⟶ a
  g : c ⟶ a
  L : Bicategory.RightLift f (𝟙 c ≫ g)
abbrev JFRtLiUmQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRtLiUmQData C
open Classical in
noncomputable abbrev JFRtLiUmQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRtLiUmQInputOf C) : Prop := Bicategory.RightLift.counit (Bicategory.RightLift.ofIdComp S.L) = Bicategory.RightLift.counit S.L ≫ (Bicategory.leftUnitor S.g).hom
end RightLiftUnitRemoval
section BasedFunctorCompositeProjection
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaFuCyQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : BasedCategory.{0,0} C
  Y : BasedCategory.{0,0} C
  Z : BasedCategory.{0,0} C
  F : BasedFunctor X Y
  G : BasedFunctor Y Z
abbrev JFBaFuCyQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaFuCyQData C
open Classical in
noncomputable abbrev JFBaFuCyQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaFuCyQInputOf C) : Prop := (BasedFunctor.comp S.F S.G).toFunctor = S.F.toFunctor ⋙ S.G.toFunctor
end BasedFunctorCompositeProjection
section PushoutRightArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsRtArQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ B ⥤ C
  f : Arrow A
  g : Arrow B
  h : Arrow B
  α : g ⟶ h
  U : F.PushoutObjObj f.hom g.hom
  V : F.PushoutObjObj f.hom h.hom
abbrev JFPsRtArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsRtArQData C
open Classical in
noncomputable abbrev JFPsRtArQInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsRtArQInputOf C) : (S.F.obj S.f.right).obj S.g.right ⟶ (S.F.obj S.f.right).obj S.h.right := (Functor.PushoutObjObj.mapArrowRight (f₁ := S.f) (f₂ := S.g) (f₂' := S.h) S.U S.V S.α).right
open Classical in
noncomputable abbrev JFPsRtArQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsRtArQInputOf C) : (S.F.obj S.f.right).obj S.g.right ⟶ (S.F.obj S.f.right).obj S.h.right := (S.F.obj S.f.right).map S.α.right
end PushoutRightArrowValues
section PullbackRightArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlRtArQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : Aᵒᵖ ⥤ B ⥤ C
  f : Arrow A
  g : Arrow B
  h : Arrow B
  α : g ⟶ h
  U : F.PullbackObjObj f.hom g.hom
  V : F.PullbackObjObj f.hom h.hom
abbrev JFPlRtArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlRtArQData C
open Classical in
noncomputable abbrev JFPlRtArQInducedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlRtArQInputOf C) : (S.F.obj (op S.f.right)).obj S.g.left ⟶ (S.F.obj (op S.f.right)).obj S.h.left := (Functor.PullbackObjObj.mapArrowRight (f₁ := S.f) (f₃ := S.g) (f₃' := S.h) S.U S.V S.α).left
open Classical in
noncomputable abbrev JFPlRtArQDirectOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlRtArQInputOf C) : (S.F.obj (op S.f.right)).obj S.g.left ⟶ (S.F.obj (op S.f.right)).obj S.h.left := (S.F.obj (op S.f.right)).map S.α.left
end PullbackRightArrowValues
section AdjacentFaceComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdFaCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  a : C
  b : C
  c : C
  d : C
  f : a ⟶ b
  g : b ⟶ c
  h : c ⟶ d
  p : a ⟶ c
  q : b ⟶ d
  u : f ≫ g = p
  v : g ≫ h = q
abbrev JFAdFaCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdFaCpQData C
open Classical in
noncomputable abbrev JFAdFaCpQFirstFaceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdFaCpQInputOf C) : S.a ⟶ S.b := (ComposableArrows.threeδ₁Toδ₀ S.f S.g S.h S.p S.u).app 0
open Classical in
noncomputable abbrev JFAdFaCpQFirstMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdFaCpQInputOf C) : S.a ⟶ S.b := S.f
open Classical in
noncomputable abbrev JFAdFaCpQSecondFaceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdFaCpQInputOf C) : S.b ⟶ S.c := (ComposableArrows.threeδ₂Toδ₁ S.f S.g S.h S.p S.q S.u S.v).app 1
open Classical in
noncomputable abbrev JFAdFaCpQSecondMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdFaCpQInputOf C) : S.b ⟶ S.c := S.g
open Classical in
noncomputable abbrev JFAdFaCpQThirdFaceOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdFaCpQInputOf C) : S.c ⟶ S.d := (ComposableArrows.threeδ₃Toδ₂ S.f S.g S.h S.q S.v).app 2
open Classical in
noncomputable abbrev JFAdFaCpQThirdMapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdFaCpQInputOf C) : S.c ⟶ S.d := S.h
end AdjacentFaceComponents
section FreeTensorWordInclusions
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFFrTeWdQRecursiveOf {C : Type} (S : JFTStNormalOf C) : JFTNfWordOf C := FreeMonoidalCategory.inclusionObj S
open Classical in
noncomputable abbrev JFFrTeWdQIncludedOf {C : Type} (S : JFTStNormalOf C) : JFTNfWordOf C := FreeMonoidalCategory.inclusion.obj ⟨S⟩
end FreeTensorWordInclusions
section HorizontalEnrichedIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHzEnIdQData (C : Type) where
  [e : EnrichedCategory Cat.{0,0} C]
  a : CatEnriched C
  b : CatEnriched C
  c : CatEnriched C
  f : a ⟶ b
  g : b ⟶ c
abbrev JFHzEnIdQInputOf (C : Type) := JFHzEnIdQData C
open Classical in
noncomputable abbrev JFHzEnIdQLawOf {C : Type} (S : JFHzEnIdQInputOf C) : Prop := letI := S.e; CatEnriched.hComp (𝟙 S.f) (𝟙 S.g) = 𝟙 (S.f ≫ S.g)
end HorizontalEnrichedIdentities
section HorizontalOrdinaryIdentities
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHzOrIdQData (C : Type) [Leanify.Types.SmallCategory C] where
  [e : EnrichedOrdinaryCategory Cat.{0,0} C]
  a : CatEnrichedOrdinary C
  b : CatEnrichedOrdinary C
  c : CatEnrichedOrdinary C
  f : a ⟶ b
  g : b ⟶ c
abbrev JFHzOrIdQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHzOrIdQData C
open Classical in
noncomputable abbrev JFHzOrIdQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHzOrIdQInputOf C) : Prop := letI := S.e; CatEnrichedOrdinary.hComp (𝟙 S.f) (𝟙 S.g) = 𝟙 (S.f ≫ S.g)
end HorizontalOrdinaryIdentities
section EnrichmentArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnArRcQData (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] where
  A : JFEnCatOf C
  a : ForgetEnrichment C A
  b : ForgetEnrichment C A
  f : a ⟶ b
abbrev JFEnArRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] [MonoidalCategory C] := JFEnArRcQData C
open Classical in
noncomputable abbrev JFEnArRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] [MonoidalCategory C] (S : JFEnArRcQInputOf C) : Prop := ForgetEnrichment.homOf C (ForgetEnrichment.homTo C S.f) = S.f
end EnrichmentArrowRecovery
section SharedMiddleAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFShMdAdQOverlapOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDBdQuadOf C) : Prop := S.2.2.2.2.2.leftTriple.adj₂ = S.2.2.2.2.2.rightTriple.adj₁
end SharedMiddleAdjunctions
section CosliceCofanComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFCsCoCfQSlicedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFNzPushOf C) : Prop := let c := S.2.2.2.2.2; let b := (pushoutCoconeEquivBinaryCofan (f := S.2.2.2.1) (g := S.2.2.2.2.1)).functor.obj c; b.inl.right = c.inl ∧ b.inr.right = c.inr
open Classical in
noncomputable abbrev JFCsCoCfQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFNzPushOf C) : Prop := let c := S.2.2.2.2.2; (PushoutCocone.op c).fst = c.inl.op
end CosliceCofanComparisons
section SliceFanComparisons
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSlFaCmQPullOf (C : Type) [Leanify.Types.SmallCategory C] := Σ (X Y Z : C) (f : Y ⟶ X) (g : Z ⟶ X), PullbackCone f g
open Classical in
noncomputable abbrev JFSlFaCmQSlicedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlFaCmQPullOf C) : Prop := let c := S.2.2.2.2.2; let b := (pullbackConeEquivBinaryFan (f := S.2.2.2.1) (g := S.2.2.2.2.1)).functor.obj c; b.fst.left = c.fst ∧ b.snd.left = c.snd
open Classical in
noncomputable abbrev JFSlFaCmQOppositeOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSlFaCmQPullOf C) : Prop := let c := S.2.2.2.2.2; (PullbackCone.op c).inl = c.fst.op
end SliceFanComparisons
section LocalisationFunctorRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoFuRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  D : Cat.{0,0}
  F : W.FunctorsInverting D
abbrev JFLoFuRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoFuRcQData C
open Classical in
noncomputable abbrev JFLoFuRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoFuRcQInputOf C) : Prop := ((Localization.Construction.WhiskeringLeftEquivalence.functor S.W S.D).obj ((Localization.Construction.WhiskeringLeftEquivalence.inverse S.W S.D).obj S.F)).obj = S.F.obj
end LocalisationFunctorRecovery
section CoverArrowsUnderPullback
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoArPbQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  Y : C
  Z : C
  A : J.Cover X
  f : Y ⟶ X
  g : Z ⟶ Y
abbrev JFCoArPbQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoArPbQData C
open Classical in
noncomputable abbrev JFCoArPbQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoArPbQInputOf C) : Prop := ((S.J.pullback S.f).obj S.A) S.g ↔ Presieve.pullback S.f S.A.1.arrows S.g
end CoverArrowsUnderPullback
section FullSubcategoryIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuScIsQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : P.FullSubcategory
  Y : P.FullSubcategory
  e : X.obj ≅ Y.obj
abbrev JFFuScIsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuScIsQData C
open Classical in
noncomputable abbrev JFFuScIsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuScIsQInputOf C) : Prop := let i := ObjectProperty.isoMk S.P (X := S.X) (Y := S.Y) S.e; i.hom.hom = S.e.hom ∧ i.inv.hom = S.e.inv
end FullSubcategoryIsomorphismValues
section StructuredArrowNestedValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStNeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ B
  G : B ⥤ C
  X : C
  f : StructuredArrow X G
  g : StructuredArrow f.right F
abbrev JFStNeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStNeVlQData C
open Classical in
noncomputable abbrev JFStNeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStNeVlQInputOf C) : Prop := ((StructuredArrow.preEquivalenceInverse S.F S.f).obj S.g).hom.right = S.g.hom
end StructuredArrowNestedValues
section CostructuredArrowNestedValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoNeVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ B
  G : B ⥤ C
  X : C
  f : CostructuredArrow G X
  g : CostructuredArrow F f.left
abbrev JFCoNeVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoNeVlQData C
open Classical in
noncomputable abbrev JFCoNeVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoNeVlQInputOf C) : Prop := ((CostructuredArrow.preEquivalence.inverse S.F S.f).obj S.g).hom.left = S.g.hom
end CostructuredArrowNestedValues
section InducedGaloisAutomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInGaAuQData (C : Type) [Leanify.Types.SmallCategory C] where
  [gal : GaloisCategory C]
  X : C
  Y : C
  [hx : PreGaloisCategory.IsConnected X]
  [hy : PreGaloisCategory.IsGalois Y]
  f : X ⟶ Y
  σ : Aut X
abbrev JFInGaAuQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInGaAuQData C
open Classical in
noncomputable abbrev JFInGaAuQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInGaAuQInputOf C) : Prop := letI := S.gal; letI := S.hx; letI := S.hy; S.f ≫ (PreGaloisCategory.autMap S.f S.σ).hom = S.σ.hom ≫ S.f
end InducedGaloisAutomorphisms
section DifferentialShiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDfShVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  I : Type
  [a : AddCommGroupWithOne I]
  [h : HasShift C I]
  X : DifferentialObject I C
  i : I
abbrev JFDfShVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDfShVlQData C
open Classical in
noncomputable abbrev JFDfShVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDfShVlQInputOf C) : Prop := letI := S.z; letI := S.a; letI := S.h; ((DifferentialObject.shiftFunctor C S.i).obj S.X).obj = (CategoryTheory.shiftFunctor C S.i).obj S.X.obj
end DifferentialShiftValues
section DialecticaBraidingSymmetry
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiBrSmQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasFiniteProducts C]
  [g : HasPullbacks C]
  X : Dial C
  Y : Dial C
abbrev JFDiBrSmQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiBrSmQData C
open Classical in
noncomputable abbrev JFDiBrSmQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiBrSmQInputOf C) : Prop := letI := S.h; letI := S.g; (Dial.braiding S.X S.Y).hom ≫ (Dial.braiding S.Y S.X).hom = 𝟙 _
end DialecticaBraidingSymmetry
section BimoduleWhiskeringSquares
open CategoryTheory CategoryTheory.Limits Opposite
open CategoryTheory.MonoidalCategory
structure JFBmWhSqQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [h : HasCoequalizers C]
  [l : ∀ X : C, PreservesColimitsOfSize.{0,0} (tensorLeft X)]
  [r : ∀ X : C, PreservesColimitsOfSize.{0,0} (tensorRight X)]
  X : CategoryTheory.Mon C
  Y : CategoryTheory.Mon C
  Z : CategoryTheory.Mon C
  M : Bimod X Y
  N : Bimod X Y
  P : Bimod Y Z
  Q : Bimod Y Z
  f : M ⟶ N
  g : P ⟶ Q
abbrev JFBmWhSqQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBmWhSqQData C
open Classical in
noncomputable abbrev JFBmWhSqQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBmWhSqQInputOf C) : Prop := letI := S.m; letI := S.h; letI := S.l; letI := S.r; Bimod.whiskerLeft S.M S.g ≫ Bimod.whiskerRight S.f S.Q = Bimod.whiskerRight S.f S.P ≫ Bimod.whiskerLeft S.N S.g
end BimoduleWhiskeringSquares
section SigmaHypercoverValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiHyVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  c : Cofan E.X
  hc : IsColimit c
  d : Cofan E.Y'
  hd : IsColimit d
abbrev JFSiHyVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiHyVlQData C
open Classical in
noncomputable abbrev JFSiHyVlQOneOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiHyVlQInputOf C) : C := (S.E.sigmaOfIsColimit S.hc S.hd).X PUnit.unit
open Classical in
noncomputable abbrev JFSiHyVlQZeroOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiHyVlQInputOf C) : C := (S.E.toPreZeroHypercover.sigmaOfIsColimit S.hc).X PUnit.unit
open Classical in
noncomputable abbrev JFSiHyVlQPointOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiHyVlQInputOf C) : C := S.c.pt
end SigmaHypercoverValues
section SubfunctorInverseImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFnImQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  G : C ⥤ Type
  p : F ⟶ G
  T : Subfunctor F
abbrev JFSuFnImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFnImQData C
open Classical in
noncomputable abbrev JFSuFnImQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFnImQInputOf C) : Prop := S.T ≤ (S.T.image S.p).preimage S.p
end SubfunctorInverseImages
section SubmonoidImageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmImVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  M : C ⥤ MonCat.{0}
  N : C ⥤ MonCat.{0}
  p : M ⟶ N
  T : SubmonoidFunctor M
  i : C
abbrev JFSmImVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmImVlQData C
open Classical in
noncomputable abbrev JFSmImVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmImVlQInputOf C) : Prop := (SubmonoidFunctor.image S.p S.T).obj S.i = (S.T.obj S.i).map (MonCat.Hom.hom (S.p.app S.i))
end SubmonoidImageValues
section ColimitTypeDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFClTyDsQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  c : F.CoconeTypes.{0}
  i : C
abbrev JFClTyDsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFClTyDsQData C
open Classical in
noncomputable abbrev JFClTyDsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFClTyDsQInputOf C) : Prop := (S.F.descColimitType S.c).comp (S.F.ιColimitType S.i) = S.c.ι S.i
end ColimitTypeDescent
section MappedMultiforkLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaMfLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  J : MulticospanShape.{0,0}
  d : MulticospanIndex J A
  c : Multifork d
  i : J.L
  F : A ⥤ C
abbrev JFMaMfLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaMfLgQData C
open Classical in
noncomputable abbrev JFMaMfLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaMfLgQInputOf C) : S.F.obj S.c.pt ⟶ S.F.obj (S.d.left S.i) := (Multifork.map S.c S.F).ι S.i
open Classical in
noncomputable abbrev JFMaMfLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaMfLgQInputOf C) : S.F.obj S.c.pt ⟶ S.F.obj (S.d.left S.i) := S.F.map (S.c.ι S.i)
end MappedMultiforkLegs
section MappedMulticoforkLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaMcLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  J : MultispanShape.{0,0}
  d : MultispanIndex J A
  c : Multicofork d
  i : J.R
  F : A ⥤ C
abbrev JFMaMcLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaMcLgQData C
open Classical in
noncomputable abbrev JFMaMcLgQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaMcLgQInputOf C) : S.F.obj (S.d.right S.i) ⟶ S.F.obj S.c.pt := (Multicofork.map S.c S.F).π S.i
open Classical in
noncomputable abbrev JFMaMcLgQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaMcLgQInputOf C) : S.F.obj (S.d.right S.i) ⟶ S.F.obj S.c.pt := S.F.map (S.c.π S.i)
end MappedMulticoforkLegs
section MappedBinaryBicones
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaBnBcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  [x : HasZeroMorphisms A]
  [y : HasZeroMorphisms C]
  F : A ⥤ C
  [h : F.PreservesZeroMorphisms]
  P : A
  Q : A
  b : BinaryBicone P Q
abbrev JFMaBnBcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaBnBcQData C
open Classical in
noncomputable abbrev JFMaBnBcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaBnBcQInputOf C) : Prop := letI := S.x; letI := S.y; letI := S.h; let b := (BinaryBicones.functoriality S.P S.Q S.F).obj S.b; b.fst = S.F.map S.b.fst ∧ b.snd = S.F.map S.b.snd ∧ b.inl = S.F.map S.b.inl ∧ b.inr = S.F.map S.b.inr
end MappedBinaryBicones
section GluedJoinTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlJnTfQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : Join A B ⥤ C
  G : Join A B ⥤ C
  l : Join.inclLeft A B ⋙ F ⟶ Join.inclLeft A B ⋙ G
  r : Join.inclRight A B ⋙ F ⟶ Join.inclRight A B ⋙ G
  h : Functor.whiskerRight (Join.edgeTransform A B) F ≫ Functor.whiskerLeft (CategoryTheory.Prod.snd A B) r =
      Functor.whiskerLeft (CategoryTheory.Prod.fst A B) l ≫ Functor.whiskerRight (Join.edgeTransform A B) G
abbrev JFGlJnTfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlJnTfQData C
open Classical in
noncomputable abbrev JFGlJnTfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlJnTfQInputOf C) : Prop := let u := Join.mkNatTrans (F := S.F) (F' := S.G) S.l S.r S.h; (∀ a, u.app (.left a) = S.l.app a) ∧ (∀ b, u.app (.right b) = S.r.app b)
end GluedJoinTransformationValues
section IntermediateFactorizationMaps
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInFaMpQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  V : MorphismProperty C
  D : MorphismProperty.FunctorialFactorizationData W V
  X : C
  Y : C
  X' : C
  Y' : C
  f : X ⟶ Y
  g : X' ⟶ Y'
  α : Arrow.mk f ⟶ Arrow.mk g
abbrev JFInFaMpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInFaMpQData C
open Classical in
noncomputable abbrev JFInFaMpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInFaMpQInputOf C) : (S.D.factorizationData S.f).Z ⟶ (S.D.factorizationData S.g).Z := S.D.mapZ S.α
open Classical in
noncomputable abbrev JFInFaMpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInFaMpQInputOf C) : (S.D.factorizationData S.f).Z ⟶ (S.D.factorizationData S.g).Z := S.D.Z.map S.α
end IntermediateFactorizationMaps
section PushoutLeftArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsLtArQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ B ⥤ C
  f : Arrow B
  g : Arrow A
  h : Arrow A
  α : g ⟶ h
  U : F.PushoutObjObj g.hom f.hom
  V : F.PushoutObjObj h.hom f.hom
abbrev JFPsLtArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPsLtArQData C
open Classical in
noncomputable abbrev JFPsLtArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsLtArQInputOf C) : (S.F.obj S.g.right).obj S.f.right ⟶ (S.F.obj S.h.right).obj S.f.right := (Functor.PushoutObjObj.mapArrowLeft (f₁ := S.g) (f₁' := S.h) (f₂ := S.f) S.U S.V S.α).right
open Classical in
noncomputable abbrev JFPsLtArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPsLtArQInputOf C) : (S.F.obj S.g.right).obj S.f.right ⟶ (S.F.obj S.h.right).obj S.f.right := (S.F.map S.α.right).app S.f.right
end PushoutLeftArrowValues
section PullbackLeftArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPlLtArQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : Aᵒᵖ ⥤ B ⥤ C
  f : Arrow B
  g : Arrow A
  h : Arrow A
  α : h ⟶ g
  U : F.PullbackObjObj g.hom f.hom
  V : F.PullbackObjObj h.hom f.hom
abbrev JFPlLtArQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPlLtArQData C
open Classical in
noncomputable abbrev JFPlLtArQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlLtArQInputOf C) : (S.F.obj (op S.g.right)).obj S.f.left ⟶ (S.F.obj (op S.h.right)).obj S.f.left := (Functor.PullbackObjObj.mapArrowLeft (f₁ := S.g) (f₁' := S.h) (f₃ := S.f) S.U S.V S.α).left
open Classical in
noncomputable abbrev JFPlLtArQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPlLtArQInputOf C) : (S.F.obj (op S.g.right)).obj S.f.left ⟶ (S.F.obj (op S.h.right)).obj S.f.left := (S.F.map S.α.right.op).app S.f.left
end PullbackLeftArrowValues
section StackPrestackConditions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStPrCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{0,0}
abbrev JFStPrCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStPrCoQData C
open Classical in
noncomputable abbrev JFStPrCoQStackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPrCoQInputOf C) : Prop := S.F.IsStack S.J
open Classical in
noncomputable abbrev JFStPrCoQPrestackOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStPrCoQInputOf C) : Prop := S.F.IsPrestack S.J
end StackPrestackConditions
section TerminalDiscardMaps
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFTeDsMpQTerminalOf {C : Type} [Leanify.Types.SmallCategory C] [SemiCartesianMonoidalCategory C] (S : C) : S ⟶ MonoidalCategoryStruct.tensorUnit C := (SemiCartesianMonoidalCategory.isTerminalTensorUnit (C := C)).from S
end TerminalDiscardMaps
section SheafCohomologyExactSegments
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShCoEsQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasSheafify J AddCommGrpCat.{0}]
  [e : HasExt.{0} (Sheaf J AddCommGrpCat.{0})]
  D : ShortComplex (Sheaf J AddCommGrpCat.{0})
  s : D.ShortExact
  n : ℕ
abbrev JFShCoEsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShCoEsQData C
open Classical in
noncomputable abbrev JFShCoEsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShCoEsQInputOf C) : Prop := letI := S.h; letI := S.e; (Sheaf.H.longSequence S.s S.n (S.n + 1) rfl).Exact
end SheafCohomologyExactSegments
section SumReassociationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuRaVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  X : (A ⊕ B) ⊕ C
abbrev JFSuRaVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuRaVlQData C
open Classical in
noncomputable abbrev JFSuRaVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuRaVlQInputOf C) : Prop := (sum.associativity S.A S.B C).inverse.obj ((sum.associator S.A S.B C).obj S.X) = S.X
end SumReassociationValues

section
open CategoryTheory TopCat TopologicalSpace Opposite
structure JBLocalSectionOf where
  X : TopCat.{0}
  Y : TopCat.{0}
  p : Y ⟶ X
  U : Opens X
  x : X
  hx : x ∈ U
  s : (subsheafToTypes ((continuousLocal X Y).and (isSection (X := X) (T := Y) p))).presheaf.obj (op U)
  w : Y → ℝ
noncomputable abbrev JBLocalSectionValueOf (z : JBLocalSectionOf) : ℝ :=
  z.w (stalkToFiber ((continuousLocal z.X z.Y).and (isSection (X := z.X) (T := z.Y) z.p)) z.x ((subsheafToTypes ((continuousLocal z.X z.Y).and (isSection (X := z.X) (T := z.Y) z.p))).presheaf.germ z.U z.x z.hx z.s))
noncomputable abbrev JBLocalSectionBaseOf (z : JBLocalSectionOf) : ℝ :=
  z.w (z.s.1 ⟨z.x, z.hx⟩)
noncomputable abbrev JBLocalSectionContinuityOf (z : JBLocalSectionOf) : Prop :=
  Continuous z.s.1
noncomputable abbrev JBLocalSectionSectionOf (z : JBLocalSectionOf) : Prop :=
  z.p (z.s.1 ⟨z.x, z.hx⟩) = z.x
noncomputable abbrev JBLocalSectionPrelocalOf (z : JBLocalSectionOf) : Prop :=
  ((continuousLocal z.X z.Y).and (isSection (X := z.X) (T := z.Y) z.p)).toPrelocalPredicate = (continuousPrelocal z.X z.Y).and (isSection (X := z.X) (T := z.Y) z.p).toPrelocalPredicate
noncomputable abbrev JBLocalSectionInclusionOf (z : JBLocalSectionOf) : Prop :=
  (subpresheafToTypes.subtype ((continuousLocal z.X z.Y).and (isSection (X := z.X) (T := z.Y) z.p)).toPrelocalPredicate).app (op z.U) z.s = z.s.1
noncomputable abbrev JBLocalSectionCoconeOf (z : JBLocalSectionOf) : Prop :=
  (((continuousLocal z.X z.Y).and (isSection (X := z.X) (T := z.Y) z.p)).cocone z.x).ι.app (op ⟨z.U, z.hx⟩) z.s = z.s.1 ⟨z.x, z.hx⟩
noncomputable abbrev JBLocalSectionComparisonOf (z : JBLocalSectionOf) : Prop :=
  let f : TopCat.of z.U ⟶ z.Y := (subpresheafContinuousPrelocalIsoPresheafToTop (X := z.X) z.Y).hom.app (op z.U) (⟨z.s.1, z.s.2.1⟩ : (subpresheafToTypes (continuousPrelocal z.X z.Y)).obj (op z.U))
  f.hom ⟨z.x, z.hx⟩ = z.s.1 ⟨z.x, z.hx⟩
noncomputable abbrev JBLocalSectionSheafOf (z : JBLocalSectionOf) : Prop :=
  (subsheafToTypes ((continuousLocal z.X z.Y).and (isSection (X := z.X) (T := z.Y) z.p))).presheaf.IsSheaf

end
section
open CategoryTheory TopCat TopologicalSpace Opposite
open scoped nonZeroDivisors
structure JBRingOverlapOf where
  X : TopCat.{0}
  U : Opens X
  V : Opens X
  F : X.Sheaf CommRingCat.{0}
  s : F.presheaf.obj (op (U ⊔ V))
  w : F.presheaf.obj (op U) → ℝ
  G : F.presheaf.SubmonoidPresheaf
  R : TopCommRingCat.{0}
  φ : R ⟶ R
  f : X ⟶ X
noncomputable abbrev JBRingOverlapValueOf (z : JBRingOverlapOf) : ℝ :=
  z.w (((z.F.objSupIsoProdEqLocus z.U z.V).hom z.s).1.fst)
noncomputable abbrev JBRingOverlapBaseOf (z : JBRingOverlapOf) : ℝ :=
  z.w (z.F.presheaf.map (homOfLE le_sup_left : z.U ⟶ z.U ⊔ z.V).op z.s)
noncomputable abbrev JBRingOverlapSecondOf (z : JBRingOverlapOf) : Prop :=
  ((z.F.objSupIsoProdEqLocus z.U z.V).hom z.s).1.snd = z.F.presheaf.map (homOfLE le_sup_right : z.V ⟶ z.U ⊔ z.V).op z.s
noncomputable abbrev JBRingOverlapGlueOf (z : JBRingOverlapOf) : Prop :=
  (z.F.objSupIsoProdEqLocus z.U z.V).inv ((z.F.objSupIsoProdEqLocus z.U z.V).hom z.s) = z.s
noncomputable abbrev JBRingOverlapLocalizationOf (z : JBRingOverlapOf) : Prop :=
  z.F.presheaf.map (homOfLE le_sup_left : z.U ⟶ z.U ⊔ z.V).op ≫ z.G.toLocalizationPresheaf.app (op z.U) = z.G.toLocalizationPresheaf.app (op (z.U ⊔ z.V)) ≫ z.G.localizationPresheaf.map (homOfLE le_sup_left : z.U ⟶ z.U ⊔ z.V).op
noncomputable abbrev JBRingOverlapTotalOf (z : JBRingOverlapOf) : Prop :=
  z.F.presheaf.map (homOfLE le_sup_left : z.U ⟶ z.U ⊔ z.V).op ≫ z.F.presheaf.toTotalQuotientPresheaf.app (op z.U) = z.F.presheaf.toTotalQuotientPresheaf.app (op (z.U ⊔ z.V)) ≫ z.F.presheaf.totalQuotientPresheaf.map (homOfLE le_sup_left : z.U ⟶ z.U ⊔ z.V).op
noncomputable abbrev JBRingOverlapRegularOf (z : JBRingOverlapOf) : Prop :=
  z.F.presheaf.totalQuotientPresheaf = (z.F.presheaf.submonoidPresheafOfStalk fun x ↦ (z.F.presheaf.stalk x)⁰).localizationPresheaf
noncomputable abbrev JBRingOverlapContinuousOf (z : JBRingOverlapOf) : Prop :=
  (presheafToTopCommRing z.X z.R).obj (op z.U) = continuousFunctions (op ((Opens.toTopCat z.X).obj z.U)) z.R
noncomputable abbrev JBRingOverlapPullbackOf (z : JBRingOverlapOf) : Prop :=
  (commRingYoneda.obj z.R).map z.f.op = continuousFunctions.pullback z.f.op z.R
noncomputable abbrev JBRingOverlapTargetOf (z : JBRingOverlapOf) : Prop :=
  (commRingYoneda.map z.φ).app (op z.X) = continuousFunctions.map (op z.X) z.φ
noncomputable abbrev JBRingOverlapSquareOf (z : JBRingOverlapOf) : Prop :=
  continuousFunctions.pullback z.f.op z.R ≫ continuousFunctions.map (op z.X) z.φ = continuousFunctions.map (op z.X) z.φ ≫ continuousFunctions.pullback z.f.op z.R

end
section
structure JBPathsProductOf where
  I : Type
  X : I → Type
  [t : ∀ i, TopologicalSpace (X i)]
  a : ∀ i, X i
  b : ∀ i, X i
  p : ∀ i, Path (a i) (b i)
  q : ∀ i, Path (a i) (b i)
  H : ∀ i, Path.Homotopy (p i) (q i)
  i : I
  j : I
  u : unitInterval × unitInterval
  w : X i → ℝ
noncomputable abbrev JBPathsProductValueOf (z : JBPathsProductOf) : ℝ :=
  let _ := z.t
  z.w (Path.Homotopic.piHomotopy z.p z.q z.H z.u z.i)
noncomputable abbrev JBPathsProductBaseOf (z : JBPathsProductOf) : ℝ :=
  let _ := z.t
  z.w (z.H z.i z.u)
noncomputable abbrev JBPathsProductClassOf (z : JBPathsProductOf) : Prop :=
  let _ := z.t
  (Path.Homotopic.pi fun i ↦ Path.Homotopic.Quotient.mk (z.p i)) = Path.Homotopic.Quotient.mk (Path.pi z.p)
noncomputable abbrev JBPathsProductCoordinateOf (z : JBPathsProductOf) : Prop :=
  let _ := z.t
  Path.Homotopic.proj z.i (Path.Homotopic.pi fun i ↦ Path.Homotopic.Quotient.mk (z.p i)) = (Path.Homotopic.Quotient.mk (z.p z.i))
noncomputable abbrev JBPathsProductRecoverOf (z : JBPathsProductOf) : Prop :=
  let _ := z.t
  Path.Homotopic.pi (fun i ↦ Path.Homotopic.proj i (Path.Homotopic.pi fun i ↦ Path.Homotopic.Quotient.mk (z.p i))) = (Path.Homotopic.pi fun i ↦ Path.Homotopic.Quotient.mk (z.p i))
noncomputable abbrev JBPathsProductBinaryOf (z : JBPathsProductOf) : Prop :=
  let _ := z.t
  Path.Homotopic.prodHomotopy (z.H z.i) (z.H z.j) z.u = (z.H z.i z.u, z.H z.j z.u)
noncomputable abbrev JBPathsProductLeftOf (z : JBPathsProductOf) : Prop :=
  let _ := z.t
  Path.Homotopic.projLeft (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (z.p z.i)) (Path.Homotopic.Quotient.mk (z.p z.j))) = (Path.Homotopic.Quotient.mk (z.p z.i))
noncomputable abbrev JBPathsProductRightOf (z : JBPathsProductOf) : Prop :=
  let _ := z.t
  Path.Homotopic.projRight (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (z.p z.i)) (Path.Homotopic.Quotient.mk (z.p z.j))) = (Path.Homotopic.Quotient.mk (z.p z.j))
noncomputable abbrev JBPathsProductPairOf (z : JBPathsProductOf) : Prop :=
  let _ := z.t
  Path.Homotopic.prod (Path.Homotopic.projLeft (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (z.p z.i)) (Path.Homotopic.Quotient.mk (z.p z.j)))) (Path.Homotopic.projRight (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (z.p z.i)) (Path.Homotopic.Quotient.mk (z.p z.j)))) = (Path.Homotopic.prod (Path.Homotopic.Quotient.mk (z.p z.i)) (Path.Homotopic.Quotient.mk (z.p z.j)))

end
section
open scoped unitInterval _root_.Topology
open _root_.Topology.Homotopy
structure JBSingleLoopOf (E : Type) [TopologicalSpace E] where
  x : E
  p : Ω^ (Fin 1) E x
  q : Ω^ (Fin 1) E x
  H : p.1.HomotopyRel q.1 (Cube.boundary (Fin 1))
  G : (GenLoop.toLoop 0 p).Homotopy (GenLoop.toLoop 0 q)
  a : HomotopyGroup (Fin 1) E x
  b : HomotopyGroup (Fin 1) E x
  c : HomotopyGroup (Fin 0) E x
  t : I × I
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSingleLoopValueOf (z : JBSingleLoopOf E) : E :=
  genLoopEquivOfUnique (Fin 1) z.p z.t.2
noncomputable abbrev JBSingleLoopBaseOf (z : JBSingleLoopOf E) : E :=
  z.p (fun _ : Fin 1 ↦ z.t.2)
noncomputable abbrev JBSingleLoopHomeoOf (z : JBSingleLoopOf E) : Prop :=
  (GenLoop.loopHomeo (0 : Fin 1)).symm (GenLoop.loopHomeo (0 : Fin 1) z.p) = z.p
noncomputable abbrev JBSingleLoopUncurryOf (z : JBSingleLoopOf E) : Prop :=
  GenLoop.fromLoop 0 (GenLoop.toLoop 0 z.p) = z.p
noncomputable abbrev JBSingleLoopForwardOf (z : JBSingleLoopOf E) : Prop :=
  GenLoop.homotopyTo (0 : Fin 1) (p := z.p) (q := z.q) z.H z.t (fun _ : { j : Fin 1 // j ≠ 0 } ↦ z.t.2) = z.H (z.t.1, Cube.insertAt (0 : Fin 1) (z.t.2, (fun _ : { j : Fin 1 // j ≠ 0 } ↦ z.t.2)))
noncomputable abbrev JBSingleLoopReverseOf (z : JBSingleLoopOf E) : Prop :=
  GenLoop.homotopyFrom (0 : Fin 1) (p := z.p) (q := z.q) z.G (z.t.1, (fun _ : Fin 1 ↦ z.t.2)) = (z.G (z.t.1, (Cube.splitAt (0 : Fin 1) (fun _ : Fin 1 ↦ z.t.2)).1)) (Cube.splitAt (0 : Fin 1) (fun _ : Fin 1 ↦ z.t.2)).2
noncomputable abbrev JBSingleLoopGeneralOf (z : JBSingleLoopOf E) : Prop :=
  (homotopyGroupEquivFundamentalGroup (x := z.x) (0 : Fin 1)).symm ((homotopyGroupEquivFundamentalGroup (x := z.x) (0 : Fin 1)) z.a) = z.a
noncomputable abbrev JBSingleLoopSingletonOf (z : JBSingleLoopOf E) : Prop :=
  homotopyGroupEquivFundamentalGroupOfUnique (Fin 1) z.a = (HomotopyGroup.homotopyGroupOfUniqueMulEquivFundamentalGroup (x := z.x) (Fin 1)) z.a
noncomputable abbrev JBSingleLoopPiOneOf (z : JBSingleLoopOf E) : Prop :=
  HomotopyGroup.pi1EquivFundamentalGroup z.a = HomotopyGroup.pi1MulEquivFundamentalGroup z.a
noncomputable abbrev JBSingleLoopProductOf (z : JBSingleLoopOf E) : Prop :=
  HomotopyGroup.pi1MulEquivFundamentalGroup (z.a * z.b) = HomotopyGroup.pi1MulEquivFundamentalGroup z.a * HomotopyGroup.pi1MulEquivFundamentalGroup z.b
noncomputable abbrev JBSingleLoopEmptyOf (z : JBSingleLoopOf E) : Prop :=
  (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) z.x).symm (homotopyGroupEquivZerothHomotopyOfIsEmpty (Fin 0) z.x z.c) = z.c

end
section
structure JBDeckLoopOf where
  E : Type
  X : Type
  G : Type
  [t : TopologicalSpace E]
  [u : TopologicalSpace X]
  [s : SimplyConnectedSpace E]
  [g : AddGroup G]
  [a : AddAction G E]
  p : E → X
  h : IsAddQuotientCoveringMap p G
  x : X
  e : p ⁻¹' {x}
  q : FundamentalGroup X x
  w : E → ℝ
noncomputable abbrev JBDeckLoopValueOf (z : JBDeckLoopOf) : ℝ :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  z.w (z.h.isCoveringMap.monodromy z.q z.e).val
noncomputable abbrev JBDeckLoopBaseOf (z : JBDeckLoopOf) : ℝ :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  z.w (z.h.isCoveringMap.monodromyPerm z.x z.q z.e).val
noncomputable abbrev JBDeckLoopTransportOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  Function.Bijective (z.h.isCoveringMap.monodromy z.q)
noncomputable abbrev JBDeckLoopFunctorOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  z.h.isCoveringMap.monodromyFunctor.map (X := FundamentalGroupoid.mk z.x) (Y := FundamentalGroupoid.mk z.x) z.q z.e = z.h.isCoveringMap.monodromy z.q z.e
noncomputable abbrev JBDeckLoopLiftOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  (z.h.isCoveringMap.liftPathQuotient z.q z.e).map ⟨z.p, z.h.isCoveringMap.continuous⟩ = Path.Homotopic.Quotient.cast z.q z.e.2 (z.h.isCoveringMap.monodromy z.q z.e).2
noncomputable abbrev JBDeckLoopDetectOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  Function.Injective (z.h.isCoveringMap.monodromyPerm z.x)
noncomputable abbrev JBDeckLoopCharacterOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  z.h.fundamentalGroupToMulOpposite z.e z.q = z.h.toMultiplicative.fundamentalGroupToMulOpposite z.e z.q
noncomputable abbrev JBDeckLoopIsoOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  z.h.fundamentalGroupEquiv z.e z.q = z.h.fundamentalGroupToMulOpposite z.e z.q
noncomputable abbrev JBDeckLoopRecoverOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  (z.h.fundamentalGroupEquiv z.e).symm (z.h.fundamentalGroupEquiv z.e z.q) = z.q
noncomputable abbrev JBDeckLoopMultiplicativeOf (z : JBDeckLoopOf) : Prop :=
  let _ := z.t
  let _ := z.u
  let _ := z.s
  let _ := z.g
  let _ := z.a
  z.h.fundamentalGroupEquiv z.e z.q = z.h.toMultiplicative.fundamentalGroupEquiv z.e z.q

end
section
open CategoryTheory SimplicialObject.Truncated SimplexCategory.Truncated Opposite
open scoped Simplicial
open SSet.Truncated
structure JBSegalExtensionOf where
  X : SSet.Truncated.{0} 2
  Y : SSet.Truncated.{0} 2
  u : X _⦋0⦌₂ → Y _⦋0⦌₂
  v : X _⦋1⦌₂ → Y _⦋1⦌₂
  d₁ : ∀ x : X _⦋1⦌₂, u (X.map (δ₂ 1).op x) = Y.map (δ₂ 1).op (v x)
  d₀ : ∀ x : X _⦋1⦌₂, u (X.map (δ₂ 0).op x) = Y.map (δ₂ 0).op (v x)
  comp : ∀ (x : X _⦋2⦌₂) (y : Y _⦋2⦌₂), v (X.map (δ₂ 2).op x) = Y.map (δ₂ 2).op y →
    v (X.map (δ₂ 0).op x) = Y.map (δ₂ 0).op y → v (X.map (δ₂ 1).op x) = Y.map (δ₂ 1).op y
  deg : ∀ x : X _⦋0⦌₂, v (X.map (σ₂ 0).op x) = Y.map (σ₂ 0).op (u x)
  h : Y.StrictSegal
  x : X _⦋2⦌₂
  w : Y _⦋2⦌₂ → ℝ
noncomputable abbrev JBSegalExtensionValueOf (z : JBSegalExtensionOf) : ℝ :=
  z.w ((liftOfStrictSegal z.u z.v z.d₁ z.d₀ z.comp z.deg z.h).app (op ⦋2⦌₂) z.x)
noncomputable abbrev JBSegalExtensionBaseOf (z : JBSegalExtensionOf) : ℝ :=
  z.w (liftOfStrictSegal.f₂ z.u z.v z.d₁ z.d₀ z.h z.x)
noncomputable abbrev JBSegalExtensionTargetOf (z : JBSegalExtensionOf) : Prop :=
  SSet.Truncated.IsStrictSegal z.Y
noncomputable abbrev JBSegalExtensionVertexOf (z : JBSegalExtensionOf) : Prop :=
  ∀ x : z.X _⦋0⦌₂, (liftOfStrictSegal z.u z.v z.d₁ z.d₀ z.comp z.deg z.h).app (op ⦋0⦌₂) x = z.u x
noncomputable abbrev JBSegalExtensionEdgeOf (z : JBSegalExtensionOf) : Prop :=
  ∀ x : z.X _⦋1⦌₂, (liftOfStrictSegal z.u z.v z.d₁ z.d₀ z.comp z.deg z.h).app (op ⦋1⦌₂) x = z.v x
noncomputable abbrev JBSegalExtensionComponentOf (z : JBSegalExtensionOf) : Prop :=
  liftOfStrictSegal.app z.u z.v z.d₁ z.d₀ z.h (op ⦋2⦌₂) z.x = (liftOfStrictSegal.f₂ z.u z.v z.d₁ z.d₀ z.h z.x)
noncomputable abbrev JBSegalExtensionFirstOf (z : JBSegalExtensionOf) : Prop :=
  ((z.h.spineEquiv 2) (liftOfStrictSegal.f₂ z.u z.v z.d₁ z.d₀ z.h z.x)).arrow 0 = z.v (z.X.map (δ₂ 2).op z.x)
noncomputable abbrev JBSegalExtensionSecondOf (z : JBSegalExtensionOf) : Prop :=
  ((z.h.spineEquiv 2) (liftOfStrictSegal.f₂ z.u z.v z.d₁ z.d₀ z.h z.x)).arrow 1 = z.v (z.X.map (δ₂ 0).op z.x)
noncomputable abbrev JBSegalExtensionMiddleOf (z : JBSegalExtensionOf) : Prop :=
  z.v (z.X.map (δ₂ 1).op z.x) = z.Y.map (δ₂ 1).op (liftOfStrictSegal.f₂ z.u z.v z.d₁ z.d₀ z.h z.x)
noncomputable abbrev JBSegalExtensionNaturalOf (z : JBSegalExtensionOf) : Prop :=
  liftOfStrictSegal.naturalityProperty z.u z.v z.d₁ z.d₀ z.h = ⊤

end
section
open CategoryTheory CategoryTheory.Limits SSet
open SSet.Truncated.HomotopyCategory
open scoped Simplicial
structure JBNerveQuiverOf (C : Type) [SmallCategory C] where
  x : OneTruncation₂ ((SSet.truncation 2).obj (nerve C))
  y : OneTruncation₂ ((SSet.truncation 2).obj (nerve C))
  e : x ⟶ y
  G : C ⥤ C
  w : C → ℝ
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBNerveQuiverValueOf (z : JBNerveQuiverOf C) : ℝ :=
  z.w (OneTruncation₂.nerveEquiv ((OneTruncation₂.map ((SSet.truncation 2).map (nerveMap z.G))).obj z.x))
noncomputable abbrev JBNerveQuiverBaseOf (z : JBNerveQuiverOf C) : ℝ :=
  z.w (z.G.obj (OneTruncation₂.nerveEquiv z.x))
noncomputable abbrev JBNerveQuiverVertexOf (z : JBNerveQuiverOf C) : Prop :=
  OneTruncation₂.nerveEquiv.symm (OneTruncation₂.nerveEquiv z.x) = z.x
noncomputable abbrev JBNerveQuiverArrowOf (z : JBNerveQuiverOf C) : Prop :=
  OneTruncation₂.nerveHomEquiv.symm (OneTruncation₂.nerveHomEquiv z.e) = z.e
noncomputable abbrev JBNerveQuiverIdentityOf (z : JBNerveQuiverOf C) : Prop :=
  OneTruncation₂.nerveHomEquiv (𝟙rq z.x) = 𝟙 _
noncomputable abbrev JBNerveQuiverComparisonOf (z : JBNerveQuiverOf C) : Prop :=
  OneTruncation₂.ofNerve₂.natIso.hom.app (Cat.of C) = (OneTruncation₂.ofNerve₂ C).hom ∧ (OneTruncation₂.ofNerve₂ C).hom.obj z.x = OneTruncation₂.nerveEquiv z.x
noncomputable abbrev JBNerveQuiverUnderlyingOf (z : JBNerveQuiverOf C) : Prop :=
  (OneTruncation₂.ofNerve₂ C).hom.obj z.y = OneTruncation₂.nerveEquiv z.y
noncomputable abbrev JBNerveQuiverQuotientOf (z : JBNerveQuiverOf C) : Prop :=
  (quotientFunctor ((SSet.truncation 2).obj (nerve C))).obj (.mk z.x) = mk (V := ((SSet.truncation 2).obj (nerve C))) z.x
noncomputable abbrev JBNerveQuiverGeneratorOf (z : JBNerveQuiverOf C) : Prop :=
  (quotientFunctor ((SSet.truncation 2).obj (nerve C))).map (Cat.FreeRefl.homMk z.e) = homMk (V := ((SSet.truncation 2).obj (nerve C))) z.e

end
section
open CategoryTheory SimplicialObject.Truncated
open scoped Simplicial
open SSet.Truncated SSet.Truncated.HomotopyCategory
structure JBEdgeDescentOf (C : Type) [SmallCategory C] where
  X : SSet.Truncated.{0} 2
  x : X _⦋0⦌₂
  y : X _⦋0⦌₂
  e : Edge x y
  obj : X _⦋0⦌₂ → C
  arr : ∀ {a b : X _⦋0⦌₂}, Edge a b → (obj a ⟶ obj b)
  unit : ∀ a, arr (.id a) = 𝟙 _
  comp : ∀ {a b c : X _⦋0⦌₂} {f : Edge a b} {g : Edge b c} {h : Edge a c},
    Edge.CompStruct f g h → arr f ≫ arr g = arr h
  F : X.HomotopyCategory ⥤ C
  G : X.HomotopyCategory ⥤ C
  α : ∀ a : X _⦋0⦌₂, F.obj (mk a) ≅ G.obj (mk a)
  nat : ∀ ⦃a b : X _⦋0⦌₂⦄ (f : Edge a b), F.map (homMk f) ≫ (α b).hom = (α a).hom ≫ G.map (homMk f)
  w : C → ℝ
variable {C : Type} [SmallCategory C]
noncomputable abbrev JBEdgeDescentValueOf (z : JBEdgeDescentOf C) : ℝ :=
  z.w ((SSet.Truncated.HomotopyCategory.lift z.obj z.arr z.unit z.comp).obj (mk z.x))
noncomputable abbrev JBEdgeDescentBaseOf (z : JBEdgeDescentOf C) : ℝ :=
  z.w (z.obj z.x)
noncomputable abbrev JBEdgeDescentArrowOf (z : JBEdgeDescentOf C) : Prop :=
  (SSet.Truncated.HomotopyCategory.lift z.obj z.arr z.unit z.comp).map (homMk z.e) = z.arr z.e
noncomputable abbrev JBEdgeDescentNerveOf (z : JBEdgeDescentOf C) : Prop :=
  (SSet.Truncated.HomotopyCategory.functorEquiv (X := z.X) (C := C)).symm ((SSet.Truncated.HomotopyCategory.functorEquiv (X := z.X) (C := C)) (SSet.Truncated.HomotopyCategory.lift z.obj z.arr z.unit z.comp)) = (SSet.Truncated.HomotopyCategory.lift z.obj z.arr z.unit z.comp)
noncomputable abbrev JBEdgeDescentVertexOf (z : JBEdgeDescentOf C) : Prop :=
  (SSet.Truncated.HomotopyCategory.mkNatTrans (F := z.F) (G := z.G) (fun x ↦ (z.α x).hom) z.nat).app (mk z.x) = (z.α z.x).hom
noncomputable abbrev JBEdgeDescentForwardOf (z : JBEdgeDescentOf C) : Prop :=
  (SSet.Truncated.HomotopyCategory.mkNatIso (F := z.F) (G := z.G) z.α z.nat).hom = (SSet.Truncated.HomotopyCategory.mkNatTrans (F := z.F) (G := z.G) (fun x ↦ (z.α x).hom) z.nat)
noncomputable abbrev JBEdgeDescentInverseOf (z : JBEdgeDescentOf C) : Prop :=
  (SSet.Truncated.HomotopyCategory.mkNatIso (F := z.F) (G := z.G) z.α z.nat).inv.app (mk z.y) = (z.α z.y).inv
noncomputable abbrev JBEdgeDescentNaturalOf (z : JBEdgeDescentOf C) : Prop :=
  z.F.map (homMk z.e) ≫ (SSet.Truncated.HomotopyCategory.mkNatIso (F := z.F) (G := z.G) z.α z.nat).hom.app (mk z.y) = (SSet.Truncated.HomotopyCategory.mkNatIso (F := z.F) (G := z.G) z.α z.nat).hom.app (mk z.x) ≫ z.G.map (homMk z.e)

end
section SetsAsPartialObjects
open CategoryTheory CategoryTheory.Limits Opposite
unseal JFSetCatOf in
open Classical in
noncomputable abbrev JFSePaObQObjectOf (S : JFSetCatOf) : JCPartialFunOf := PartialFun.of S
unseal JFSetCatOf in
open Classical in
noncomputable abbrev JFSePaObQImageOf (S : JFSetCatOf) : JCPartialFunOf := typeToPartialFun.obj S
end SetsAsPartialObjects
section CategoricalPairCarriers
open CategoryTheory CategoryTheory.Limits Opposite
unseal JFSetCatOf in
open Classical in
noncomputable abbrev JFCtPaCrQProductVertexOf (S : JFSetCatOf) (T : JFSetCatOf) : JFSetCatOf := (CategoryTheory.Limits.Types.binaryProductCone S T).pt
unseal JFSetCatOf in
open Classical in
noncomputable abbrev JFCtPaCrQProductOf (S : JFSetCatOf) (T : JFSetCatOf) : JFSetCatOf := S × T
unseal JFSetCatOf in
open Classical in
noncomputable abbrev JFCtPaCrQSumVertexOf (S : JFSetCatOf) (T : JFSetCatOf) : JFSetCatOf := (CategoryTheory.Limits.Types.binaryCoproductCocone S T).pt
unseal JFSetCatOf in
open Classical in
noncomputable abbrev JFCtPaCrQSumOf (S : JFSetCatOf) (T : JFSetCatOf) : JFSetCatOf := S ⊕ T
end CategoricalPairCarriers
section QuotientMorphismDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuMoDsQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  R : HomRel C
  [pre : HomRel.IsStableUnderPrecomp R]
  [post : HomRel.IsStableUnderPostcomp R]
  X : C
  Y : C
  f : X ⟶ Y
  g : X ⟶ Y
  h : R f g
abbrev JFQuMoDsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuMoDsQData C
open Classical in
noncomputable abbrev JFQuMoDsQDescendsOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuMoDsQInputOf C) : Prop := letI := S.pre; letI := S.post; MorphismProperty.HasQuotient S.W S.R
open Classical in
noncomputable abbrev JFQuMoDsQStableOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuMoDsQInputOf C) : Prop := S.W S.f ↔ S.W S.g
end QuotientMorphismDescent
section BiconeFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBcFnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  [x : HasZeroMorphisms A]
  [y : HasZeroMorphisms C]
  F : A ⥤ C
  [h : F.PreservesZeroMorphisms]
  I : Type
  P : I → A
  b : Bicone P
  i : I
abbrev JFBcFnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBcFnVlQData C
open Classical in
noncomputable abbrev JFBcFnVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBcFnVlQInputOf C) : Prop := letI := S.x; letI := S.y; letI := S.h; let b := S.F.mapBicone S.b; b.π S.i = S.F.map (S.b.π S.i) ∧ b.ι S.i = S.F.map (S.b.ι S.i)
end BiconeFunctorValues
section LocalisedBraidingComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLcBrCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  W : MorphismProperty C
  [w : W.IsMonoidal]
  D : Cat.{0,0}
  L : C ⥤ D
  [h : L.IsLocalization W]
  u : D
  e : L.obj (MonoidalCategoryStruct.tensorUnit C) ≅ u
  X : C
  Y : C
abbrev JFLcBrCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLcBrCpQData C
open Classical in
noncomputable abbrev JFLcBrCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLcBrCpQInputOf C) : Prop := letI := S.m; letI := S.b; letI := S.w; letI := S.h; let F := Localization.Monoidal.toMonoidalCategory S.L S.W S.e; ((Localization.Monoidal.braidingNatIso S.L S.W S.e).hom.app (F.obj S.X)).app (F.obj S.Y) = Functor.LaxMonoidal.μ F S.X S.Y ≫ F.map (BraidedCategory.braiding S.X S.Y).hom ≫ Functor.OplaxMonoidal.δ F S.Y S.X
end LocalisedBraidingComponents
section ConjugatingAutomorphisms
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCnAuVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  e : X ≅ Y
  a : Aut X
abbrev JFCnAuVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCnAuVlQData C
open Classical in
noncomputable abbrev JFCnAuVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnAuVlQInputOf C) : S.Y ⟶ S.Y := (S.e.conjAut S.a).hom
open Classical in
noncomputable abbrev JFCnAuVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCnAuVlQInputOf C) : S.Y ⟶ S.Y := S.e.conj S.a.hom
end ConjugatingAutomorphisms
section IdentityTwoAdjunctions
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFIdBiAdQTrivialOf {C : Type} [Leanify.Types.SmallBicategory C] (S : C) : Prop := (Bicategory.Adjunction.id S).unit ≫ (Bicategory.Adjunction.id S).counit = 𝟙 _
end IdentityTwoAdjunctions
section BicategoryRetractInclusions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiReInQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : Pseudofunctor C D
  a : C
  b : C
  c : C
  d : C
  f : a ⟶ b
  g : c ⟶ d
  r : Bicategory.RetractArrow₁ f g
abbrev JFBiReInQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiReInQData C
open Classical in
noncomputable abbrev JFBiReInQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiReInQInputOf C) : Prop := letI := S.h; (S.r.map S.F).i₁ = S.F.map S.r.i₁ ∧ (S.r.map S.F).i₂ = S.F.map S.r.i₂
end BicategoryRetractInclusions
section FreePathInclusionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrPaIvQData (C : Type) [Leanify.Types.SmallQuiver C] where
  a : C
  b : C
  p : Quiver.Path a b
abbrev JFFrPaIvQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrPaIvQData C
open Classical in
noncomputable abbrev JFFrPaIvQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrPaIvQInputOf C) : Prop := (FreeBicategory.preinclusion C).map (X := ⟨S.a⟩) (Y := ⟨S.b⟩) ⟨S.p⟩ = FreeBicategory.inclusionPathAux S.p
end FreePathInclusionValues
section LeftExtensionBaseChangeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLfExBcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  L : A ⥤ B
  G : B ⥤ D
  K : A ⥤ D
  F : A ⥤ C
  α : K ⟶ L ⋙ G
  E : K.LeftExtension F
  X : B
abbrev JFLfExBcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLfExBcQData C
open Classical in
noncomputable abbrev JFLfExBcQChangedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfExBcQInputOf C) : C := ((Functor.LeftExtension.postcomp₁ (L := S.L) (L' := S.K) S.G S.α S.F).obj S.E).right.obj S.X
open Classical in
noncomputable abbrev JFLfExBcQComposedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLfExBcQInputOf C) : C := S.E.right.obj (S.G.obj S.X)
end LeftExtensionBaseChangeValues
section RightExtensionBaseChangeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRtExBcQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  L : A ⥤ B
  G : B ⥤ D
  K : A ⥤ D
  F : A ⥤ C
  α : L ⋙ G ⟶ K
  E : K.RightExtension F
  X : B
abbrev JFRtExBcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRtExBcQData C
open Classical in
noncomputable abbrev JFRtExBcQChangedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtExBcQInputOf C) : C := ((Functor.RightExtension.postcomp₁ (L := S.L) (L' := S.K) S.G S.α S.F).obj S.E).left.obj S.X
open Classical in
noncomputable abbrev JFRtExBcQComposedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRtExBcQInputOf C) : C := S.E.left.obj (S.G.obj S.X)
end RightExtensionBaseChangeValues
section ComposedLeftExtensions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCpLfExQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  D : Cat.{0,0}
  U : A ⥤ B
  V : B ⥤ D
  F : A ⥤ C
  G : B ⥤ C
  α : F ⟶ U ⋙ G
  E : V.LeftExtension G
abbrev JFCpLfExQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCpLfExQData C
open Classical in
noncomputable abbrev JFCpLfExQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCpLfExQInputOf C) : Prop := ((Functor.LeftExtension.precomp₂ (L := S.U) (F₁ := S.G) S.V S.α).obj S.E).right = S.E.right
end ComposedLeftExtensions
section BraidedFanProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBrFaPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  c : BinaryFan X Y
  d : BinaryFan Y X
  h : IsLimit c
  k : IsLimit d
abbrev JFBrFaPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBrFaPrQData C
open Classical in
noncomputable abbrev JFBrFaPrQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBrFaPrQInputOf C) : S.c.pt ⟶ S.Y := (BinaryFan.braiding S.h S.k).hom ≫ S.d.fst
open Classical in
noncomputable abbrev JFBrFaPrQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBrFaPrQInputOf C) : S.c.pt ⟶ S.Y := S.c.snd
end BraidedFanProjections
section CommaFibreOverValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmFbOvQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ C
  G : B ⥤ C
  X : A
  Z : CostructuredArrow (Comma.fst F G) X
abbrev JFCmFbOvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmFbOvQData C
open Classical in
noncomputable abbrev JFCmFbOvQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmFbOvQInputOf C) : S.F.obj S.Z.left.left ⟶ S.G.obj S.Z.left.right := ((CostructuredArrow.ofCommaFstEquivalenceFunctor S.F S.G S.X).obj S.Z).hom
open Classical in
noncomputable abbrev JFCmFbOvQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmFbOvQInputOf C) : S.F.obj S.Z.left.left ⟶ S.G.obj S.Z.left.right := S.Z.left.hom
end CommaFibreOverValues
section CommaFibreUnderValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmFbUnQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  B : Cat.{0,0}
  F : A ⥤ C
  G : B ⥤ C
  X : A
  Z : StructuredArrow X (Comma.fst F G)
abbrev JFCmFbUnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmFbUnQData C
open Classical in
noncomputable abbrev JFCmFbUnQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmFbUnQInputOf C) : S.F.obj S.Z.right.left ⟶ S.G.obj S.Z.right.right := ((StructuredArrow.ofCommaSndEquivalenceFunctor S.F S.G S.X).obj S.Z).hom
open Classical in
noncomputable abbrev JFCmFbUnQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmFbUnQInputOf C) : S.F.obj S.Z.right.left ⟶ S.G.obj S.Z.right.right := S.Z.right.hom
end CommaFibreUnderValues
section ExactFunctorForgetfulSquares
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFExFuFgQViaLeftOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFFnExactFunctorOf C D) : Prop := (LeftExactFunctor.forget C D).obj ((LeftExactFunctor.ofExact C D).obj S) = (ExactFunctor.forget C D).obj S
open Classical in
noncomputable abbrev JFExFuFgQViaRightOf {C D : Type} [Leanify.Types.SmallCategory C] [Leanify.Types.SmallCategory D] (S : JFFnExactFunctorOf C D) : Prop := (RightExactFunctor.forget C D).obj ((RightExactFunctor.ofExact C D).obj S) = (ExactFunctor.forget C D).obj S
end ExactFunctorForgetfulSquares
section TerminalSliceInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTmSlIvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  h : IsTerminal X
  e : X ≅ Y
abbrev JFTmSlIvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTmSlIvQData C
open Classical in
noncomputable abbrev JFTmSlIvQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTmSlIvQInputOf C) : S.Z ⟶ S.Y := ((Over.equivalenceOfIsTerminal (S.h.ofIso S.e)).inverse.obj S.Z).hom
open Classical in
noncomputable abbrev JFTmSlIvQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTmSlIvQInputOf C) : S.Z ⟶ S.Y := (S.h.ofIso S.e).from S.Z
end TerminalSliceInverses
section InitialCosliceInverses
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCsIvQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  h : IsInitial X
  e : X ≅ Y
abbrev JFInCsIvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCsIvQData C
open Classical in
noncomputable abbrev JFInCsIvQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCsIvQInputOf C) : S.Y ⟶ S.Z := ((Under.equivalenceOfIsInitial (S.h.ofIso S.e)).inverse.obj S.Z).hom
open Classical in
noncomputable abbrev JFInCsIvQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCsIvQInputOf C) : S.Y ⟶ S.Z := (S.h.ofIso S.e).to S.Z
end InitialCosliceInverses
section MonoOverLiftedArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoOvLaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  f : MonoOver X
  g : MonoOver X
  e : f.obj.left ≅ g.obj.left
  h : e.hom ≫ g.arrow = f.arrow
abbrev JFMoOvLaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoOvLaQData C
open Classical in
noncomputable abbrev JFMoOvLaQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoOvLaQInputOf C) : S.f.obj.left ⟶ S.g.obj.left := (MonoOver.isoMk (f := S.f) (g := S.g) S.e S.h).hom.hom.left
open Classical in
noncomputable abbrev JFMoOvLaQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoOvLaQInputOf C) : S.f.obj.left ⟶ S.g.obj.left := S.e.hom
end MonoOverLiftedArrows
section ImageFactorizationLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFImFcLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  [h : HasImage f]
abbrev JFImFcLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFImFcLgQData C
open Classical in
noncomputable abbrev JFImFcLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImFcLgQInputOf C) : Prop := letI := S.h; (Image.monoFactorisation S.f).m = image.ι S.f ∧ (Image.monoFactorisation S.f).e ≫ image.ι S.f = S.f
end ImageFactorizationLegs
section FormalCoproductComparisons
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFFoCoCpQCommutingOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFormalSumOf C) : Prop := FormalCoproduct.coproductIsoSelf S = FormalCoproduct.coproductIsoCofanPt S.I S.toFun ≪≫ FormalCoproduct.cofanPtIsoSelf S
end FormalCoproductComparisons
section CoforkUniversalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCfUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Y
  c : Cofork f g
  h : IsColimit c
  u : c.pt ⟶ Z
abbrev JFCfUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCfUnVlQData C
open Classical in
noncomputable abbrev JFCfUnVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfUnVlQInputOf C) : S.Y ⟶ S.Z := (Cofork.IsColimit.homIso S.h S.Z S.u).1
open Classical in
noncomputable abbrev JFCfUnVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCfUnVlQInputOf C) : S.Y ⟶ S.Z := S.c.π ≫ S.u
end CoforkUniversalValues
section ForkUniversalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrUnVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Y
  c : Fork f g
  h : IsLimit c
  u : Z ⟶ c.pt
abbrev JFFrUnVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrUnVlQData C
open Classical in
noncomputable abbrev JFFrUnVlQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrUnVlQInputOf C) : S.Z ⟶ S.X := (Fork.IsLimit.homIso S.h S.Z S.u).1
open Classical in
noncomputable abbrev JFFrUnVlQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrUnVlQInputOf C) : S.Z ⟶ S.X := S.u ≫ S.c.ι
end ForkUniversalValues
section FractionInverseRepresentatives
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrInRpQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  [h : W.HasLeftCalculusOfFractions]
  X : C
  Y : C
  s : X ⟶ Y
  hs : W s
abbrev JFFrInRpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrInRpQData C
open Classical in
noncomputable abbrev JFFrInRpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrInRpQInputOf C) : Prop := letI := S.h; MorphismProperty.LeftFraction.Localization.Qinv S.s S.hs = MorphismProperty.LeftFraction.Localization.homMk (MorphismProperty.LeftFraction.ofInv S.s S.hs)
end FractionInverseRepresentatives
section RightInverseDenominators
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiInDnQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  s : X ⟶ Y
  hs : W s
abbrev JFRiInDnQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiInDnQData C
open Classical in
noncomputable abbrev JFRiInDnQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiInDnQInputOf C) : Prop := (MorphismProperty.RightFraction.ofInv S.s S.hs).s = S.s
end RightInverseDenominators
section HypercoverRefinementComposites
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyRfCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  F : PreZeroHypercover.{0} X
  G : PreZeroHypercover.{0} X
  f : E.Hom F
  g : F.Hom G
  i : E.I₀
abbrev JFHyRfCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyRfCpQData C
open Classical in
noncomputable abbrev JFHyRfCpQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyRfCpQInputOf C) : S.E.X S.i ⟶ S.G.X (S.g.s₀ (S.f.s₀ S.i)) := (PreZeroHypercover.Hom.comp S.f S.g).h₀ S.i
open Classical in
noncomputable abbrev JFHyRfCpQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyRfCpQInputOf C) : S.E.X S.i ⟶ S.G.X (S.g.s₀ (S.f.s₀ S.i)) := S.f.h₀ S.i ≫ S.g.h₀ (S.f.s₀ S.i)
end HypercoverRefinementComposites
section TrivialHypercoverValues
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFTrHyVlQOverlapOf {C : Type} [Leanify.Types.SmallCategory C] (S : C) : C := (PreOneHypercover.trivial.{0} S).Y (i₁ := PUnit.unit) (i₂ := PUnit.unit) PUnit.unit
open Classical in
noncomputable abbrev JFTrHyVlQComponentOf {C : Type} [Leanify.Types.SmallCategory C] (S : C) : C := (PreOneHypercover.trivial.{0} S).X PUnit.unit
end TrivialHypercoverValues
section SaturationPreservesComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSaPrCoQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  [h : E.HasPullbacks]
  i : E.I₀
abbrev JFSaPrCoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSaPrCoQData C
open Classical in
noncomputable abbrev JFSaPrCoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSaPrCoQInputOf C) : Prop := letI := S.h; (PreZeroHypercover.toSaturateOfHasPullbacks S.E).h₀ S.i = 𝟙 _
end SaturationPreservesComponents
section RefinementIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRfIsVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  s₀ : E.I₀ ≃ F.I₀
  h₀ : (i : E.I₀) → E.X i ≅ F.X (s₀ i)
  s₁ : ∀ ⦃i j : E.I₀⦄, E.I₁ i j ≃ F.I₁ (s₀ i) (s₀ j)
  h₁ : ∀ ⦃i j : E.I₀⦄ (k : E.I₁ i j), E.Y k ≅ F.Y (s₁ k)
  w : ∀ i, (h₀ i).hom ≫ F.f (s₀ i) = E.f i
  u : ∀ ⦃i j : E.I₀⦄ (k : E.I₁ i j), (h₁ k).hom ≫ F.p₁ _ = E.p₁ _ ≫ (h₀ i).hom
  v : ∀ ⦃i j : E.I₀⦄ (k : E.I₁ i j), (h₁ k).hom ≫ F.p₂ _ = E.p₂ _ ≫ (h₀ j).hom
abbrev JFRfIsVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRfIsVlQData C
open Classical in
noncomputable abbrev JFRfIsVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRfIsVlQInputOf C) : Prop := (PreOneHypercover.isoMk (E := S.E) (F := S.F) S.s₀ S.h₀ S.s₁ S.h₁ S.w S.u S.v).hom.toHom = (PreZeroHypercover.isoMk (E := S.E.toPreZeroHypercover) (F := S.F.toPreZeroHypercover) S.s₀ S.h₀ S.w).hom
end RefinementIsomorphismValues
section ChosenProductTensors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChPrTeQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ∀ X Y : C, LimitCone (pair X Y)
  X : C
  Y : C
abbrev JFChPrTeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChPrTeQData C
open Classical in
noncomputable abbrev JFChPrTeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChPrTeQInputOf C) : Prop := CartesianMonoidalCategory.ofChosenFiniteProducts.tensorHom S.P (𝟙 S.X) (𝟙 S.Y) = 𝟙 (CartesianMonoidalCategory.ofChosenFiniteProducts.tensorObj S.P S.X S.Y)
end ChosenProductTensors
section UnderlyingEnrichedCells
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnEnCeQData (C : Type) [Leanify.Types.SmallCategory C] where
  [e : EnrichedOrdinaryCategory Cat.{0,0} C]
  a : CatEnrichedOrdinary C
  b : CatEnrichedOrdinary C
  f : a ⟶ b
  g : a ⟶ b
  h : f ⟶ g
abbrev JFUnEnCeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnEnCeQData C
open Classical in
noncomputable abbrev JFUnEnCeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnEnCeQInputOf C) : Prop := letI := S.e; CatEnrichedOrdinary.Hom.mk (f := S.f) (g := S.g) (CatEnrichedOrdinary.Hom.base S.h) = S.h
end UnderlyingEnrichedCells
section LeibnizPushoutSymmetries
open CategoryTheory CategoryTheory.Limits Opposite
open Classical in
noncomputable abbrev JFLbPsSyQSymmetricOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnPushoutOf C) : Prop := let d := S.2.2.2.2.2.2.2.2.2; d.flip.ι = d.ι
end LeibnizPushoutSymmetries
section BraidedPointFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBrPtFvQData (C : Type) [Leanify.Types.SmallCategory C] where
  [m : MonoidalCategory C]
  [b : BraidedCategory C]
  M : CategoryTheory.CommMon C
abbrev JFBrPtFvQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBrPtFvQData C
open Classical in
noncomputable abbrev JFBrPtFvQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBrPtFvQInputOf C) : Prop := letI := S.m; letI := S.b; (CategoryTheory.CommMon.EquivLaxBraidedFunctorPUnit.commMonToLaxBraidedObj.{0,0,0} S.M).obj ⟨PUnit.unit⟩ = S.M.X
end BraidedPointFunctorValues
section ConcreteRepresentationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoRpVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  A : D → Type
  B : D → D → Type
  [h : ∀ X Y, FunLike (B X Y) (A X) (A Y)]
  [c : ConcreteCategory D B]
  F : Cᵒᵖ ⥤ D
  X : C
  Y : C
  Z : C
  a : (F ⋙ forget D).RepresentableBy Z
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFCoRpVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoRpVlQData C
open Classical in
noncomputable abbrev JFCoRpVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoRpVlQInputOf C) : Prop := letI := S.h; letI := S.c; S.a.homEquiv' (S.f ≫ S.g) = S.F.map S.f.op (S.a.homEquiv' S.g)
end ConcreteRepresentationValues
section MayerVietorisPullbacks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMvShPbQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : HasWeakSheafify J (Type 0)]
  D : Cat.{0,0}
  Q : J.MayerVietorisSquare
  F : Sheaf J D
abbrev JFMvShPbQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMvShPbQData C
open Classical in
noncomputable abbrev JFMvShPbQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMvShPbQInputOf C) : Prop := letI := S.h; S.Q.SheafCondition S.F.obj
end MayerVietorisPullbacks
section RestrictedPresieveValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRsPrVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : C
  Y : C
  R : Presieve X
  T : Presieve X
  h : R ≤ T
  x : Presieve.FamilyOfElements P T
  f : Y ⟶ X
  hf : R f
abbrev JFRsPrVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRsPrVlQData C
open Classical in
noncomputable abbrev JFRsPrVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRsPrVlQInputOf C) : Prop := Presieve.FamilyOfElements.restrict S.h S.x S.f S.hf = S.x S.f (S.h _ _ S.hf)
end RestrictedPresieveValues
section EqualizerSieveValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEqSvVlQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : X ⟶ Y
  h : Z ⟶ X
abbrev JFEqSvVlQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEqSvVlQData C
open Classical in
noncomputable abbrev JFEqSvVlQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEqSvVlQInputOf C) : Prop := Sieve.equalizer S.f S.g S.h ↔ S.h ≫ S.f = S.h ≫ S.g
end EqualizerSieveValues
section SubobjectFunctorDescent
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuFuDsQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  X : C
  Y : D
  F : MonoOver X ⥤ MonoOver Y
  G : MonoOver X ⥤ MonoOver Y
  e : F ≅ G
abbrev JFSuFuDsQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuFuDsQData C
open Classical in
noncomputable abbrev JFSuFuDsQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuFuDsQInputOf C) : Prop := Subobject.lower S.F = Subobject.lower S.G
end SubobjectFunctorDescent
section JoinIdentityComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFJoIdCpQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Cat.{0,0}
  X : Join C D
abbrev JFJoIdCpQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFJoIdCpQData C
open Classical in
noncomputable abbrev JFJoIdCpQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFJoIdCpQInputOf C) : Prop := (Join.mapPairId (C := C) (D := S.D)).hom.app S.X ≫ (Join.mapPairId (C := C) (D := S.D)).inv.app S.X = 𝟙 _
end JoinIdentityComponents
section BicategorySectionProjections
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiSePrQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  X : C
  Y : D
abbrev JFBiSePrQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiSePrQData C
open Classical in
noncomputable abbrev JFBiSePrQLeftOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiSePrQInputOf C) : C := letI := S.h; (Bicategory.Prod.fst C S.D).obj ((Bicategory.Prod.sectL C S.Y).obj S.X)
open Classical in
noncomputable abbrev JFBiSePrQRightOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiSePrQInputOf C) : C := letI := S.h; (Bicategory.Prod.snd S.D C).obj ((Bicategory.Prod.sectR S.Y C).obj S.X)
open Classical in
noncomputable abbrev JFBiSePrQSwapOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiSePrQInputOf C) : C := letI := S.h; (Bicategory.Prod.snd S.D C).obj ((Bicategory.Prod.swap C S.D).obj ((Bicategory.Prod.sectL C S.Y).obj S.X))
open Classical in
noncomputable abbrev JFBiSePrQOriginalOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiSePrQInputOf C) : C := S.X
end BicategorySectionProjections
section MonoidActionFunctorImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoAcFiQData (C : Type) [Leanify.Types.SmallCategory C] where
  M : Type
  [h : Monoid M]
  X : C
  ρ : M →* CategoryTheory.End X
  m : M
abbrev JFMoAcFiQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoAcFiQData C
open Classical in
noncomputable abbrev JFMoAcFiQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoAcFiQInputOf C) : S.X ⟶ S.X := letI := S.h; (SingleObj.functor S.ρ).map (SingleObj.toEnd S.M S.m)
open Classical in
noncomputable abbrev JFMoAcFiQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoAcFiQInputOf C) : S.X ⟶ S.X := letI := S.h; S.ρ S.m
end MonoidActionFunctorImages
section HypercoverCylinderObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyCyObQData (C : Type) [Leanify.Types.SmallCategory C] where
  [h : HasPullbacks C]
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E.Hom F
  g : E.Hom F
  i : E.I₀
  k : F.I₁ (f.s₀ i) (g.s₀ i)
abbrev JFHyCyObQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyCyObQData C
open Classical in
noncomputable abbrev JFHyCyObQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyCyObQInputOf C) : Prop := letI := S.h; PreOneHypercover.cylinderX S.f S.g S.k = pullback (pullback.lift (S.f.h₀ S.i) (S.g.h₀ S.i) (by simp)) (S.F.toPullback S.k)
end HypercoverCylinderObjects
section TransportedPseudofunctorUnits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrPsUnQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [h : Bicategory.{0,0} D]
  F : Pseudofunctor C D
  a : C
  f : a ⟶ a
  e : f = 𝟙 a
abbrev JFTrPsUnQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFTrPsUnQData C
open Classical in
noncomputable abbrev JFTrPsUnQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFTrPsUnQInputOf C) : Prop := letI := S.h; S.F.mapId' S.f S.e = S.F.map₂Iso (eqToIso S.e) ≪≫ S.F.mapId S.a
end TransportedPseudofunctorUnits
section MarkedBiproductLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaBpLgQData (C : Type) [Leanify.Types.SmallCategory C] where
  [z : HasZeroMorphisms C]
  I : Type
  F : I → C
  [h : HasBiproduct F]
  i : I
abbrev JFMaBpLgQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaBpLgQData C
open Classical in
noncomputable abbrev JFMaBpLgQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaBpLgQInputOf C) : Prop := letI := S.z; letI := S.h; (biproduct.bicone S.F).π S.i = biproduct.π S.F S.i ∧ (biproduct.bicone S.F).ι S.i = biproduct.ι S.F S.i
end MarkedBiproductLegs
section AdditiveMatrixPresentations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdMtPrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Cat.{0,0}
  [x : Preadditive A]
  [y : Preadditive C]
  F : Mat_ A ⥤ C
  [h : F.Additive]
  M : Mat_ A
abbrev JFAdMtPrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdMtPrQData C
open Classical in
noncomputable abbrev JFAdMtPrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdMtPrQInputOf C) : Prop := letI := S.x; letI := S.y; letI := S.h; (Mat_.additiveObjIsoBiproduct S.F S.M).hom ≫ (Mat_.additiveObjIsoBiproduct S.F S.M).inv = 𝟙 (S.F.obj S.M)
end AdditiveMatrixPresentations
section ShiftIndexTransport
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShIxTrQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  B : Type
  [x : AddMonoid A]
  [y : AddMonoid B]
  [h : HasShift C B]
  f : A →+ B
  a : A
  b : B
  e : b = f a
abbrev JFShIxTrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShIxTrQData C
open Classical in
noncomputable abbrev JFShIxTrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShIxTrQInputOf C) : Prop := letI := S.x; letI := S.y; letI := S.h; pullbackShiftIso C S.f S.a S.b S.e = eqToIso (congrArg (shiftFunctor C) S.e.symm)
end ShiftIndexTransport
section OppositeShiftedArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpShRcQData (C : Type) [Leanify.Types.SmallCategory C] where
  [s : HasShift C ℤ]
  X : C
  Y : C
  n : ℤ
  a : ℤ
  b : ℤ
  e : n + a = b
  f : ShiftedHom X Y b
abbrev JFOpShRcQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOpShRcQData C
open Classical in
noncomputable abbrev JFOpShRcQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOpShRcQInputOf C) : Prop := letI := S.s; let e := ShiftedHom.opEquiv' (X := S.X) (Y := S.Y) S.n S.a S.b S.e; e.symm (e S.f) = S.f
end OppositeShiftedArrowRecovery

section
open CategoryTheory ProfiniteGrp.ProfiniteCompletion
structure JBFiniteCompletionOf where
  G : GrpCat.{0}
  P : ProfiniteGrp.{0}
  f : G ⟶ (forget₂ ProfiniteGrp GrpCat).obj P
  H : OpenNormalSubgroup P
  x : G
  w : completion G → ℝ
noncomputable abbrev JBFiniteCompletionWeightOf (z : JBFiniteCompletionOf) : ℝ :=
  z.w (etaFn z.G z.x)
noncomputable abbrev JBFiniteCompletionEdgeOf (z : JBFiniteCompletionOf) : ℝ :=
  z.w (eta z.G z.x)
noncomputable abbrev JBFiniteCompletionDenseOf (z : JBFiniteCompletionOf) : Prop :=
  DenseRange (etaFn z.G)
noncomputable abbrev JBFiniteCompletionLimitOf (z : JBFiniteCompletionOf) : Prop :=
  completion z.G = ProfiniteGrp.limit (diagram z.G)
noncomputable abbrev JBFiniteCompletionDiagramOf (z : JBFiniteCompletionOf) : Prop :=
  diagram z.G = finiteGrpDiagram z.G ⋙ forget₂ FiniteGrp ProfiniteGrp
noncomputable abbrev JBFiniteCompletionPreimageOf (z : JBFiniteCompletionOf) : Prop :=
  z.x ∈ preimage z.f z.H ↔ z.f z.x ∈ z.H
noncomputable abbrev JBFiniteCompletionIndexOf (z : JBFiniteCompletionOf) : Prop :=
  z.H.toFiniteIndexNormalSubgroup.toSubgroup = z.H.toSubgroup
noncomputable abbrev JBFiniteCompletionReflectOf (z : JBFiniteCompletionOf) : Prop :=
  Function.Injective (OpenNormalSubgroup.toFiniteIndexNormalSubgroup (G := z.P))
noncomputable abbrev JBFiniteCompletionQuotOf (z : JBFiniteCompletionOf) : Prop :=
  quotientMap z.f z.H (QuotientGroup.mk z.x) = QuotientGroup.mk (z.f z.x)

end
section
open CategoryTheory ProfiniteAddGrp.ProfiniteCompletion
structure JBAddFiniteCompletionOf where
  G : AddGrpCat.{0}
  P : ProfiniteAddGrp.{0}
  f : G ⟶ (forget₂ ProfiniteAddGrp AddGrpCat).obj P
  H : OpenNormalAddSubgroup P
  x : G
  w : completion G → ℝ
noncomputable abbrev JBAddFiniteCompletionWeightOf (z : JBAddFiniteCompletionOf) : ℝ :=
  z.w (etaFn z.G z.x)
noncomputable abbrev JBAddFiniteCompletionEdgeOf (z : JBAddFiniteCompletionOf) : ℝ :=
  z.w (eta z.G z.x)
noncomputable abbrev JBAddFiniteCompletionDenseOf (z : JBAddFiniteCompletionOf) : Prop :=
  DenseRange (etaFn z.G)
noncomputable abbrev JBAddFiniteCompletionLimitOf (z : JBAddFiniteCompletionOf) : Prop :=
  completion z.G = ProfiniteAddGrp.limit (diagram z.G)
noncomputable abbrev JBAddFiniteCompletionDiagramOf (z : JBAddFiniteCompletionOf) : Prop :=
  diagram z.G = finiteAddGrpDiagram z.G ⋙ forget₂ FiniteAddGrp ProfiniteAddGrp
noncomputable abbrev JBAddFiniteCompletionPreimageOf (z : JBAddFiniteCompletionOf) : Prop :=
  z.x ∈ preimage z.f z.H ↔ z.f z.x ∈ z.H
noncomputable abbrev JBAddFiniteCompletionIndexOf (z : JBAddFiniteCompletionOf) : Prop :=
  z.H.toFiniteIndexNormalAddSubgroup.toAddSubgroup = z.H.toAddSubgroup
noncomputable abbrev JBAddFiniteCompletionReflectOf (z : JBAddFiniteCompletionOf) : Prop :=
  Function.Injective (OpenNormalAddSubgroup.toFiniteIndexNormalAddSubgroup (G := z.P))
noncomputable abbrev JBAddFiniteCompletionQuotOf (z : JBAddFiniteCompletionOf) : Prop :=
  quotientMap z.f z.H (QuotientAddGroup.mk z.x) = QuotientAddGroup.mk (z.f z.x)

end
section
structure JBCompletionPairOf (X : Type) [UniformSpace X] where
  A : AbstractCompletion.{0} X
  B : AbstractCompletion.{0} X
  e : X ≃ᵤ X
  x : X
  y : X
  w : X → ℝ
  hw : UniformContinuous w
  f : X → X → X
  hf : UniformContinuous₂ f
  g : X → X → ℝ
  hg : UniformContinuous₂ g
variable {X : Type} [UniformSpace X]
noncomputable abbrev JBCompletionPairValueOf (z : JBCompletionPairOf X) : ℝ :=
  z.A.extend z.w (z.A.coe z.x)
noncomputable abbrev JBCompletionPairBaseOf (z : JBCompletionPairOf X) : ℝ :=
  z.w z.x
noncomputable abbrev JBCompletionPairComparisonOf (z : JBCompletionPairOf X) : Prop :=
  z.A.compare z.B (z.A.coe z.x) = z.B.coe z.x
noncomputable abbrev JBCompletionPairInverseOf (z : JBCompletionPairOf X) : Prop :=
  let _ := z.A.uniformStruct
  let _ := z.B.uniformStruct
  (z.A.compareEquiv z.B).symm (z.B.coe z.y) = z.A.coe z.y
noncomputable abbrev JBCompletionPairMapOf (z : JBCompletionPairOf X) : Prop :=
  z.A.map z.B z.e (z.A.coe z.x) = z.B.coe (z.e z.x)
noncomputable abbrev JBCompletionPairEquivOf (z : JBCompletionPairOf X) : Prop :=
  z.A.mapEquiv z.B z.e (z.A.coe z.y) = z.B.coe (z.e z.y)
noncomputable abbrev JBCompletionPairBinaryOf (z : JBCompletionPairOf X) : ℝ :=
  z.A.extend₂ z.B z.g (z.A.coe z.x) (z.B.coe z.y)
noncomputable abbrev JBCompletionPairOriginalOf (z : JBCompletionPairOf X) : ℝ :=
  z.g z.x z.y
noncomputable abbrev JBCompletionPairProductOf (z : JBCompletionPairOf X) : Prop :=
  (z.A.prod z.B).coe (z.x,z.y) = (z.A.coe z.x, z.B.coe z.y)
noncomputable abbrev JBCompletionPairOperationOf (z : JBCompletionPairOf X) : Prop :=
  z.A.map₂ z.B z.A z.f (z.A.coe z.x) (z.B.coe z.y) = z.A.coe (z.f z.x z.y)

end
section
open scoped Uniformity UniformConvergence
structure JBUniformEvaluationOf (X : Type) where
  S : Set (Set X)
  hu : Set.univ ∈ S
  e : X ≃ X
  hi : ∀ t ∈ S, e '' t ∈ S
  hp : ∀ t ∈ S, e ⁻¹' t ∈ S
  u : ℝ ≃ᵤ ℝ
  f : X → ℝ
  g : X → ℝ
  x : X
  V : Set (ℝ × ℝ)
  hV : V ∈ 𝓤 ℝ
variable {X : Type}
noncomputable abbrev JBUniformEvaluationValueOf (z : JBUniformEvaluationOf X) : ℝ :=
  UniformOnFun.toFun z.S (UniformOnFun.congrRight z.u (UniformOnFun.ofFun z.S z.f)) z.x
noncomputable abbrev JBUniformEvaluationBaseOf (z : JBUniformEvaluationOf X) : ℝ :=
  z.u (z.f z.x)
noncomputable abbrev JBUniformEvaluationDomainOf (z : JBUniformEvaluationOf X) : Prop :=
  UniformOnFun.toFun z.S (UniformOnFun.congrLeft (𝔗 := z.S) z.e (fun {_} h => z.hi _ h) (fun {_} h => z.hp _ h) (UniformOnFun.ofFun z.S z.f)) z.x = z.f (z.e.symm z.x)
noncomputable abbrev JBUniformEvaluationTotalOf (z : JBUniformEvaluationOf X) : Prop :=
  UniformOnFun.uniformEquivUniformFun (β := ℝ) (𝔖 := z.S) z.hu (UniformOnFun.ofFun z.S z.f) = UniformFun.ofFun z.f
noncomputable abbrev JBUniformEvaluationProductOf (z : JBUniformEvaluationOf X) : Prop :=
  UniformOnFun.uniformEquivProdArrow (𝔖 := z.S) (UniformOnFun.ofFun z.S (fun x => (z.f x,z.g x))) = (UniformOnFun.ofFun z.S z.f, UniformOnFun.ofFun z.S z.g)
noncomputable abbrev JBUniformEvaluationPiOf (z : JBUniformEvaluationOf X) : Prop :=
  UniformOnFun.uniformEquivPiComm z.S (fun _ : ℝ => ℝ) (UniformOnFun.ofFun z.S (fun x _ => z.g x)) 0 = UniformOnFun.ofFun z.S z.g
noncomputable abbrev JBUniformEvaluationFamilyOf (z : JBUniformEvaluationOf X) : Prop :=
  ∀ t ∈ z.S, (UniformOnFun.ofFun z.S z.f, UniformOnFun.ofFun z.S z.g) ∈ UniformOnFun.gen z.S t z.V ↔ ∀ x ∈ t, (z.f x,z.g x) ∈ z.V
noncomputable abbrev JBUniformEvaluationBasisOf (z : JBUniformEvaluationOf X) : Prop :=
  UniformFun.gen X ℝ z.V ∈ (UniformFun.basis X ℝ (𝓤 ℝ)).sets
noncomputable abbrev JBUniformEvaluationCoreOf (_z : JBUniformEvaluationOf X) : Prop :=
  (UniformFun.uniformCore X ℝ).uniformity = (UniformFun.basis X ℝ (𝓤 ℝ)).filter

end
section
structure JBLoopElementDataOf (X : Type) [TopologicalSpace X] where
  x : X
  y : X
  p : Path x y
  a : FundamentalGroup X x
  f : C(X,X)
  h : f x = y
  w : X → ℝ
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBLoopElementDataValueOf (z : JBLoopElementDataOf X) : ℝ :=
  z.w (FundamentalGroupoid.toTop (X := TopCat.of X) ((FundamentalGroupoid.equiv X).symm z.x))
noncomputable abbrev JBLoopElementDataBaseOf (z : JBLoopElementDataOf X) : ℝ :=
  z.w z.x
noncomputable abbrev JBLoopElementDataLoopOf (z : JBLoopElementDataOf X) : Prop :=
  FundamentalGroup.fromPath (FundamentalGroup.toPath z.a) = z.a
noncomputable abbrev JBLoopElementDataArrowOf (z : JBLoopElementDataOf X) : Prop :=
  FundamentalGroup.fromArrow (FundamentalGroup.toArrow z.a) = z.a
noncomputable abbrev JBLoopElementDataClassOf (z : JBLoopElementDataOf X) : Prop :=
  FundamentalGroupoid.toPath (X := TopCat.of X) (x₀ := .mk z.x) (x₁ := .mk z.y) (FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk z.p)) = Path.Homotopic.Quotient.mk z.p
noncomputable abbrev JBLoopElementDataTransportOf (z : JBLoopElementDataOf X) : Prop :=
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath z.p
  e.symm (e z.a) = z.a
noncomputable abbrev JBLoopElementDataMappedOf (z : JBLoopElementDataOf X) : Prop :=
  FundamentalGroup.toPath (FundamentalGroup.map z.f z.x z.a) = (FundamentalGroup.toPath z.a).map z.f
noncomputable abbrev JBLoopElementDataImageOf (z : JBLoopElementDataOf X) : Prop :=
  FundamentalGroup.mapOfEq z.f z.h z.a = ((FundamentalGroup.toPath z.a).map z.f).cast z.h.symm z.h.symm

end
section
structure JBTriplePathOf (X : Type) [TopologicalSpace X] where
  a : X
  b : X
  c : X
  d : X
  p : Path a b
  q : Path b c
  r : Path c d
  t : unitInterval
variable {X : Type} [TopologicalSpace X]
noncomputable abbrev JBTriplePathValueOf (z : JBTriplePathOf X) : X :=
  (Path.Homotopy.eval (Path.Homotopy.transAssoc z.p z.q z.r) 0) z.t
noncomputable abbrev JBTriplePathBaseOf (z : JBTriplePathOf X) : X :=
  ((z.p.trans z.q).trans z.r) z.t
noncomputable abbrev JBTriplePathAssocOf (z : JBTriplePathOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.transAssoc z.p z.q z.r) 1 = z.p.trans (z.q.trans z.r)
noncomputable abbrev JBTriplePathEndpointOf (z : JBTriplePathOf X) : Prop :=
  Path.Homotopy.transAssoc z.p z.q z.r (z.t,1) = z.d
noncomputable abbrev JBTriplePathLeftOf (z : JBTriplePathOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.reflTrans z.p) 1 = z.p
noncomputable abbrev JBTriplePathRightOf (z : JBTriplePathOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.transRefl z.r) 1 = z.r
noncomputable abbrev JBTriplePathBackOf (z : JBTriplePathOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.reflTransSymm z.q) 0 = Path.refl z.b
noncomputable abbrev JBTriplePathForthOf (z : JBTriplePathOf X) : Prop :=
  Path.Homotopy.eval (Path.Homotopy.reflSymmTrans z.q) 0 = Path.refl z.c

end
end Leanify.Types
