import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section BilinearCompositionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCoArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  R : Type
  [r : CommSemiring R]
  [l : Linear R C]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFBiCoArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiCoArVaQData C
open Classical in
noncomputable abbrev JFBiCoArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoArVaQInputOf C) : Prop := letI := S.p; letI := S.r; letI := S.l; Linear.comp (S := S.R) S.X S.Y S.Z S.f S.g = S.f ≫ S.g
end BilinearCompositionArrowValues
section StrictIdentityLocalizationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStIdLoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  F : C ⥤ D
  h : W.IsInvertedBy F
  e : W ≤ MorphismProperty.isomorphisms C
abbrev JFStIdLoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStIdLoVaQData C
open Classical in
noncomputable abbrev JFStIdLoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStIdLoVaQInputOf C) : Prop := letI := S.d; (Localization.strictUniversalPropertyFixedTargetId S.W S.D S.e).lift S.F S.h = S.F
end StrictIdentityLocalizationValues
section StrictCanonicalLocalizationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStCaLoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  F : C ⥤ D
  h : W.IsInvertedBy F
abbrev JFStCaLoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStCaLoVaQData C
open Classical in
noncomputable abbrev JFStCaLoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCaLoVaQInputOf C) : Prop := letI := S.d; S.W.Q ⋙ (Localization.strictUniversalPropertyFixedTargetQ S.W S.D).lift S.F S.h = S.F
end StrictCanonicalLocalizationValues
section LocalizationComparisonNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoCoNaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  F : C ⥤ D
  G : C ⥤ E
  [h : F.IsLocalization W]
  [k : G.IsLocalization W]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFLoCoNaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoCoNaVaQData C
open Classical in
noncomputable abbrev JFLoCoNaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoCoNaVaQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.k; let e := Localization.compUniqFunctor S.F S.G S.W; (S.F ⋙ (Localization.uniq S.F S.G S.W).functor).map S.f ≫ e.hom.app S.Y = e.hom.app S.X ≫ S.G.map S.f
end LocalizationComparisonNaturality
section RestrictedArrowSquareConstructionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReArCnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  W : MorphismProperty C
  [w : W.IsMultiplicative]
  X : P.Arrow Q W
  Y : P.Arrow Q W
  f : X.left ⟶ Y.left
  g : X.right ⟶ Y.right
  u : f ≫ Y.hom = X.hom ≫ g
  v : Q f
  z : W g
abbrev JFReArCnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReArCnVaQData C
open Classical in
noncomputable abbrev JFReArCnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReArCnVaQInputOf C) : Prop := letI := S.q; letI := S.w; (MorphismProperty.Arrow.forget S.P S.Q S.W).map (MorphismProperty.Arrow.homMk (A := S.X) (B := S.Y) S.f S.g S.u S.v S.z) = CategoryTheory.Arrow.homMk S.f S.g S.u
end RestrictedArrowSquareConstructionValues
section RestrictedArrowLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReArLiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  W : MorphismProperty C
  [w : W.IsMultiplicative]
  X : P.Arrow Q W
  Y : P.Arrow Q W
  f : (MorphismProperty.Arrow.forget P Q W).obj X ⟶ (MorphismProperty.Arrow.forget P Q W).obj Y
  v : Q f.left
  z : W f.right
abbrev JFReArLiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReArLiVaQData C
open Classical in
noncomputable abbrev JFReArLiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReArLiVaQInputOf C) : Prop := letI := S.q; letI := S.w; (MorphismProperty.Arrow.forget S.P S.Q S.W).map (MorphismProperty.Arrow.Hom.mk (A := S.X) (B := S.Y) S.f S.v S.z) = S.f
end RestrictedArrowLiftValues
section RestrictedSliceLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReSlLiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  A : P.Over Q X
  B : P.Over Q X
  f : (MorphismProperty.Over.forget P Q X).obj A ⟶ (MorphismProperty.Over.forget P Q X).obj B
  v : Q f.left
abbrev JFReSlLiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReSlLiVaQData C
open Classical in
noncomputable abbrev JFReSlLiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReSlLiVaQInputOf C) : Prop := letI := S.q; (MorphismProperty.Over.forget S.P S.Q S.X).map (MorphismProperty.Over.Hom.mk (A := S.A) (B := S.B) S.f S.v) = S.f
end RestrictedSliceLiftValues
section RestrictedCostructuredForgetValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCoFoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : MorphismProperty D
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  F : C ⥤ D
  X : D
  A : P.CostructuredArrow Q F X
abbrev JFReCoFoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCoFoVaQData C
open Classical in
noncomputable abbrev JFReCoFoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCoFoVaQInputOf C) : Prop := letI := S.d; letI := S.q; ((MorphismProperty.CostructuredArrow.forget S.P S.Q S.F S.X).obj S.A).hom = S.A.hom
end RestrictedCostructuredForgetValues
section ChosenLocalizationObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChLoObVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  [h : MorphismProperty.HasLocalization.{0} W]
  X : C
abbrev JFChLoObVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChLoObVaQData C
open Classical in
noncomputable abbrev JFChLoObVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChLoObVaQInputOf C) : Prop := letI := S.h; letI := MorphismProperty.HasLocalization.hD (W := S.W); S.W.Q'.obj S.X = (MorphismProperty.HasLocalization.L (W := S.W)).obj S.X
end ChosenLocalizationObjectValues
section ShiftStructureFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShStFuVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoid A]
  [h : HasShift C A]
  i : A
  X : C
abbrev JFShStFuVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShStFuVaQData C
open Classical in
noncomputable abbrev JFShStFuVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShStFuVaQInputOf C) : Prop := letI := S.a; letI := S.h; ((HasShift.shift (C := C) (A := S.A)).obj ⟨S.i⟩).obj S.X = (shiftFunctor C S.i).obj S.X
end ShiftStructureFunctorValues
section LeftFractionNegativeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeFrNeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : Preadditive C]
  W : MorphismProperty C
  X : C
  Y : C
  f : W.LeftFraction X Y
abbrev JFLeFrNeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeFrNeVaQData C
open Classical in
noncomputable abbrev JFLeFrNeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeFrNeVaQInputOf C) : Prop := letI := S.p; S.f.neg.f = -S.f.f
end LeftFractionNegativeValues
section LeftFractionCompositeImages
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeFrCoImQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  [h : W.HasLeftCalculusOfFractions]
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFLeFrCoImQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeFrCoImQData C
open Classical in
noncomputable abbrev JFLeFrCoImQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeFrCoImQInputOf C) : Prop := letI := S.h; let q := MorphismProperty.LeftFraction.Localization.Q S.W; MorphismProperty.LeftFraction.Localization.Hom.comp (W := S.W) (X := S.X) (Y := S.Y) (Z := S.Z) (q.map S.f) (q.map S.g) = q.map (S.f ≫ S.g)
end LeftFractionCompositeImages
section LeftFractionLiftObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeFrLiObVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  W : MorphismProperty C
  [h : W.HasLeftCalculusOfFractions]
  F : C ⥤ D
  v : W.IsInvertedBy F
  X : C
abbrev JFLeFrLiObVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeFrLiObVaQData C
open Classical in
noncomputable abbrev JFLeFrLiObVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeFrLiObVaQInputOf C) : Prop := letI := S.d; letI := S.h; (MorphismProperty.LeftFraction.Localization.StrictUniversalPropertyFixedTarget.lift S.F S.v).obj ((MorphismProperty.LeftFraction.Localization.Q S.W).obj S.X) = S.F.obj S.X
end LeftFractionLiftObjectValues
section RestrictedCosliceLiftValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReCsLiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  [q : Q.IsMultiplicative]
  X : C
  A : P.Under Q X
  B : P.Under Q X
  f : (MorphismProperty.Under.forget P Q X).obj A ⟶ (MorphismProperty.Under.forget P Q X).obj B
  v : Q f.right
abbrev JFReCsLiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReCsLiVaQData C
open Classical in
noncomputable abbrev JFReCsLiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReCsLiVaQInputOf C) : Prop := letI := S.q; (MorphismProperty.Under.forget S.P S.Q S.X).map (MorphismProperty.Under.Hom.mk (A := S.A) (B := S.B) S.f S.v) = S.f
end RestrictedCosliceLiftValues
section MorphismPropertyCompositionCriteria
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoPrCoCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : MorphismProperty C
  Q : MorphismProperty C
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFMoPrCoCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoPrCoCrQData C
open Classical in
noncomputable abbrev JFMoPrCoCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoPrCoCrQInputOf C) : Prop := (S.P.comp S.Q) S.f ↔ Nonempty (MorphismProperty.MapFactorizationData S.P S.Q S.f)
end MorphismPropertyCompositionCriteria
section TerminalSliceIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeSlIdVfQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Over X
abbrev JFTeSlIdVfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeSlIdVfQData C
open Classical in
noncomputable abbrev JFTeSlIdVfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeSlIdVfQInputOf C) : Prop := (Over.mkIdTerminal.from S.Y).left = S.Y.hom
end TerminalSliceIdentityValues
section LinearComponentEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiCoEvVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  R : Type
  [r : Semiring R]
  [p : Preadditive D]
  [l : Linear R D]
  F : C ⥤ D
  G : C ⥤ D
  t : F ⟶ G
  X : C
abbrev JFLiCoEvVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiCoEvVaQData C
open Classical in
noncomputable abbrev JFLiCoEvVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiCoEvVaQInputOf C) : Prop := letI := S.d; letI := S.r; letI := S.p; letI := S.l; NatTrans.appLinearMap (R := S.R) (F := S.F) (G := S.G) S.X S.t = S.t.app S.X
end LinearComponentEvaluationValues
section OplaxFunctorLaxModificationIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuLaMoIdeVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.LaxTrans F G
abbrev JFOpFuLaMoIdeVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuLaMoIdeVaQData C
open Classical in
noncomputable abbrev JFOpFuLaMoIdeVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuLaMoIdeVaQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.Modification.id S.u).app S.X = 𝟙 (S.u.app S.X)
end OplaxFunctorLaxModificationIdentityValues
section OplaxFunctorLaxModificationVerticalCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuLaMoVerVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.LaxTrans F G
  v : Oplax.LaxTrans F G
  w : Oplax.LaxTrans F G
  f : Oplax.LaxTrans.Modification u v
  g : Oplax.LaxTrans.Modification v w
abbrev JFOpFuLaMoVerVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuLaMoVerVaQData C
open Classical in
noncomputable abbrev JFOpFuLaMoVerVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuLaMoVerVaQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.Modification.vcomp S.f S.g).app S.X = S.f.app S.X ≫ S.g.app S.X
end OplaxFunctorLaxModificationVerticalCompositionValues
section OplaxFunctorLaxModificationLeftWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuLaMoLefVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.LaxTrans F G
  H : OplaxFunctor C D
  v : Oplax.LaxTrans G H
  w : Oplax.LaxTrans G H
  f : Oplax.LaxTrans.Hom v w
abbrev JFOpFuLaMoLefVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuLaMoLefVaQData C
open Classical in
noncomputable abbrev JFOpFuLaMoLefVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuLaMoLefVaQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.whiskerLeft S.u S.f).as.app S.X = Bicategory.whiskerLeft (S.u.app S.X) (S.f.as.app S.X)
end OplaxFunctorLaxModificationLeftWhiskeringValues
section OplaxFunctorLaxModificationRightWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuLaMoRigVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.LaxTrans F G
  H : OplaxFunctor C D
  v : Oplax.LaxTrans F G
  w : Oplax.LaxTrans G H
  f : Oplax.LaxTrans.Hom u v
abbrev JFOpFuLaMoRigVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuLaMoRigVaQData C
open Classical in
noncomputable abbrev JFOpFuLaMoRigVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuLaMoRigVaQInputOf C) : Prop := letI := S.d; (Oplax.LaxTrans.whiskerRight S.f S.w).as.app S.X = Bicategory.whiskerRight (S.f.as.app S.X) (S.w.app S.X)
end OplaxFunctorLaxModificationRightWhiskeringValues
section OplaxFunctorOplaxModificationIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuOpMoIdeVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.OplaxTrans F G
abbrev JFOpFuOpMoIdeVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuOpMoIdeVaQData C
open Classical in
noncomputable abbrev JFOpFuOpMoIdeVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuOpMoIdeVaQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.Modification.id S.u).app S.X = 𝟙 (S.u.app S.X)
end OplaxFunctorOplaxModificationIdentityValues
section OplaxFunctorOplaxModificationVerticalCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuOpMoVerVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.OplaxTrans F G
  v : Oplax.OplaxTrans F G
  w : Oplax.OplaxTrans F G
  f : Oplax.OplaxTrans.Modification u v
  g : Oplax.OplaxTrans.Modification v w
abbrev JFOpFuOpMoVerVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuOpMoVerVaQData C
open Classical in
noncomputable abbrev JFOpFuOpMoVerVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuOpMoVerVaQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.Modification.vcomp S.f S.g).app S.X = S.f.app S.X ≫ S.g.app S.X
end OplaxFunctorOplaxModificationVerticalCompositionValues
section OplaxFunctorOplaxModificationLeftWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuOpMoLefVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.OplaxTrans F G
  H : OplaxFunctor C D
  v : Oplax.OplaxTrans G H
  w : Oplax.OplaxTrans G H
  f : Oplax.OplaxTrans.Hom v w
abbrev JFOpFuOpMoLefVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuOpMoLefVaQData C
open Classical in
noncomputable abbrev JFOpFuOpMoLefVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuOpMoLefVaQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.whiskerLeft S.u S.f).as.app S.X = Bicategory.whiskerLeft (S.u.app S.X) (S.f.as.app S.X)
end OplaxFunctorOplaxModificationLeftWhiskeringValues
section OplaxFunctorOplaxModificationRightWhiskeringValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuOpMoRigVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.OplaxTrans F G
  H : OplaxFunctor C D
  v : Oplax.OplaxTrans F G
  w : Oplax.OplaxTrans G H
  f : Oplax.OplaxTrans.Hom u v
abbrev JFOpFuOpMoRigVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuOpMoRigVaQData C
open Classical in
noncomputable abbrev JFOpFuOpMoRigVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuOpMoRigVaQInputOf C) : Prop := letI := S.d; (Oplax.OplaxTrans.whiskerRight S.f S.w).as.app S.X = Bicategory.whiskerRight (S.f.as.app S.X) (S.w.app S.X)
end OplaxFunctorOplaxModificationRightWhiskeringValues
section OplaxFunctorStrongModificationIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuStMoIdeVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.StrongTrans F G
abbrev JFOpFuStMoIdeVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuStMoIdeVaQData C
open Classical in
noncomputable abbrev JFOpFuStMoIdeVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuStMoIdeVaQInputOf C) : Prop := letI := S.d; (Oplax.StrongTrans.Modification.id S.u).app S.X = 𝟙 (S.u.app S.X)
end OplaxFunctorStrongModificationIdentityValues
section OplaxFunctorStrongModificationVerticalCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOpFuStMoVerVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : OplaxFunctor C D
  G : OplaxFunctor C D
  X : C
  u : Oplax.StrongTrans F G
  v : Oplax.StrongTrans F G
  w : Oplax.StrongTrans F G
  f : Oplax.StrongTrans.Modification u v
  g : Oplax.StrongTrans.Modification v w
abbrev JFOpFuStMoVerVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFOpFuStMoVerVaQData C
open Classical in
noncomputable abbrev JFOpFuStMoVerVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFOpFuStMoVerVaQInputOf C) : Prop := letI := S.d; (Oplax.StrongTrans.Modification.vcomp S.f S.g).app S.X = S.f.app S.X ≫ S.g.app S.X
end OplaxFunctorStrongModificationVerticalCompositionValues
section SequenceTransformationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSeTrCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : ℕ ⥤ C
  G : ℕ ⥤ C
  f : ∀ i, F.obj i ⟶ G.obj i
  h : ∀ i : ℕ, F.map (homOfLE (i.le_add_right 1)) ≫ f (i + 1) = f i ≫ G.map (homOfLE (i.le_add_right 1))
  i : ℕ
abbrev JFSeTrCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSeTrCoVaQData C
open Classical in
noncomputable abbrev JFSeTrCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSeTrCoVaQInputOf C) : Prop := (NatTrans.ofSequence (F := S.F) (G := S.G) S.f S.h).app S.i = S.f S.i
end SequenceTransformationComponentValues
section FullSubcategoryLiftComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuSuLiCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ObjectProperty D
  F : C ⥤ D
  h : ∀ X, P (F.obj X)
  X : C
abbrev JFFuSuLiCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuSuLiCoVQData C
open Classical in
noncomputable abbrev JFFuSuLiCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuSuLiCoVQInputOf C) : Prop := letI := S.d; (S.P.liftCompιIso S.F S.h).hom.app S.X = 𝟙 (S.F.obj S.X)
end FullSubcategoryLiftComparisonValues
section ObjectPropertyLimitTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFObPrLiTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ObjectProperty C
  X : C
  L : P.LimitOfShape D X
  Y : C
  e : X ≅ Y
abbrev JFObPrLiTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFObPrLiTrVQData C
open Classical in
noncomputable abbrev JFObPrLiTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFObPrLiTrVQInputOf C) : Prop := letI := S.d; (S.L.ofIso S.e).toLimitPresentation = S.L.toLimitPresentation.ofIso S.e
end ObjectPropertyLimitTransportValues
section ObjectPropertyLimitWeakeningValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFObPrLiWeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ObjectProperty C
  X : C
  L : P.LimitOfShape D X
  Q : ObjectProperty C
  e : P ≤ Q
abbrev JFObPrLiWeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFObPrLiWeVQData C
open Classical in
noncomputable abbrev JFObPrLiWeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFObPrLiWeVQInputOf C) : Prop := letI := S.d; (S.L.ofLE S.e).toLimitPresentation = S.L.toLimitPresentation
end ObjectPropertyLimitWeakeningValues
section ObjectPropertyLimitReindexingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFObPrLiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  P : ObjectProperty C
  X : C
  L : P.LimitOfShape D X
  G : E ⥤ D
  [h : G.Initial]
abbrev JFObPrLiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFObPrLiReVQData C
open Classical in
noncomputable abbrev JFObPrLiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFObPrLiReVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; (S.L.reindex S.G).toLimitPresentation = S.L.toLimitPresentation.reindex S.G
end ObjectPropertyLimitReindexingValues
section PrecoverageReindexingFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCvReiFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : Precoverage.ZeroHypercover.{0} J X
  I : Type
  e : I ≃ E.I₀
abbrev JFPrCvReiFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCvReiFaVQData C
open Classical in
noncomputable abbrev JFPrCvReiFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCvReiFaVQInputOf C) : Prop := (S.E.reindex S.e).toPreZeroHypercover = S.E.toPreZeroHypercover.reindex S.e
end PrecoverageReindexingFamilyValues
section PrecoverageUnionFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCvUniFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : Precoverage.ZeroHypercover.{0} J X
  [h : J.IsStableUnderSup]
  F : Precoverage.ZeroHypercover.{0} J X
abbrev JFPrCvUniFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCvUniFaVQData C
open Classical in
noncomputable abbrev JFPrCvUniFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCvUniFaVQInputOf C) : Prop := letI := S.h; (S.E.sum S.F).toPreZeroHypercover = S.E.toPreZeroHypercover.sum S.F.toPreZeroHypercover
end PrecoverageUnionFamilyValues
section PrecoveragePushforwardFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCvPusFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : Precoverage.ZeroHypercover.{0} J X
  [h : J.IsStableUnderComposition]
  [k : J.HasIsos]
  Y : C
  f : X ⟶ Y
  u : Presieve.singleton f ∈ J Y
abbrev JFPrCvPusFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCvPusFaVQData C
open Classical in
noncomputable abbrev JFPrCvPusFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCvPusFaVQInputOf C) : Prop := letI := S.h; letI := S.k; (Precoverage.ZeroHypercover.pushforward S.f S.u S.E).toPreZeroHypercover = S.E.toPreZeroHypercover.pushforward S.f
end PrecoveragePushforwardFamilyValues
section PrecoveragePullbackFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCvPulFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : Precoverage.ZeroHypercover.{0} J X
  [h : HasPullbacks C]
  [u : J.IsStableUnderBaseChange]
  Y : C
  Z : C
  f : Y ⟶ Z
  g : X ⟶ Z
abbrev JFPrCvPulFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCvPulFaVQData C
open Classical in
noncomputable abbrev JFPrCvPulFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCvPulFaVQInputOf C) : Prop := letI := S.h; letI := S.u; (S.E.pullbackCoverOfRight S.f S.g).toPreZeroHypercover = S.E.toPreZeroHypercover.pullbackCoverOfRight S.f S.g
end PrecoveragePullbackFamilyValues
section SieveOrdinaryCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiOrCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  V : Sieve X
  f : Y ⟶ X
  h : V f
  g : Z ⟶ Y
abbrev JFSiOrCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiOrCoVaQData C
open Classical in
noncomputable abbrev JFSiOrCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiOrCoVaQInputOf C) : Prop := ((Sieve.toFunctor S.V S.f S.h).app (op S.Z) S.g).val = S.g ≫ S.f
end SieveOrdinaryCompositionValues
section SieveLiftedCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiLiCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  Z : C
  V : Sieve X
  f : Y ⟶ X
  h : V f
  g : Z ⟶ Y
abbrev JFSiLiCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiLiCoVaQData C
open Classical in
noncomputable abbrev JFSiLiCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiLiCoVaQInputOf C) : Prop := ((Sieve.toUliftFunctor.{0} S.V S.f S.h).app (op S.Z) ⟨S.g⟩).down.val = S.g ≫ S.f
end SieveLiftedCompositionValues
section HorizontalIdentitySquareComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHoIdSqCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
abbrev JFHoIdSqCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHoIdSqCoVQData C
open Classical in
noncomputable abbrev JFHoIdSqCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHoIdSqCoVQInputOf C) : Prop := letI := S.d; (TwoSquare.hId S.F).app S.X = 𝟙 (S.F.obj S.X)
end HorizontalIdentitySquareComponentValues
section VerticalIdentitySquareComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVeIdSqCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
abbrev JFVeIdSqCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFVeIdSqCoVQData C
open Classical in
noncomputable abbrev JFVeIdSqCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVeIdSqCoVQInputOf C) : Prop := letI := S.d; (TwoSquare.vId S.F).app S.X = 𝟙 (S.F.obj S.X)
end VerticalIdentitySquareComponentValues
section ProfunctorMapComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFuMaCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : ProfunctorCore.{0} C D
  Q : ProfunctorCore.{0} C D
  f : P.Hom Q
  X : C
  Y : D
abbrev JFPrFuMaCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFuMaCoVQData C
open Classical in
noncomputable abbrev JFPrFuMaCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFuMaCoVQInputOf C) : Prop := letI := S.d; ((Profunctor.ofHom S.f).app S.X).app (op S.Y) = S.f.app S.X S.Y
end ProfunctorMapComponentValues
section ShiftFamilyIdentityEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaIdEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : AddMonoid A]
  [h : HasShift D A]
  i : A
  F : SingleFunctors C D A
abbrev JFShFaIdEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaIdEvVQData C
open Classical in
noncomputable abbrev JFShFaIdEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaIdEvVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.h; (SingleFunctors.Hom.id S.F).hom S.i = 𝟙 (S.F.functor S.i)
end ShiftFamilyIdentityEvaluationValues
section ShiftFamilyCompositionEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaCoEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  A : Type
  [a : AddMonoid A]
  [h : HasShift D A]
  i : A
  F : SingleFunctors C D A
  G : SingleFunctors C D A
  H : SingleFunctors C D A
  f : F ⟶ G
  g : G ⟶ H
abbrev JFShFaCoEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaCoEvVQData C
open Classical in
noncomputable abbrev JFShFaCoEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaCoEvVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.h; (SingleFunctors.Hom.comp S.f S.g).hom S.i = S.f.hom S.i ≫ S.g.hom S.i
end ShiftFamilyCompositionEvaluationValues
section CurriedYonedaIdentityEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCuYoIdEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  F : Cᵒᵖ ⥤ Type
  f : yoneda.obj X ⟶ F
abbrev JFCuYoIdEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCuYoIdEvVQData C
open Classical in
noncomputable abbrev JFCuYoIdEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCuYoIdEvVQInputOf C) : Prop := (((largeCurriedYonedaLemma (C := C)).hom.app (op S.X)).app S.F S.f).down = S.f.app (op S.X) (𝟙 S.X)
end CurriedYonedaIdentityEvaluations
section LiftedYonedaIdentityEvaluations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiYoIdEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  F : Cᵒᵖ ⥤ Type
  f : uliftYoneda.{0}.obj X ⟶ F
abbrev JFLiYoIdEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiYoIdEvVQData C
open Classical in
noncomputable abbrev JFLiYoIdEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiYoIdEvVQInputOf C) : Prop := (((uliftYonedaOpCompCoyoneda.{0} (C := C)).hom.app (op S.X)).app S.F S.f).down = S.f.app (op S.X) ⟨𝟙 S.X⟩
end LiftedYonedaIdentityEvaluations
section LeftCommaAdjointObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeCoAdObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  [h : ∀ X, HasInitial (StructuredArrow X F)]
  X : C
abbrev JFLeCoAdObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeCoAdObVQData C
open Classical in
noncomputable abbrev JFLeCoAdObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeCoAdObVQInputOf C) : Prop := letI := S.d; letI := S.h; (leftAdjointOfStructuredArrowInitials S.F).obj S.X = (⊥_ StructuredArrow S.X S.F).right
end LeftCommaAdjointObjectValues
section RightCommaAdjointObjectValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiCoAdObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  [h : ∀ X, HasTerminal (CostructuredArrow F X)]
  X : C
abbrev JFRiCoAdObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiCoAdObVQData C
open Classical in
noncomputable abbrev JFRiCoAdObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiCoAdObVQInputOf C) : Prop := letI := S.d; letI := S.h; (rightAdjointOfCostructuredArrowTerminals S.F).obj S.X = (⊤_ CostructuredArrow S.F S.X).left
end RightCommaAdjointObjectValues
section InitialCosliceIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInCsIdVfQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : Under X
abbrev JFInCsIdVfQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInCsIdVfQData C
open Classical in
noncomputable abbrev JFInCsIdVfQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInCsIdVfQInputOf C) : Prop := (Under.mkIdInitial.to S.Y).right = S.Y.hom
end InitialCosliceIdentityValues
section PointedUnderlyingIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoUnIdVaQInputOf where
  X : Pointed.{0}
  x : X
open Classical in
noncomputable abbrev JFPoUnIdVaQLawOf (S : JFPoUnIdVaQInputOf) : Prop := (Pointed.Hom.id S.X).toFun S.x = S.x
end PointedUnderlyingIdentityValues
section PointedUnderlyingCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoUnCoVaQInputOf where
  X : Pointed.{0}
  x : X
  Y : Pointed.{0}
  Z : Pointed.{0}
  f : Pointed.Hom X Y
  g : Pointed.Hom Y Z
open Classical in
noncomputable abbrev JFPoUnCoVaQLawOf (S : JFPoUnCoVaQInputOf) : Prop := (Pointed.Hom.comp S.f S.g).toFun S.x = S.g.toFun (S.f.toFun S.x)
end PointedUnderlyingCompositionValues
section TwoPointedBundlingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTwPoBuVaQData (C : Type) where
  p : TwoPointing C
abbrev JFTwPoBuVaQInputOf (C : Type) := JFTwPoBuVaQData C
open Classical in
noncomputable abbrev JFTwPoBuVaQLawOf {C : Type} (S : JFTwPoBuVaQInputOf C) : Prop := ↥(TwoP.of S.p) = C
end TwoPointedBundlingValues
section TypeFunctorUnderlyingIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTyFuUnIdVaQData (C : Type) where
  x : C
abbrev JFTyFuUnIdVaQInputOf (C : Type) := JFTyFuUnIdVaQData C
open Classical in
noncomputable abbrev JFTyFuUnIdVaQLawOf {C : Type} (S : JFTyFuUnIdVaQInputOf C) : Prop := (TypeCat.Fun.id C).toFun S.x = S.x
end TypeFunctorUnderlyingIdentityValues
section TypeFunctorUnderlyingCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTyFuUnCoVaQData (C : Type) where
  x : C
  Y : Type
  Z : Type
  f : TypeCat.Fun C Y
  g : TypeCat.Fun Y Z
abbrev JFTyFuUnCoVaQInputOf (C : Type) := JFTyFuUnCoVaQData C
open Classical in
noncomputable abbrev JFTyFuUnCoVaQLawOf {C : Type} (S : JFTyFuUnCoVaQInputOf C) : Prop := (TypeCat.Fun.comp S.g S.f).toFun S.x = S.g.toFun (S.f.toFun S.x)
end TypeFunctorUnderlyingCompositionValues
section ShiftSumComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShSuCpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoid A]
  [h : HasShift C A]
  X : C
  i : A
  j : A
abbrev JFShSuCpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShSuCpCoVQData C
open Classical in
noncomputable abbrev JFShSuCpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShSuCpCoVQInputOf C) : Prop := letI := S.a; letI := S.h; (shiftAdd S.X S.i S.j).hom = (shiftFunctorAdd C S.i S.j).hom.app S.X
end ShiftSumComparisonComponents
section ShiftZeroComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShZeCpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoid A]
  [h : HasShift C A]
  X : C
abbrev JFShZeCpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShZeCpCoVQData C
open Classical in
noncomputable abbrev JFShZeCpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShZeCpCoVQInputOf C) : Prop := letI := S.a; letI := S.h; (shiftZero S.A S.X).hom = (shiftFunctorZero C S.A).hom.app S.X
end ShiftZeroComparisonComponents
section ShiftForwardComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFoCpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddGroup A]
  [h : HasShift C A]
  X : C
  i : A
abbrev JFShFoCpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFoCpCoVQData C
open Classical in
noncomputable abbrev JFShFoCpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFoCpCoVQInputOf C) : Prop := letI := S.a; letI := S.h; (shiftShiftNeg S.X S.i).hom = (shiftEquiv C S.i).unitIso.inv.app S.X
end ShiftForwardComparisonComponents
section ShiftReverseComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShReCpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddGroup A]
  [h : HasShift C A]
  X : C
  i : A
abbrev JFShReCpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShReCpCoVQData C
open Classical in
noncomputable abbrev JFShReCpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShReCpCoVQInputOf C) : Prop := letI := S.a; letI := S.h; (shiftNegShift S.X S.i).hom = (shiftEquiv C S.i).counitIso.hom.app S.X
end ShiftReverseComparisonComponents
section ShiftMonoidalComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShMoCpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Type
  [a : AddMonoid A]
  [h : HasShift C A]
  X : C
  i : A
abbrev JFShMoCpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShMoCpCoVQData C
open Classical in
noncomputable abbrev JFShMoCpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShMoCpCoVQInputOf C) : Prop := letI := S.a; letI := S.h; ((shiftMonoidalFunctor C S.A).obj ⟨S.i⟩).obj S.X = (shiftFunctor C S.i).obj S.X
end ShiftMonoidalComparisonComponents
section ComponentInclusionProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmInPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  j : ConnectedComponents C
  X : j.Component
abbrev JFCmInPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmInPrVaQData C
open Classical in
noncomputable abbrev JFCmInPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmInPrVaQInputOf C) : Prop := ((CategoryTheory.inclusion S.j).obj S.X).fst = S.j
end ComponentInclusionProjectionValues
section SubmonoidFunctorUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmFuUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ MonCat.{0}
  V : SubmonoidFunctor F
  X : C
abbrev JFSmFuUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmFuUnVaQData C
open Classical in
noncomputable abbrev JFSmFuUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmFuUnVaQInputOf C) : Prop := S.V.toSubfunctor.obj S.X = (S.V.obj S.X).carrier
end SubmonoidFunctorUnderlyingValues
section PrecoverageWeakenFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCvWeaFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  K : Precoverage C
  X : C
  E : Precoverage.ZeroHypercover.{0} J X
  h : J ≤ K
abbrev JFPrCvWeaFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCvWeaFaVQData C
open Classical in
noncomputable abbrev JFPrCvWeaFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCvWeaFaVQInputOf C) : Prop := (S.E.weaken S.h).toPreZeroHypercover = S.E.toPreZeroHypercover
end PrecoverageWeakenFamilyValues
section PrecoverageRefinementFamilyValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCvRefFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Precoverage C
  X : C
  E : Precoverage.ZeroHypercover.{0} J X
  [h : E.HasPullbacks]
abbrev JFPrCvRefFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCvRefFaVQData C
open Classical in
noncomputable abbrev JFPrCvRefFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCvRefFaVQInputOf C) : Prop := letI := S.h; S.E.toOneHypercover.toPreZeroHypercover = S.E.toPreZeroHypercover
end PrecoverageRefinementFamilyValues
section QuotientCompositeArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuCoArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  r : HomRel C
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFQuCoArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFQuCoArVaQData C
open Classical in
noncomputable abbrev JFQuCoArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFQuCoArVaQInputOf C) : Prop := CategoryTheory.Quotient.comp S.r ((CategoryTheory.Quotient.functor S.r).map S.f) ((CategoryTheory.Quotient.functor S.r).map S.g) = (CategoryTheory.Quotient.functor S.r).map (S.f ≫ S.g)
end QuotientCompositeArrowValues
section QuotientInverseArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuInArVaQInputOf where
  C : Type
  [h : Groupoid.{0} C]
  r : HomRel C
  X : C
  Y : C
  f : X ⟶ Y
open Classical in
noncomputable abbrev JFQuInArVaQLawOf (S : JFQuInArVaQInputOf) : Prop := letI := S.h; CategoryTheory.Quotient.inv S.r ((CategoryTheory.Quotient.functor S.r).map S.f) = (CategoryTheory.Quotient.functor S.r).map (Groupoid.inv S.f)
end QuotientInverseArrowValues
section VertexSubgroupMembershipValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVeSuMeVaQInputOf where
  C : Type
  [h : Groupoid.{0} C]
  V : Subgroupoid C
  X : C
  p : X ∈ V.objs
  f : X ⟶ X
open Classical in
noncomputable abbrev JFVeSuMeVaQLawOf (S : JFVeSuMeVaQInputOf) : Prop := letI := S.h; S.f ∈ S.V.vertexSubgroup S.p ↔ S.f ∈ S.V.arrows S.X S.X
end VertexSubgroupMembershipValues
section QuiverPathGeneratorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuPaGeVaQData (C : Type) [Leanify.Types.SmallQuiver C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Paths C ⥤ D
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFQuPaGeVaQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFQuPaGeVaQData C
open Classical in
noncomputable abbrev JFQuPaGeVaQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFQuPaGeVaQInputOf C) : Prop := letI := S.d; (Quiv.pathsEquiv S.F).map S.f = S.F.map S.f.toPath
end QuiverPathGeneratorValues

section
open scoped ENNReal
structure JBRadiusSelectionOf (E : Type) [MetricSpace E] where
  [dec : DecidableEq E]
  J : Finset E
  h : J.Nonempty
  a : ℝ≥0∞
  ha : 1 < a
  c : ℝ≥0∞
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBRadiusSelectionPointOf (z : JBRadiusSelectionOf E) : ℝ :=
  let _ := z.dec
  ((PairReduction.logSizeBallSeq z.J z.h z.a z.c 0).radius : ℝ)
noncomputable abbrev JBRadiusSelectionBaseOf (z : JBRadiusSelectionOf E) : ℝ :=
  (PairReduction.logSizeRadius z.h.choose z.J z.a z.c : ℝ)
noncomputable abbrev JBRadiusSelectionBoundOf (z : JBRadiusSelectionOf E) : Prop :=
  let _ := z.dec
  (((PairReduction.logSizeBallSeq z.J z.h z.a z.c 0).ball z.c).card : ℝ≥0∞) ≤ z.a ^ (PairReduction.logSizeBallSeq z.J z.h z.a z.c 0).radius
noncomputable abbrev JBRadiusSelectionRemoveOf (z : JBRadiusSelectionOf E) : Prop :=
  let _ := z.dec
  (PairReduction.logSizeBallSeq z.J z.h z.a z.c 1).finset = z.J \ (PairReduction.logSizeBallSeq z.J z.h z.a z.c 0).smallBall z.c
noncomputable abbrev JBRadiusSelectionSubsetOf (z : JBRadiusSelectionOf E) : Prop :=
  let _ := z.dec
  (PairReduction.logSizeBallSeq z.J z.h z.a z.c 1).finset ⊆ z.J

end
section
structure JBSeparatingRealCoordinatesOf (E : Type) [TopologicalSpace E] where
  [cs : CompactSpace E]
  f : ℕ → E → ℝ
  cont : ∀ i, Continuous (f i)
  sep : Pairwise fun x y => ∃ i, f i x ≠ f i y
  x : E
  n : ℕ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSeparatingRealCoordinatesPointOf (z : JBSeparatingRealCoordinatesOf E) : ℝ :=
  Metric.PiNatEmbed.embed E (fun _ : ℕ => ℝ) z.f (Metric.PiNatEmbed.toPiNatEquiv E (fun _ : ℕ => ℝ) z.f z.x) z.n
noncomputable abbrev JBSeparatingRealCoordinatesBaseOf (z : JBSeparatingRealCoordinatesOf E) : ℝ :=
  z.f z.n z.x
noncomputable abbrev JBSeparatingRealCoordinatesInjectiveOf (z : JBSeparatingRealCoordinatesOf E) : Prop :=
  Function.Injective (Metric.PiNatEmbed.embed E (fun _ : ℕ => ℝ) z.f)
noncomputable abbrev JBSeparatingRealCoordinatesRecoverOf (z : JBSeparatingRealCoordinatesOf E) : Prop :=
  let _ := z.cs
  (Metric.PiNatEmbed.toPiNatHomeo E (fun _ : ℕ => ℝ) z.f z.cont z.sep).symm ((Metric.PiNatEmbed.toPiNatHomeo E (fun _ : ℕ => ℝ) z.f z.cont z.sep) z.x) = z.x
noncomputable abbrev JBSeparatingRealCoordinatesAgreementOf (z : JBSeparatingRealCoordinatesOf E) : Prop :=
  let _ := z.cs
  (Metric.PiNatEmbed.toPiNatHomeo E (fun _ : ℕ => ℝ) z.f z.cont z.sep) z.x = Metric.PiNatEmbed.toPiNatEquiv E (fun _ : ℕ => ℝ) z.f z.x

end
section
structure JBCompactSequenceMetricOf (E : Type) [MetricSpace E] where
  [cs : CompactSpace E]
  x : E
  y : E
  u : ℕ → E
  n : ℕ
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBCompactSequenceMetricPointOf (z : JBCompactSequenceMetricOf E) : ℝ :=
  KuratowskiEmbedding.embeddingOfSubset z.u z.x z.n
noncomputable abbrev JBCompactSequenceMetricDifferenceOf (z : JBCompactSequenceMetricOf E) : ℝ :=
  dist z.x (z.u z.n) - dist (z.u 0) (z.u z.n)
noncomputable abbrev JBCompactSequenceMetricBoundOf (z : JBCompactSequenceMetricOf E) : Prop :=
  dist (KuratowskiEmbedding.embeddingOfSubset z.u z.x) (KuratowskiEmbedding.embeddingOfSubset z.u z.y) ≤ dist z.x z.y
noncomputable abbrev JBCompactSequenceMetricIsometryOf (z : JBCompactSequenceMetricOf E) : Prop :=
  let _ := z.cs
  dist (kuratowskiEmbedding E z.x) (kuratowskiEmbedding E z.y) = dist z.x z.y
noncomputable abbrev JBCompactSequenceMetricImageOf (z : JBCompactSequenceMetricOf E) : Prop :=
  let _ := z.cs
  let _ : Nonempty E := ⟨z.x⟩
  kuratowskiEmbedding E z.x ∈ NonemptyCompacts.kuratowskiEmbedding E

end
section
structure JBSuccessiveGluingOf where
  X : ℕ → Type
  [ms : ∀ i, MetricSpace (X i)]
  [cs : ∀ i, CompactSpace (X i)]
  [ne : ∀ i, Nonempty (X i)]
  n : ℕ
  x : X n
  y : X n
  p : X (n+1)
  q : X (n+1)
noncomputable abbrev JBSuccessiveGluingPointOf (z : JBSuccessiveGluingOf) : ℝ :=
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  dist (GromovHausdorff.optimalGHInjl (z.X z.n) (z.X (z.n+1)) z.x) (GromovHausdorff.optimalGHInjl (z.X z.n) (z.X (z.n+1)) z.y)
noncomputable abbrev JBSuccessiveGluingDistanceOf (z : JBSuccessiveGluingOf) : ℝ :=
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  dist z.x z.y
noncomputable abbrev JBSuccessiveGluingSuccessorOf (z : JBSuccessiveGluingOf) : Prop :=
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  dist (GromovHausdorff.optimalGHInjr (z.X z.n) (z.X (z.n+1)) z.p) (GromovHausdorff.optimalGHInjr (z.X z.n) (z.X (z.n+1)) z.q) = dist z.p z.q
noncomputable abbrev JBSuccessiveGluingGlueOf (z : JBSuccessiveGluingOf) : Prop :=
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  let _ := (GromovHausdorff.auxGluing z.X z.n).metric
  dist ((GromovHausdorff.auxGluing z.X z.n).embed z.x) ((GromovHausdorff.auxGluing z.X z.n).embed z.y) = dist z.x z.y
noncomputable abbrev JBSuccessiveGluingInjectiveOf (z : JBSuccessiveGluingOf) : Prop :=
  let _ := z.ms
  let _ := z.cs
  let _ := z.ne
  Function.Injective (GromovHausdorff.auxGluing z.X z.n).embed

end
section
structure JBBinaryHilbertDataOf where
  x : ℕ → Bool
  n : ℕ
  p : ℕ → unitInterval
noncomputable abbrev JBBinaryHilbertDataPointOf (z : JBBinaryHilbertDataOf) : ℝ :=
  (cantorToHilbert z.x z.n : ℝ)
noncomputable abbrev JBBinaryHilbertDataRowOf (z : JBBinaryHilbertDataOf) : ℝ :=
  (Real.fromBinary (cantorSpaceHomeomorphNatToCantorSpace z.x z.n) : ℝ)
noncomputable abbrev JBBinaryHilbertDataBoundOf (z : JBBinaryHilbertDataOf) : Prop :=
  (cantorToHilbert z.x z.n : ℝ) ∈ Set.Icc (0 : ℝ) 1
noncomputable abbrev JBBinaryHilbertDataContinuousOf (z : JBBinaryHilbertDataOf) : Prop :=
  ContinuousAt cantorToHilbert z.x
noncomputable abbrev JBBinaryHilbertDataSurjectiveOf (z : JBBinaryHilbertDataOf) : Prop :=
  ∃ b, cantorToHilbert b = z.p

end
section
structure JBExtraEndpointsOf (E : Type) [TopologicalSpace E] where
  [ord : LinearOrder E]
  [ot : OrderTopology E]
  [bd : BoundedOrder E]
  x : E
  S : Set E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBExtraEndpointsPointOf (z : JBExtraEndpointsOf E) : Set E :=
  let _ := z.ord
  let _ := z.ot
  let _ := z.bd
  {y : E | (WithTop.sumHomeomorph E).symm (Sum.inl y) ∈ (fun v : E => (v : WithTop E)) '' z.S}
noncomputable abbrev JBExtraEndpointsBaseOf (z : JBExtraEndpointsOf E) : Set E :=
  z.S
noncomputable abbrev JBExtraEndpointsTopOf (z : JBExtraEndpointsOf E) : Prop :=
  let _ := z.ord
  let _ := z.ot
  let _ := z.bd
  (WithTop.sumHomeomorph E).symm (Sum.inr ()) = ⊤
noncomputable abbrev JBExtraEndpointsLowerOf (z : JBExtraEndpointsOf E) : Prop :=
  let _ := z.ord
  let _ := z.ot
  let _ := z.bd
  (WithBot.sumHomeomorph E).symm (Sum.inl z.x) = (z.x : WithBot E)
noncomputable abbrev JBExtraEndpointsBotOf (z : JBExtraEndpointsOf E) : Prop :=
  let _ := z.ord
  let _ := z.ot
  let _ := z.bd
  (WithBot.sumHomeomorph E).symm (Sum.inr ()) = ⊥

end
section
structure JBPathClassDescentOf (E : Type) [TopologicalSpace E] where
  [lpc : LocallyPathConnectedSpace E]
  x : E
  a : ZerothHomotopy E
  f : E → ℝ
  hf : ∀ ⦃u v : E⦄ (_ : Path u v), f u = f v
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPathClassDescentPointOf (z : JBPathClassDescentOf E) : ℝ :=
  ZerothHomotopy.lift z.f z.hf (.mk z.x)
noncomputable abbrev JBPathClassDescentBaseOf (z : JBPathClassDescentOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBPathClassDescentClassOf (z : JBPathClassDescentOf E) : Prop :=
  ZerothHomotopy.toConnectedComponents (.mk z.x) = (⟦z.x⟧ : ConnectedComponents E)
noncomputable abbrev JBPathClassDescentIdentityOf (z : JBPathClassDescentOf E) : Prop :=
  let _ := z.lpc
  connectedComponentsEquivZerothHomotopy (ZerothHomotopy.toConnectedComponents z.a) = z.a
noncomputable abbrev JBPathClassDescentPointClassOf (z : JBPathClassDescentOf E) : Prop :=
  let _ := z.lpc
  connectedComponentsEquivZerothHomotopy (⟦z.x⟧ : ConnectedComponents E) = ZerothHomotopy.mk z.x

end
section
structure JBExtremeProductFiltersOf (E : Type) [TopologicalSpace E] where
  I : Type
  i : I
  A : I → Set E
  x : ∀ j, ↥(A j)
  y : I → E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBExtremeProductFiltersRestrictedOf (z : JBExtremeProductFiltersOf E) : E :=
  (RestrictedProduct.homeoTop (R := fun _ : z.I => E) (A := z.A)) z.x z.i
noncomputable abbrev JBExtremeProductFiltersBaseOf (z : JBExtremeProductFiltersOf E) : E :=
  ↑(z.x z.i)
noncomputable abbrev JBExtremeProductFiltersRecoverOf (z : JBExtremeProductFiltersOf E) : Prop :=
  (RestrictedProduct.homeoTop (R := fun _ : z.I => E) (A := z.A)).symm ((RestrictedProduct.homeoTop (R := fun _ : z.I => E) (A := z.A)) z.x) = z.x
noncomputable abbrev JBExtremeProductFiltersFreeOf (z : JBExtremeProductFiltersOf E) : Prop :=
  (RestrictedProduct.homeoBot (R := fun _ : z.I => E) (A := z.A)) z.y z.i = z.y z.i
noncomputable abbrev JBExtremeProductFiltersInverseOf (z : JBExtremeProductFiltersOf E) : Prop :=
  (RestrictedProduct.homeoBot (R := fun _ : z.I => E) (A := z.A)).symm ((RestrictedProduct.homeoBot (R := fun _ : z.I => E) (A := z.A)) z.y) = z.y

end
section
open Filter
structure JBLocalUnitsOf where
  I : Type
  i : I
  F : Filter I
  B : I → Submonoid ℝ
  u : I → ℝˣ
  h : ∀ᶠ j in F, u j ∈ (Submonoid.ofClass (B j)).units
noncomputable abbrev JBLocalUnitsPointOf (z : JBLocalUnitsOf) : ℝ :=
  (RestrictedProduct.coeUnits (RestrictedProduct.mkUnit (B := z.B) z.u z.h) z.i : ℝ)
noncomputable abbrev JBLocalUnitsBaseOf (z : JBLocalUnitsOf) : ℝ :=
  (z.u z.i : ℝ)
noncomputable abbrev JBLocalUnitsUnitOf (z : JBLocalUnitsOf) : Prop :=
  (RestrictedProduct.mkUnit (B := z.B) z.u z.h).val z.i = (z.u z.i : ℝ)
noncomputable abbrev JBLocalUnitsForwardOf (z : JBLocalUnitsOf) : Prop :=
  ∀ i, (RestrictedProduct.unitsEquiv (fun _ : z.I => ℝ) (B := z.B) (𝓕 := z.F)) (RestrictedProduct.mkUnit (B := z.B) z.u z.h) i = z.u i
noncomputable abbrev JBLocalUnitsRecoveryOf (z : JBLocalUnitsOf) : Prop :=
  (RestrictedProduct.unitsEquiv (fun _ : z.I => ℝ) (B := z.B) (𝓕 := z.F)).symm ((RestrictedProduct.unitsEquiv (fun _ : z.I => ℝ) (B := z.B) (𝓕 := z.F)) (RestrictedProduct.mkUnit (B := z.B) z.u z.h)) = (RestrictedProduct.mkUnit (B := z.B) z.u z.h)

end
section
structure JBAffineTrackDataOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  f : C(E,E)
  g : C(E,E)
  P : C(E,E) → Prop
  H : ContinuousMap.HomotopyWith f g P
  x : E
  t : unitInterval
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineTrackDataPointOf (z : JBAffineTrackDataOf E) : E :=
  ContinuousMap.Homotopy.Simps.apply (ContinuousMap.Homotopy.affine z.f z.g) (z.t,z.x)
noncomputable abbrev JBAffineTrackDataBaseOf (z : JBAffineTrackDataOf E) : E :=
  Path.segment (z.f z.x) (z.g z.x) z.t
noncomputable abbrev JBAffineTrackDataInitialOf (z : JBAffineTrackDataOf E) : Prop :=
  (ContinuousMap.Homotopy.affine z.f z.g) (0,z.x) = z.f z.x
noncomputable abbrev JBAffineTrackDataForgetOf (z : JBAffineTrackDataOf E) : Prop :=
  ContinuousMap.HomotopyWith.Simps.apply z.H (z.t,z.x) = ContinuousMap.Homotopy.Simps.apply z.H.toHomotopy (z.t,z.x)
noncomputable abbrev JBAffineTrackDataTerminalOf (z : JBAffineTrackDataOf E) : Prop :=
  ContinuousMap.HomotopyWith.Simps.apply z.H (1,z.x) = z.g z.x

end
section
structure JBRelativeLiftTrackOf (E : Type) [TopologicalSpace E] where
  [pc : PreconnectedSpace E]
  X : Type
  B : Type
  [ts : TopologicalSpace X]
  [tb : TopologicalSpace B]
  p : X → B
  cov : IsCoveringMap p
  S : Set E
  f : C(E,B)
  g : C(E,B)
  F : ContinuousMap.HomotopyRel f g S
  u : C(E,X)
  v : C(E,X)
  he : ∃ a ∈ S, u a = v a
  h₀ : p ∘ u = f
  h₁ : p ∘ v = g
  x : E
  hx : x ∈ S
  t : unitInterval
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRelativeLiftTrackPointOf (z : JBRelativeLiftTrackOf E) : Set E :=
  let _ := z.ts
  let _ := z.tb
  let _ := z.pc
  {y ∈ z.S | (z.cov.liftHomotopyRel z.F z.he z.h₀ z.h₁) (z.t,y) = z.u y}
noncomputable abbrev JBRelativeLiftTrackBaseOf (z : JBRelativeLiftTrackOf E) : Set E :=
  z.S
noncomputable abbrev JBRelativeLiftTrackInitialOf (z : JBRelativeLiftTrackOf E) : Prop :=
  let _ := z.ts
  let _ := z.tb
  let _ := z.pc
  ∀ y, (z.cov.liftHomotopyRel z.F z.he z.h₀ z.h₁) (0,y) = z.u y
noncomputable abbrev JBRelativeLiftTrackFinalOf (z : JBRelativeLiftTrackOf E) : Prop :=
  let _ := z.ts
  let _ := z.tb
  let _ := z.pc
  ∀ y, (z.cov.liftHomotopyRel z.F z.he z.h₀ z.h₁) (1,y) = z.v y
noncomputable abbrev JBRelativeLiftTrackFixedOf (z : JBRelativeLiftTrackOf E) : Prop :=
  let _ := z.ts
  let _ := z.tb
  let _ := z.pc
  (z.cov.liftHomotopyRel z.F z.he z.h₀ z.h₁) (z.t,z.x) = z.u z.x

end
section
structure JBNeighborhoodGluingOf (E : Type) [TopologicalSpace E] where
  A : Set (Set E)
  f : ∀ s ∈ A, C(s, ℝ)
  h : ∀ s (hs : s ∈ A) t (ht : t ∈ A) x (hx : x ∈ s) (hy : x ∈ t), f s hs ⟨x,hx⟩ = f t ht ⟨x,hy⟩
  cover : ∀ x : E, ∃ s ∈ A, s ∈ nhds x
  S : Set E
  hs : S ∈ A
  x : S
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBNeighborhoodGluingPointOf (z : JBNeighborhoodGluingOf E) : ℝ :=
  (ContinuousMap.liftCover' z.A z.f z.h z.cover) z.x
noncomputable abbrev JBNeighborhoodGluingBaseOf (z : JBNeighborhoodGluingOf E) : ℝ :=
  z.f z.S z.hs z.x
noncomputable abbrev JBNeighborhoodGluingRestrictOf (z : JBNeighborhoodGluingOf E) : Prop :=
  (ContinuousMap.liftCover' z.A z.f z.h z.cover).restrict z.S = z.f z.S z.hs
noncomputable abbrev JBNeighborhoodGluingContinuousOf (z : JBNeighborhoodGluingOf E) : Prop :=
  Continuous (ContinuousMap.liftCover' z.A z.f z.h z.cover)
noncomputable abbrev JBNeighborhoodGluingEveryOf (z : JBNeighborhoodGluingOf E) : Prop :=
  ∀ s (hs : s ∈ z.A), (ContinuousMap.liftCover' z.A z.f z.h z.cover).restrict s = z.f s hs

end
section
structure JBCompactFunctionImageOf (E : Type) [TopologicalSpace E] where
  f : BoundedContinuousFunction E ℝ
  g : BoundedContinuousFunction E ℝ
  hf : HasCompactSupport f
  hg : HasCompactSupport g
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompactFunctionImagePointOf (z : JBCompactFunctionImageOf E) : ℝ :=
  UniformOnFun.toFun _ z.f.toContinuousMap.toUniformOnFunIsCompact z.x
noncomputable abbrev JBCompactFunctionImageBaseOf (z : JBCompactFunctionImageOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBCompactFunctionImageMemberOf (z : JBCompactFunctionImageOf E) : Prop :=
  z.f ∈ (compactlySupported E ℝ)
noncomputable abbrev JBCompactFunctionImageSumOf (z : JBCompactFunctionImageOf E) : Prop :=
  z.f + z.g ∈ (compactlySupported E ℝ)
noncomputable abbrev JBCompactFunctionImageProductOf (z : JBCompactFunctionImageOf E) : Prop :=
  z.f * z.g ∈ (compactlySupported E ℝ)

end
section
structure JBAffineImagePointOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  e : E ≃ᴬ[ℝ] E
  S : AffineSubspace ℝ E
  x : S
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBAffineImagePointPointOf (z : JBAffineImagePointOf E) : E :=
  let _ : Nonempty z.S := ⟨z.x⟩
  ((z.e.affineSubspaceMap z.S) z.x : E)
noncomputable abbrev JBAffineImagePointBaseOf (z : JBAffineImagePointOf E) : E :=
  let _ : Nonempty z.S := ⟨z.x⟩
  z.e (z.S.subtypeA z.x)
noncomputable abbrev JBAffineImagePointInclusionOf (z : JBAffineImagePointOf E) : Prop :=
  let _ : Nonempty z.S := ⟨z.x⟩
  z.S.subtypeA z.x = (z.x : E)
noncomputable abbrev JBAffineImagePointReturnOf (z : JBAffineImagePointOf E) : Prop :=
  let _ : Nonempty z.S := ⟨z.x⟩
  (z.e.affineSubspaceMap z.S).symm ((z.e.affineSubspaceMap z.S) z.x) = z.x
noncomputable abbrev JBAffineImagePointContinuousOf (z : JBAffineImagePointOf E) : Prop :=
  let _ : Nonempty z.S := ⟨z.x⟩
  Continuous (z.e.affineSubspaceMap z.S)

end
section
structure JBSingletonWeightDataOf (E : Type) [TopologicalSpace E] where
  [dec : DecidableEq E]
  [pre : PrespectralSpace E]
  x : E
  y : E
  h : y ≠ x
  c : ℝ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSingletonWeightDataPointOf (z : JBSingletonWeightDataOf E) : ℝ :=
  let _ := z.dec
  (Function.locallyFinsuppWithin.single z.x z.c) z.x
noncomputable abbrev JBSingletonWeightDataBaseOf (z : JBSingletonWeightDataOf E) : ℝ :=
  z.c
noncomputable abbrev JBSingletonWeightDataAwayOf (z : JBSingletonWeightDataOf E) : Prop :=
  let _ := z.dec
  (Function.locallyFinsuppWithin.single z.x z.c) z.y = 0
noncomputable abbrev JBSingletonWeightDataMapOf (z : JBSingletonWeightDataOf E) : Prop :=
  let _ := z.dec
  let _ := z.pre
  (Function.locallyFinsupp.map id (fun _ : E => (1 : ℝ)) isSpectralMap_id (Function.locallyFinsuppWithin.single z.x z.c)) = (Function.locallyFinsuppWithin.single z.x z.c)
noncomputable abbrev JBSingletonWeightDataMassOf (z : JBSingletonWeightDataOf E) : Prop :=
  let _ := z.dec
  let _ := z.pre
  (Function.locallyFinsupp.map id (fun _ : E => (1 : ℝ)) isSpectralMap_id (Function.locallyFinsuppWithin.single z.x z.c)) z.x = z.c

end
section
structure JBActionCopiesOf (E : Type) [TopologicalSpace E] where
  x : E
  S : Set E
  h : IsOpen S
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBActionCopiesPointOf (z : JBActionCopiesOf E) : E :=
  (DomMulAct.mkHomeomorph (M := E)).symm ((DomMulAct.mkHomeomorph (M := E)) z.x)
noncomputable abbrev JBActionCopiesBaseOf (z : JBActionCopiesOf E) : E :=
  z.x
noncomputable abbrev JBActionCopiesOpenOf (z : JBActionCopiesOf E) : Prop :=
  IsOpen ((DomMulAct.mkHomeomorph (M := E)) '' z.S)
noncomputable abbrev JBActionCopiesReturnOf (z : JBActionCopiesOf E) : Prop :=
  (DomAddAct.mkHomeomorph (M := E)).symm ((DomAddAct.mkHomeomorph (M := E)) z.x) = z.x
noncomputable abbrev JBActionCopiesImageOf (z : JBActionCopiesOf E) : Prop :=
  IsOpen ((DomAddAct.mkHomeomorph (M := E)) '' z.S)

end
section
structure JBCofiniteSwitchOf (E : Type) [TopologicalSpace E] where
  x : E
  S : Set E
  h : S.Finite
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCofiniteSwitchPointOf (z : JBCofiniteSwitchOf E) : E :=
  (WithTopology.equiv E TopologicalSpace.cofinite) ((CofiniteTopology.of (X := E)) z.x)
noncomputable abbrev JBCofiniteSwitchBaseOf (z : JBCofiniteSwitchOf E) : E :=
  z.x
noncomputable abbrev JBCofiniteSwitchInverseOf (z : JBCofiniteSwitchOf E) : Prop :=
  (CofiniteTopology.of (X := E)).symm ((CofiniteTopology.of (X := E)) z.x) = z.x
noncomputable abbrev JBCofiniteSwitchClosedOf (z : JBCofiniteSwitchOf E) : Prop :=
  IsClosed ((CofiniteTopology.of (X := E)) '' z.S)
noncomputable abbrev JBCofiniteSwitchOpenOf (z : JBCofiniteSwitchOf E) : Prop :=
  IsOpen (((CofiniteTopology.of (X := E)) '' z.S)ᶜ)

end
section
open scoped SetRel
structure JBUniformBasisSampleOf (E : Type) [MetricSpace E] where
  B : FilterBasis (E × E)
  x : E
  hu : B.filter = (inferInstance : UniformSpace E).uniformity
  refl : ∀ r ∈ B, ∀ x, (x,x) ∈ r
  sym : ∀ r ∈ B, ∃ t ∈ B, t ⊆ Prod.swap ⁻¹' r
  comp : ∀ r ∈ B, ∃ t ∈ B, t ○ t ⊆ r
  hr : ∀ r ∈ B.filter, ∀ x, (x,x) ∈ r
  hs : ∀ r ∈ B.filter, Prod.swap ⁻¹' r ∈ B.filter
  hc : ∀ r ∈ B.filter, ∃ t ∈ B.filter, t ○ t ⊆ r
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBUniformBasisSampleBallOf (z : JBUniformBasisSampleOf E) : Set E :=
  {y : E | ∀ r ∈ (UniformSpace.Core.mkOfBasis z.B z.refl z.sym z.comp).uniformity, (z.x,y) ∈ r}
noncomputable abbrev JBUniformBasisSampleBaseOf (z : JBUniformBasisSampleOf E) : Set E :=
  {y : E | ∀ r ∈ (inferInstance : UniformSpace E).uniformity, (z.x,y) ∈ r}
noncomputable abbrev JBUniformBasisSampleCoreOf (z : JBUniformBasisSampleOf E) : Prop :=
  (UniformSpace.Core.mkOfBasis z.B z.refl z.sym z.comp) = (inferInstance : UniformSpace E).toCore
noncomputable abbrev JBUniformBasisSampleTwoOf (z : JBUniformBasisSampleOf E) : Prop :=
  (UniformSpace.Core.mkOfBasis z.B z.refl z.sym z.comp) = (UniformSpace.Core.mk' z.B.filter z.hr z.hs z.hc)
noncomputable abbrev JBUniformBasisSampleBasisOf (z : JBUniformBasisSampleOf E) : Prop :=
  (UniformSpace.Core.mk' z.B.filter z.hr z.hs z.hc).uniformity = (inferInstance : UniformSpace E).uniformity

end
section
structure JBTranslatedFiltersOf (E : Type) [TopologicalSpace E] where
  [gm : Group E]
  [ga : AddGroup E]
  B : GroupFilterBasis E
  C : AddGroupFilterBasis E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBTranslatedFiltersPointOf (z : JBTranslatedFiltersOf E) : Set E :=
  let _ := z.gm
  {y : E | ∀ U ∈ z.B.N z.x, y ∈ U}
noncomputable abbrev JBTranslatedFiltersBaseOf (z : JBTranslatedFiltersOf E) : Set E :=
  let _ := z.gm
  {y : E | ∀ U ∈ @nhds E z.B.topology z.x, y ∈ U}
noncomputable abbrev JBTranslatedFiltersIdentityOf (z : JBTranslatedFiltersOf E) : Prop :=
  let _ := z.gm
  z.B.N 1 = z.B.toFilterBasis.filter
noncomputable abbrev JBTranslatedFiltersAddOf (z : JBTranslatedFiltersOf E) : Prop :=
  let _ := z.ga
  @nhds E z.C.topology z.x = z.C.N z.x
noncomputable abbrev JBTranslatedFiltersZeroOf (z : JBTranslatedFiltersOf E) : Prop :=
  let _ := z.ga
  z.C.N 0 = z.C.toFilterBasis.filter

end
section
structure JBCommonCoinductionOf (E : Type) [TopologicalSpace E] where
  [gm : Group E]
  [ga : AddGroup E]
  f : E → E
  S : Set E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCommonCoinductionInverseOf (z : JBCommonCoinductionOf E) : Set E :=
  z.f ⁻¹' z.S
noncomputable abbrev JBCommonCoinductionPointsOf (z : JBCommonCoinductionOf E) : Set E :=
  {x | z.f x ∈ z.S}
noncomputable abbrev JBCommonCoinductionmultiplicativeContinuousOf (z : JBCommonCoinductionOf E) : Prop :=
  let _ := z.gm
  @Continuous E E inferInstance (GroupTopology.coinduced z.f).toTopologicalSpace z.f
noncomputable abbrev JBCommonCoinductionmultiplicativeOpenOf (z : JBCommonCoinductionOf E) : Prop :=
  let _ := z.gm
  @IsOpen E (GroupTopology.coinduced z.f).toTopologicalSpace z.S → IsOpen (z.f ⁻¹' z.S)
noncomputable abbrev JBCommonCoinductionadditiveContinuousOf (z : JBCommonCoinductionOf E) : Prop :=
  let _ := z.ga
  @Continuous E E inferInstance (AddGroupTopology.coinduced z.f).toTopologicalSpace z.f
noncomputable abbrev JBCommonCoinductionadditiveOpenOf (z : JBCommonCoinductionOf E) : Prop :=
  let _ := z.ga
  @IsOpen E (AddGroupTopology.coinduced z.f).toTopologicalSpace z.S → IsOpen (z.f ⁻¹' z.S)

end
section
structure JBMultilinearUniformViewOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  ι : Type
  [fi : Fintype ι]
  f : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ
  g : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ
  x : ι → E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBMultilinearUniformViewImageOf (z : JBMultilinearUniformViewOf E) : ℝ :=
  UniformOnFun.toFun _ z.f.toUniformOnFun z.x
noncomputable abbrev JBMultilinearUniformViewValueOf (z : JBMultilinearUniformViewOf E) : ℝ :=
  z.f z.x
noncomputable abbrev JBMultilinearUniformViewContOf (z : JBMultilinearUniformViewOf E) : Prop :=
  Continuous (UniformOnFun.toFun _ z.f.toUniformOnFun)
noncomputable abbrev JBMultilinearUniformViewAgreementOf (z : JBMultilinearUniformViewOf E) : Prop :=
  z.f.toUniformOnFun = z.g.toUniformOnFun → z.f = z.g
noncomputable abbrev JBMultilinearUniformViewSecondOf (z : JBMultilinearUniformViewOf E) : Prop :=
  UniformOnFun.toFun _ z.g.toUniformOnFun z.x = z.g z.x

end
section
structure JBBilinearDualityOf (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  p : E →ₗ[ℝ] E →ₗ[ℝ] ℝ
  [perf : p.IsContPerfPair]
  x : E
  y : E
  f : StrongDual ℝ E
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
noncomputable abbrev JBBilinearDualityDualOf (z : JBBilinearDualityOf E) : ℝ :=
  let _ := z.perf
  z.p.toContPerfPair z.x z.y
noncomputable abbrev JBBilinearDualityValueOf (z : JBBilinearDualityOf E) : ℝ :=
  z.p z.x z.y
noncomputable abbrev JBBilinearDualityReverseOf (z : JBBilinearDualityOf E) : Prop :=
  let _ := z.perf
  z.p.flip.toContPerfPair z.y z.x = z.p z.x z.y
noncomputable abbrev JBBilinearDualityRecoverOf (z : JBBilinearDualityOf E) : Prop :=
  let _ := z.perf
  z.p.toContPerfPair.symm (z.p.toContPerfPair z.x) = z.x
noncomputable abbrev JBBilinearDualityOntoOf (z : JBBilinearDualityOf E) : Prop :=
  let _ := z.perf
  z.p.toContPerfPair (z.p.toContPerfPair.symm z.f) = z.f

end
section
structure JBUniqueOperationsOf (E : Type) [TopologicalSpace E] where
  [u : Unique E]
  [mul : Mul E]
  [add : Add E]
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBUniqueOperationsProductOf (z : JBUniqueOperationsOf E) : E :=
  let _ := z.u
  let _ := z.mul
  let _ := z.add
  (ContinuousMulEquiv.ofUnique (M := E) (N := E)) z.x
noncomputable abbrev JBUniqueOperationsPointOf (z : JBUniqueOperationsOf E) : E :=
  z.x
noncomputable abbrev JBUniqueOperationsMulOf (z : JBUniqueOperationsOf E) : Prop :=
  let _ := z.u
  let _ := z.mul
  let _ := z.add
  Continuous (ContinuousMulEquiv.ofUnique (M := E) (N := E)).symm
noncomputable abbrev JBUniqueOperationsSumOf (z : JBUniqueOperationsOf E) : Prop :=
  let _ := z.u
  let _ := z.mul
  let _ := z.add
  (ContinuousAddEquiv.ofUnique (M := E) (N := E)) z.x = z.x
noncomputable abbrev JBUniqueOperationsAddOf (z : JBUniqueOperationsOf E) : Prop :=
  let _ := z.u
  let _ := z.mul
  let _ := z.add
  Continuous (ContinuousAddEquiv.ofUnique (M := E) (N := E)).symm

end
section
structure JBPositiveUnitPairOf where
  u : (Nonneg ℝ)ˣ
  p : {r : ℝ // 0 < r}
noncomputable abbrev JBPositiveUnitPairImageOf (z : JBPositiveUnitPairOf) : ℝ :=
  (Nonneg.unitsHomeomorphPos ℝ) z.u |>.val
noncomputable abbrev JBPositiveUnitPairUnitOf (z : JBPositiveUnitPairOf) : ℝ :=
  z.u.val.val
noncomputable abbrev JBPositiveUnitPairPosOf (z : JBPositiveUnitPairOf) : Prop :=
  0 < z.u.val.val
noncomputable abbrev JBPositiveUnitPairReturnOf (z : JBPositiveUnitPairOf) : Prop :=
  (Nonneg.unitsHomeomorphPos ℝ) ((Nonneg.unitsHomeomorphPos ℝ).symm z.p) = z.p
noncomputable abbrev JBPositiveUnitPairBackOf (z : JBPositiveUnitPairOf) : Prop :=
  (Nonneg.unitsHomeomorphPos ℝ).symm ((Nonneg.unitsHomeomorphPos ℝ) z.u) = z.u

end
section
structure JBAdicOpenPowerOf (E : Type) [CommRing E] where
  I : Ideal E
  n : ℕ
  x : E
  y : E
variable {E : Type} [CommRing E]
noncomputable abbrev JBAdicOpenPowerOpenOf (z : JBAdicOpenPowerOf E) : Set E :=
  let _ := z.I.adicTopology
  (↑(z.I.openAddSubgroup z.n) : Set E)
noncomputable abbrev JBAdicOpenPowerPowerOf (z : JBAdicOpenPowerOf E) : Set E :=
  (↑(z.I ^ z.n) : Set E)
noncomputable abbrev JBAdicOpenPowerTopologyOf (z : JBAdicOpenPowerOf E) : Prop :=
  let _ := z.I.adicTopology
  IsOpen (↑(z.I ^ z.n) : Set E)
noncomputable abbrev JBAdicOpenPowerZeroOf (z : JBAdicOpenPowerOf E) : Prop :=
  let _ := z.I.adicTopology
  (0 : E) ∈ z.I.openAddSubgroup z.n
noncomputable abbrev JBAdicOpenPowerDifferenceOf (z : JBAdicOpenPowerOf E) : Prop :=
  let _ := z.I.adicTopology
  z.x ∈ z.I ^ z.n → z.y ∈ z.I ^ z.n → z.x - z.y ∈ z.I.openAddSubgroup z.n

end
section
open scoped Pointwise
structure JBCombinedBasesOf (E : Type) [CommRing E] where
  R : RingFilterBasis E
  M : AddGroupFilterBasis E
  s : ∀ {U}, U ∈ M → ∃ V ∈ R, ∃ W ∈ M, V • W ⊆ U
  l : ∀ (c : E) {U}, U ∈ M → ∃ V ∈ M, V ⊆ (fun x ↦ c • x) ⁻¹' U
  r : ∀ (x : E) {U}, U ∈ M → ∃ V ∈ R, V ⊆ (fun c ↦ c • x) ⁻¹' U
  U : Set E
  h : U ∈ M
  x : E
variable {E : Type} [CommRing E]
noncomputable abbrev JBCombinedBasesKernelOf (z : JBCombinedBasesOf E) : Set E :=
  let _ := z.R.topology
  let B := ModuleFilterBasis.ofBases z.R z.M z.s z.l z.r
  {y : E | ∀ V ∈ B, y ∈ V}
noncomputable abbrev JBCombinedBasesSourceOf (z : JBCombinedBasesOf E) : Set E :=
  {y : E | ∀ V ∈ z.M, y ∈ V}
noncomputable abbrev JBCombinedBasesTopologyOf (z : JBCombinedBasesOf E) : Prop :=
  let _ := z.R.topology
  let B := ModuleFilterBasis.ofBases z.R z.M z.s z.l z.r
  B.topology = z.M.topology
noncomputable abbrev JBCombinedBasesLeftOf (z : JBCombinedBasesOf E) : Prop :=
  let _ := z.R.topology
  let B := ModuleFilterBasis.ofBases z.R z.M z.s z.l z.r
  ∃ V ∈ B, V ⊆ (fun y : E ↦ z.x • y) ⁻¹' z.U
noncomputable abbrev JBCombinedBasesJointOf (z : JBCombinedBasesOf E) : Prop :=
  let _ := z.R.topology
  let B := ModuleFilterBasis.ofBases z.R z.M z.s z.l z.r
  ∃ V ∈ nhds (0 : E), ∃ W ∈ B, V • W ⊆ z.U

end
section
structure JBOpensCoinsertionOf (E : Type) [TopologicalSpace E] where
  U : TopologicalSpace.Opens E
  S : Set E
  h : S ⊆ interior S
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBOpensCoinsertionUnderlyingOf (z : JBOpensCoinsertionOf E) : Set E :=
  TopologicalSpace.Opens.frameHom z.U
noncomputable abbrev JBOpensCoinsertionSourceOf (z : JBOpensCoinsertionOf E) : Set E :=
  (↑z.U : Set E)
noncomputable abbrev JBOpensCoinsertionIntersectOf (z : JBOpensCoinsertionOf E) : Prop :=
  TopologicalSpace.Opens.frameHom (z.U ⊓ TopologicalSpace.Opens.interior z.S) = TopologicalSpace.Opens.frameHom z.U ∩ interior z.S
noncomputable abbrev JBOpensCoinsertionChoiceOf (z : JBOpensCoinsertionOf E) : Prop :=
  TopologicalSpace.Opens.gi.choice z.S z.h = TopologicalSpace.Opens.interior z.S
noncomputable abbrev JBOpensCoinsertionRetainOf (z : JBOpensCoinsertionOf E) : Prop :=
  (↑(TopologicalSpace.Opens.gi.choice z.S z.h) : Set E) = z.S

end
section
structure JBPointedOpenComapOf (E : Type) [TopologicalSpace E] where
  f : ContinuousMap E E
  x : E
  U : TopologicalSpace.OpenNhdsOf (f x)
  V : TopologicalSpace.OpenNhdsOf (f x)
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPointedOpenComapPreimageOf (z : JBPointedOpenComapOf E) : Set E :=
  (↑(TopologicalSpace.OpenNhdsOf.comap z.f z.x z.U) : Set E)
noncomputable abbrev JBPointedOpenComapPlainOf (z : JBPointedOpenComapOf E) : Set E :=
  z.f ⁻¹' (↑z.U : Set E)
noncomputable abbrev JBPointedOpenComapContainsOf (z : JBPointedOpenComapOf E) : Prop :=
  z.x ∈ TopologicalSpace.OpenNhdsOf.comap z.f z.x z.U
noncomputable abbrev JBPointedOpenComapIntersectionOf (z : JBPointedOpenComapOf E) : Prop :=
  TopologicalSpace.OpenNhdsOf.comap z.f z.x (z.U ⊓ z.V) = TopologicalSpace.OpenNhdsOf.comap z.f z.x z.U ⊓ TopologicalSpace.OpenNhdsOf.comap z.f z.x z.V
noncomputable abbrev JBPointedOpenComapUnionOf (z : JBPointedOpenComapOf E) : Prop :=
  TopologicalSpace.OpenNhdsOf.comap z.f z.x (z.U ⊔ z.V) = TopologicalSpace.OpenNhdsOf.comap z.f z.x z.U ⊔ TopologicalSpace.OpenNhdsOf.comap z.f z.x z.V

end
section
structure JBClopenUpperCarrierOf (E : Type) [TopologicalSpace E] where
  [le : PartialOrder E]
  U : ClopenUpperSet E
  x : E
  y : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBClopenUpperCarrierUpperOf (z : JBClopenUpperCarrierOf E) : Set E :=
  let _ := z.le
  (↑z.U.toUpperSet : Set E)
noncomputable abbrev JBClopenUpperCarrierPlainOf (z : JBClopenUpperCarrierOf E) : Set E :=
  let _ := z.le
  ClopenUpperSet.Simps.coe z.U
noncomputable abbrev JBClopenUpperCarrierRelationOf (z : JBClopenUpperCarrierOf E) : Prop :=
  let _ := z.le
  z.x ∈ z.U → z.x ≤ z.y → z.y ∈ z.U
noncomputable abbrev JBClopenUpperCarrierOpenOf (z : JBClopenUpperCarrierOf E) : Prop :=
  let _ := z.le
  IsOpen (↑z.U.toUpperSet : Set E)
noncomputable abbrev JBClopenUpperCarrierClosedOf (z : JBClopenUpperCarrierOf E) : Prop :=
  let _ := z.le
  IsClosed (↑z.U.toUpperSet : Set E)

end
section
structure JBChosenGeneratingTopologyOf (E : Type) [TopologicalSpace E] where
  U : Set (Set E)
  h : {S | @IsOpen E (TopologicalSpace.generateFrom U) S} ⊆ U
  x : E
  T : Set E
  ht : T ∈ U
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBChosenGeneratingTopologyImageOf (z : JBChosenGeneratingTopologyOf E) : E :=
  (WithTopology.equiv E ((TopologicalSpace.gciGenerateFrom E).choice (OrderDual.toDual z.U) z.h)) ((WithTopology.equiv E ((TopologicalSpace.gciGenerateFrom E).choice (OrderDual.toDual z.U) z.h)).symm z.x)
noncomputable abbrev JBChosenGeneratingTopologyOriginalOf (z : JBChosenGeneratingTopologyOf E) : E :=
  z.x
noncomputable abbrev JBChosenGeneratingTopologyRetainOf (z : JBChosenGeneratingTopologyOf E) : Prop :=
  (TopologicalSpace.gciGenerateFrom E).choice (OrderDual.toDual z.U) z.h = TopologicalSpace.generateFrom z.U
noncomputable abbrev JBChosenGeneratingTopologyOpenOf (z : JBChosenGeneratingTopologyOf E) : Prop :=
  @IsOpen E (TopologicalSpace.generateFrom z.U) z.T
noncomputable abbrev JBChosenGeneratingTopologyAllOf (z : JBChosenGeneratingTopologyOf E) : Prop :=
  {S | @IsOpen E (TopologicalSpace.generateFrom z.U) S} = z.U

end
section
structure JBGeneratingTestsOf (E : Type) [TopologicalSpace E] where
  ι : Type
  X : ι → Type
  [tx : ∀ i, TopologicalSpace (X i)]
  [h : Topology.IsGeneratedBy X E]
  x : E
  y : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBGeneratingTestsPointOf (z : JBGeneratingTestsOf E) : E :=
  let _ := z.tx
  let _ := z.h
  (Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E)) ((Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E)).symm z.x)
noncomputable abbrev JBGeneratingTestsOriginalOf (z : JBGeneratingTestsOf E) : E :=
  z.x
noncomputable abbrev JBGeneratingTestsEqualityOf (z : JBGeneratingTestsOf E) : Prop :=
  let _ := z.tx
  let _ := z.h
  (Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E)).symm z.x = (Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E)).symm z.y ↔ z.x = z.y
noncomputable abbrev JBGeneratingTestsProjectionOf (z : JBGeneratingTestsOf E) : Prop :=
  let _ := z.tx
  let _ := z.h
  Continuous (Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E))
noncomputable abbrev JBGeneratingTestsLiftOf (z : JBGeneratingTestsOf E) : Prop :=
  let _ := z.tx
  let _ := z.h
  Continuous (Topology.IsGeneratedBy.homeomorph (X := z.X) (Y := E)).symm

end
section
structure JBProjectiveCoordinateOf (E : Type) [Field E] where
  [dec : DecidableEq E]
  x : E
  p : Projectivization E (Fin 2 → E)
variable {E : Type} [Field E]
noncomputable abbrev JBProjectiveCoordinateAffineOf (z : JBProjectiveCoordinateOf E) : Set E :=
  let _ := z.dec
  {u : E | (OnePoint.equivProjectivization E) (u : OnePoint E) = (OnePoint.equivProjectivization E) (z.x : OnePoint E)}
noncomputable abbrev JBProjectiveCoordinateCoordinateOf (z : JBProjectiveCoordinateOf E) : Set E :=
  {z.x}
noncomputable abbrev JBProjectiveCoordinateValueOf (z : JBProjectiveCoordinateOf E) : Prop :=
  let _ := z.dec
  (OnePoint.equivProjectivization E) (z.x : OnePoint E) = Projectivization.mk E ![z.x, 1] (by simp)
noncomputable abbrev JBProjectiveCoordinatePointOf (z : JBProjectiveCoordinateOf E) : Prop :=
  let _ := z.dec
  (OnePoint.equivProjectivization E) ((OnePoint.equivProjectivization E).symm z.p) = z.p
noncomputable abbrev JBProjectiveCoordinateRecoverOf (z : JBProjectiveCoordinateOf E) : Prop :=
  let _ := z.dec
  (OnePoint.equivProjectivization E).symm ((OnePoint.equivProjectivization E) (z.x : OnePoint E)) = (z.x : OnePoint E)

end
section
structure JBAdditivePathGroupOf (E : Type) [TopologicalSpace E] where
  [ga : AddGroup E]
  [gt : IsTopologicalAddGroup E]
  [lc : LocallyPathConnectedSpace E]
  x : E
  y : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAdditivePathGroupCarrierOf (z : JBAdditivePathGroupOf E) : Set E :=
  let _ := z.ga
  let _ := z.gt
  let _ := z.lc
  (↑(OpenNormalAddSubgroup.pathComponentZero E) : Set E)
noncomputable abbrev JBAdditivePathGroupComponentOf (z : JBAdditivePathGroupOf E) : Set E :=
  let _ := z.ga
  pathComponent (0 : E)
noncomputable abbrev JBAdditivePathGroupOpenOf (z : JBAdditivePathGroupOf E) : Prop :=
  let _ := z.ga
  let _ := z.gt
  let _ := z.lc
  IsOpen (↑(OpenNormalAddSubgroup.pathComponentZero E) : Set E)
noncomputable abbrev JBAdditivePathGroupContainsOf (z : JBAdditivePathGroupOf E) : Prop :=
  let _ := z.ga
  let _ := z.gt
  let _ := z.lc
  (0 : E) ∈ (OpenNormalAddSubgroup.pathComponentZero E)
noncomputable abbrev JBAdditivePathGroupSubtractOf (z : JBAdditivePathGroupOf E) : Prop :=
  let _ := z.ga
  let _ := z.gt
  let _ := z.lc
  z.x ∈ (OpenNormalAddSubgroup.pathComponentZero E) → z.y ∈ (OpenNormalAddSubgroup.pathComponentZero E) → z.x - z.y ∈ (OpenNormalAddSubgroup.pathComponentZero E)

end
section
structure JBHomotopyUnitsOf (E : Type) [TopologicalSpace E] where
  [h : HSpace E]
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBHomotopyUnitsEndOf (z : JBHomotopyUnitsOf E) : E :=
  let _ := z.h
  HSpace.eHmul (1, z.x)
noncomputable abbrev JBHomotopyUnitsPointOf (z : JBHomotopyUnitsOf E) : E :=
  z.x
noncomputable abbrev JBHomotopyUnitsStartOf (z : JBHomotopyUnitsOf E) : Prop :=
  let _ := z.h
  HSpace.eHmul (0, z.x) = HSpace.hmul (HSpace.e, z.x)
noncomputable abbrev JBHomotopyUnitsInitialOf (z : JBHomotopyUnitsOf E) : Prop :=
  let _ := z.h
  HSpace.hmulE (0, z.x) = HSpace.hmul (z.x, HSpace.e)
noncomputable abbrev JBHomotopyUnitsFinalOf (z : JBHomotopyUnitsOf E) : Prop :=
  let _ := z.h
  HSpace.hmulE (1, z.x) = z.x

end
section
structure JBLocalizationContinuityOf (E : Type) [CommRing E] where
  [t : TopologicalSpace E]
  M : Submonoid E
  U : Set (Localization M)
  h : IsOpen U
variable {E : Type} [CommRing E]
noncomputable abbrev JBLocalizationContinuityInverseOf (z : JBLocalizationContinuityOf E) : Set E :=
  (Localization.monoidOf z.M).toFun ⁻¹' z.U
noncomputable abbrev JBLocalizationContinuityPlainOf (z : JBLocalizationContinuityOf E) : Set E :=
  {x : E | (Localization.monoidOf z.M).toFun x ∈ z.U}
noncomputable abbrev JBLocalizationContinuityTopologyOf (z : JBLocalizationContinuityOf E) : Prop :=
  let _ := z.t
  Localization.ringTopology (M := z.M) = RingTopology.coinduced (Localization.monoidOf z.M).toFun
noncomputable abbrev JBLocalizationContinuityContinuousOf (z : JBLocalizationContinuityOf E) : Prop :=
  let _ := z.t
  @Continuous E (Localization z.M) z.t (Localization.ringTopology (M := z.M)).toTopologicalSpace (Localization.monoidOf z.M).toFun
noncomputable abbrev JBLocalizationContinuityPreimageOf (z : JBLocalizationContinuityOf E) : Prop :=
  let _ := z.t
  IsOpen ((Localization.monoidOf z.M).toFun ⁻¹' z.U)

end
section
structure JBCompletionValuesOf (E : Type) [Field E] where
  Γ : Type
  [lo : LinearOrderedCommGroupWithZero Γ]
  [hv : Valued E Γ]
  x : E
  y : UniformSpace.Completion E
variable {E : Type} [Field E]
noncomputable abbrev JBCompletionValuesFiberOf (z : JBCompletionValuesOf E) : Set E :=
  let _ := z.lo
  let _ := z.hv
  {u : E | Valued.extension (u : UniformSpace.Completion E) = z.hv.v.restrict z.x}
noncomputable abbrev JBCompletionValuesPlainOf (z : JBCompletionValuesOf E) : Set E :=
  let _ := z.lo
  let _ := z.hv
  {u : E | z.hv.v.restrict u = z.hv.v.restrict z.x}
noncomputable abbrev JBCompletionValuesZeroOf (z : JBCompletionValuesOf E) : Prop :=
  let _ := z.lo
  let _ := z.hv
  Valued.extension z.y = 0 ↔ z.y = 0
noncomputable abbrev JBCompletionValuesMapOf (z : JBCompletionValuesOf E) : Prop :=
  let _ := z.lo
  let _ := z.hv
  (Valued.valueGroup₀_equiv_extensionValuation (hv := z.hv)) (z.hv.v.restrict z.x) = (Valued.valueGroup₀_hom_extensionValuation (hv := z.hv)) (z.hv.v.restrict z.x)
noncomputable abbrev JBCompletionValuesReturnOf (z : JBCompletionValuesOf E) : Prop :=
  let _ := z.lo
  let _ := z.hv
  (Valued.valueGroup₀_equiv_extensionValuation (hv := z.hv)).symm ((Valued.valueGroup₀_hom_extensionValuation (hv := z.hv)) (z.hv.v.restrict z.x)) = (z.hv.v.restrict z.x)

end
section
structure JBFiberwiseCompositionOf (E : Type) [TopologicalSpace E] where
  Y : Type
  X : Type
  f : E → Y
  g : Y → X
  a : Function.Fiber (g ∘ f)
  b : Function.Fiber (f ∘ (TopologicalSpace.Fiber.sigmaIncl (g ∘ f) a))
  x : b.val
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBFiberwiseCompositionInclusionOf (z : JBFiberwiseCompositionOf E) : E :=
  TopologicalSpace.Fiber.sigmaIncl (z.g ∘ z.f) z.a z.x.val
noncomputable abbrev JBFiberwiseCompositionPointOf (z : JBFiberwiseCompositionOf E) : E :=
  z.x.val.val
noncomputable abbrev JBFiberwiseCompositionUnionOf (z : JBFiberwiseCompositionOf E) : Prop :=
  TopologicalSpace.Fiber.sigmaIsoHom (z.g ∘ z.f) ⟨z.a, z.x.val⟩ = z.x.val.val
noncomputable abbrev JBFiberwiseCompositionNestedOf (z : JBFiberwiseCompositionOf E) : Prop :=
  (TopologicalSpace.Fiber.sigmaInclIncl z.f z.g z.a z.b z.x).val = z.x.val.val
noncomputable abbrev JBFiberwiseCompositionContinuousOf (z : JBFiberwiseCompositionOf E) : Prop :=
  Continuous (TopologicalSpace.Fiber.sigmaInclIncl z.f z.g z.a z.b)

end
section
structure JBShrinkingChainOf (E : Type) [TopologicalSpace E] where
  ι : Type
  u : ι → Set E
  s : Set E
  p : Set E → Prop
  c : Set (ShrinkingLemma.PartialRefinement u s p)
  chain : IsChain (· ≤ ·) c
  ne : c.Nonempty
  fin : ∀ x ∈ s, {i | x ∈ u i}.Finite
  cover : s ⊆ ⋃ i, u i
  i : ι
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBShrinkingChainSupOf (z : JBShrinkingChainOf E) : Set E :=
  (ShrinkingLemma.PartialRefinement.chainSup z.c z.chain z.ne z.fin z.cover) z.i
noncomputable abbrev JBShrinkingChainPatchOf (z : JBShrinkingChainOf E) : Set E :=
  (ShrinkingLemma.PartialRefinement.find z.c z.ne z.i) z.i
noncomputable abbrev JBShrinkingChainMemberOf (z : JBShrinkingChainOf E) : Prop :=
  (ShrinkingLemma.PartialRefinement.find z.c z.ne z.i) ∈ z.c
noncomputable abbrev JBShrinkingChainCarrierOf (z : JBShrinkingChainOf E) : Prop :=
  (ShrinkingLemma.PartialRefinement.chainSup z.c z.chain z.ne z.fin z.cover).carrier = ShrinkingLemma.PartialRefinement.chainSupCarrier z.c
noncomputable abbrev JBShrinkingChainPredicateOf (z : JBShrinkingChainOf E) : Prop :=
  z.i ∈ ShrinkingLemma.PartialRefinement.chainSupCarrier z.c → z.p ((ShrinkingLemma.PartialRefinement.chainSup z.c z.chain z.ne z.fin z.cover) z.i)

end
section
structure JBChartPairDataOf (E : Type) [TopologicalSpace E] where
  B : Type
  F : Type
  [tb : TopologicalSpace B]
  [tf : TopologicalSpace F]
  p : E → B
  e : Bundle.Trivialization F p
  x : e.source
  y : e.target
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBChartPairDataInverseOf (z : JBChartPairDataOf E) : E :=
  let _ := z.tb
  let _ := z.tf
  Bundle.Trivialization.Simps.symm_apply z.p z.e z.y.val
noncomputable abbrev JBChartPairDataRestrictedOf (z : JBChartPairDataOf E) : E :=
  let _ := z.tb
  let _ := z.tf
  z.e.toPretrivialization.setSymm z.y
noncomputable abbrev JBChartPairDataProjectionOf (z : JBChartPairDataOf E) : Prop :=
  let _ := z.tb
  let _ := z.tf
  z.p (Bundle.Trivialization.Simps.symm_apply z.p z.e z.y.val) = z.y.val.1
noncomputable abbrev JBChartPairDataForwardOf (z : JBChartPairDataOf E) : Prop :=
  let _ := z.tb
  let _ := z.tf
  (Bundle.Trivialization.Simps.apply z.p z.e z.x.val).1 = z.p z.x.val
noncomputable abbrev JBChartPairDataRecoverOf (z : JBChartPairDataOf E) : Prop :=
  let _ := z.tb
  let _ := z.tf
  Bundle.Trivialization.Simps.symm_apply z.p z.e (Bundle.Trivialization.Simps.apply z.p z.e z.x.val) = z.x.val

end
section
structure JBCoveredCoordinateOf (E : Type) [TopologicalSpace E] where
  B : Type
  I : Type
  [tb : TopologicalSpace B]
  [ti : TopologicalSpace I]
  [ne : Nonempty I]
  f : E → B
  x : E
  h : IsEvenlyCovered f (f x) I
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCoveredCoordinateFiberOf (z : JBCoveredCoordinateOf E) : E :=
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  (z.h.toTrivialization z.x).2.val
noncomputable abbrev JBCoveredCoordinatePointOf (z : JBCoveredCoordinateOf E) : E :=
  z.x
noncomputable abbrev JBCoveredCoordinateBaseOf (z : JBCoveredCoordinateOf E) : Prop :=
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  z.f z.x ∈ z.h.toTrivialization.baseSet
noncomputable abbrev JBCoveredCoordinateModelOf (z : JBCoveredCoordinateOf E) : Prop :=
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  z.f z.x ∈ z.h.toTrivialization'.baseSet
noncomputable abbrev JBCoveredCoordinateProjectionOf (z : JBCoveredCoordinateOf E) : Prop :=
  let _ := z.tb
  let _ := z.ti
  let _ := z.ne
  (z.h.toTrivialization' z.x).1 = z.f z.x

end
section
structure JBSheetConstructionOf (E : Type) [TopologicalSpace E] where
  B : Type
  I : Type
  [tb : TopologicalSpace B]
  [ne : Nonempty (B → E)]
  [ni : Nonempty I]
  [ti : TopologicalSpace I]
  [di : DiscreteTopology I]
  f : E → B
  U : I → Set E
  V : Set B
  op : IsOpen V
  test : ∀ i {W}, W ⊆ V → (IsOpen W ↔ IsOpen (f ⁻¹' W ∩ U i))
  inj : ∀ i, (U i).InjOn f
  surj : ∀ i, (U i).SurjOn f V
  disj : Pairwise (fun i j => Disjoint (U i) (U j))
  cover : f ⁻¹' V ⊆ ⋃ i, U i
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSheetConstructionSourceOf (z : JBSheetConstructionOf E) : Set E :=
  let _ := z.tb
  let _ := z.ne
  let _ := z.ni
  let _ := z.ti
  let _ := z.di
  let e := IsOpen.trivializationDiscrete (f := z.f) z.U z.V z.op z.test z.inj z.surj z.disj z.cover
  e.source
noncomputable abbrev JBSheetConstructionPreimageOf (z : JBSheetConstructionOf E) : Set E :=
  z.f ⁻¹' z.V
noncomputable abbrev JBSheetConstructionOpenOf (z : JBSheetConstructionOf E) : Prop :=
  let _ := z.tb
  let _ := z.ne
  let _ := z.ni
  let _ := z.ti
  let _ := z.di
  let e := IsOpen.trivializationDiscrete (f := z.f) z.U z.V z.op z.test z.inj z.surj z.disj z.cover
  IsOpen e.source
noncomputable abbrev JBSheetConstructionBaseOf (z : JBSheetConstructionOf E) : Prop :=
  let _ := z.tb
  let _ := z.ne
  let _ := z.ni
  let _ := z.ti
  let _ := z.di
  let e := IsOpen.trivializationDiscrete (f := z.f) z.U z.V z.op z.test z.inj z.surj z.disj z.cover
  e.baseSet = z.V
noncomputable abbrev JBSheetConstructionTargetOf (z : JBSheetConstructionOf E) : Prop :=
  let _ := z.tb
  let _ := z.ne
  let _ := z.ni
  let _ := z.ti
  let _ := z.di
  let e := IsOpen.trivializationDiscrete (f := z.f) z.U z.V z.op z.test z.inj z.surj z.disj z.cover
  e.target = Set.prod z.V Set.univ

end
section
open CategoryTheory
structure JBRaisedTopologicalArrowOf (E : Type) [TopologicalSpace E] where
  Y : TopCat.{0}
  f : TopCat.of E ⟶ Y
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBRaisedTopologicalArrowPointOf (z : JBRaisedTopologicalArrowOf E) : E :=
  (TopCat.uliftFunctorObjHomeo.{1,0} (TopCat.of E)).symm ((TopCat.uliftFunctorObjHomeo.{1,0} (TopCat.of E)) z.x)
noncomputable abbrev JBRaisedTopologicalArrowBaseOf (z : JBRaisedTopologicalArrowOf E) : E :=
  z.x
noncomputable abbrev JBRaisedTopologicalArrowNaturalOf (z : JBRaisedTopologicalArrowOf E) : Prop :=
  (TopCat.uliftFunctor.{1,0}.map z.f) ((TopCat.uliftFunctorObjHomeo.{1,0} (TopCat.of E)) z.x) = (TopCat.uliftFunctorObjHomeo.{1,0} z.Y) (z.f z.x)
noncomputable abbrev JBRaisedTopologicalArrowForgetOf (z : JBRaisedTopologicalArrowOf E) : Prop :=
  TopCat.uliftFunctorCompForgetIso.{1,0}.hom.app (TopCat.of E) ((TopCat.uliftFunctorObjHomeo.{1,0} (TopCat.of E)) z.x) = ULift.up z.x
noncomputable abbrev JBRaisedTopologicalArrowCompareOf (z : JBRaisedTopologicalArrowOf E) : Prop :=
  TopCat.uliftFunctorCompForgetIso.{1,0}.inv.app z.Y (ULift.up (z.f z.x)) = (TopCat.uliftFunctorObjHomeo.{1,0} z.Y) (z.f z.x)

end
section
open CategoryTheory CategoryTheory.Limits
structure JBCompactPairChartsOf (E : Type) [TopologicalSpace E] where
  [comp : CompactSpace E]
  [t2 : T2Space E]
  Y : CompHaus.{0}
  x : E
  y : Y
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompactPairChartsPointOf (z : JBCompactPairChartsOf E) : E :=
  let _ := z.comp
  let _ := z.t2
  let X := CompHaus.of E
  (CompHausLike.productCone X z.Y).fst (z.x, z.y)
noncomputable abbrev JBCompactPairChartsBaseOf (z : JBCompactPairChartsOf E) : E :=
  z.x
noncomputable abbrev JBCompactPairChartsProductOf (z : JBCompactPairChartsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let X := CompHaus.of E
  (CompHausLike.productIsLimit X z.Y).lift (CompHausLike.productCone X z.Y) (z.x, z.y) = (z.x, z.y)
noncomputable abbrev JBCompactPairChartsIncludeOf (z : JBCompactPairChartsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let X := CompHaus.of E
  (CompHausLike.coproductCocone X z.Y).inl z.x = Sum.inl z.x
noncomputable abbrev JBCompactPairChartsSumOf (z : JBCompactPairChartsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let X := CompHaus.of E
  (CompHausLike.coproductIsColimit X z.Y).desc (CompHausLike.coproductCocone X z.Y) (Sum.inr z.y) = Sum.inr z.y

end
section
structure JBCompactPresentationsOf (E : Type) [TopologicalSpace E] where
  [comp : CompactSpace E]
  [t2 : T2Space E]
  [td : TotallyDisconnectedSpace E]
  x : E
  u : Ultrafilter E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompactPresentationsPointOf (z : JBCompactPresentationsOf E) : E :=
  let _ := z.comp
  let _ := z.t2
  (CompHaus.projectivePresentation (CompHaus.of E)).f z.u
noncomputable abbrev JBCompactPresentationsBaseOf (z : JBCompactPresentationsOf E) : E :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.td
  (Profinite.projectivePresentation (Profinite.of E)).f z.u
noncomputable abbrev JBCompactPresentationsCompactOf (z : JBCompactPresentationsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  (CompHaus.projectivePresentation (CompHaus.of E)).f (pure z.x : Ultrafilter E) = z.x
noncomputable abbrev JBCompactPresentationsProfiniteOf (z : JBCompactPresentationsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.td
  (Profinite.projectivePresentation (Profinite.of E)).f (pure z.x : Ultrafilter E) = z.x
noncomputable abbrev JBCompactPresentationsSurjOf (z : JBCompactPresentationsOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  let _ := z.td
  Function.Surjective (Profinite.projectivePresentation (Profinite.of E)).f

end
section
open CategoryTheory
structure JBCompactEffectiveCoversOf (E : Type) [TopologicalSpace E] where
  [comp : CompactSpace E]
  [t2 : T2Space E]
  x : (CompHaus.of E).presentation
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBCompactEffectiveCoversPointOf (z : JBCompactEffectiveCoversOf E) : E :=
  let _ := z.comp
  let _ := z.t2
  (Stonean.stoneanToCompHausEffectivePresentation (CompHaus.of E)).f z.x
noncomputable abbrev JBCompactEffectiveCoversBaseOf (z : JBCompactEffectiveCoversOf E) : E :=
  let _ := z.comp
  let _ := z.t2
  (Profinite.profiniteToCompHausEffectivePresentation (CompHaus.of E)).f z.x
noncomputable abbrev JBCompactEffectiveCoversStoneanOf (z : JBCompactEffectiveCoversOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  EffectiveEpi (Stonean.stoneanToCompHausEffectivePresentation (CompHaus.of E)).f
noncomputable abbrev JBCompactEffectiveCoversProfiniteOf (z : JBCompactEffectiveCoversOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  EffectiveEpi (Profinite.profiniteToCompHausEffectivePresentation (CompHaus.of E)).f
noncomputable abbrev JBCompactEffectiveCoversOntoOf (z : JBCompactEffectiveCoversOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  Function.Surjective (Profinite.profiniteToCompHausEffectivePresentation (CompHaus.of E)).f

end
section
open CategoryTheory
structure JBProfiniteSubgroupArrowOf (E : Type) [TopologicalSpace E] where
  [gp : Group E]
  [tg : IsTopologicalGroup E]
  [comp : CompactSpace E]
  [td : TotallyDisconnectedSpace E]
  H : ClosedSubgroup (ProfiniteGrp.of E)
  f : ProfiniteGrp.ofClosedSubgroup H ⟶ ProfiniteGrp.of E
  x : ProfiniteGrp.ofClosedSubgroup H
  y : ProfiniteGrp.ofClosedSubgroup H
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBProfiniteSubgroupArrowPointOf (z : JBProfiniteSubgroupArrowOf E) : E :=
  let _ := z.gp
  let _ := z.tg
  let _ := z.comp
  let _ := z.td
  (ProfiniteGrp.Hom.hom z.f) z.x
noncomputable abbrev JBProfiniteSubgroupArrowBaseOf (z : JBProfiniteSubgroupArrowOf E) : E :=
  let _ := z.gp
  let _ := z.tg
  let _ := z.comp
  let _ := z.td
  z.f z.x
noncomputable abbrev JBProfiniteSubgroupArrowContinuousOf (z : JBProfiniteSubgroupArrowOf E) : Prop :=
  let _ := z.gp
  let _ := z.tg
  let _ := z.comp
  let _ := z.td
  Continuous (ProfiniteGrp.Hom.hom z.f)
noncomputable abbrev JBProfiniteSubgroupArrowUnitOf (z : JBProfiniteSubgroupArrowOf E) : Prop :=
  let _ := z.gp
  let _ := z.tg
  let _ := z.comp
  let _ := z.td
  (ProfiniteGrp.Hom.hom z.f) 1 = 1
noncomputable abbrev JBProfiniteSubgroupArrowMultiplyOf (z : JBProfiniteSubgroupArrowOf E) : Prop :=
  let _ := z.gp
  let _ := z.tg
  let _ := z.comp
  let _ := z.td
  (ProfiniteGrp.Hom.hom z.f) (z.x * z.y) = (ProfiniteGrp.Hom.hom z.f) z.x * (ProfiniteGrp.Hom.hom z.f) z.y

end
section
open CategoryTheory
structure JBUniformRetraceOf (E : Type) [MetricSpace E] where
  Y : UniformSpaceCat.{0}
  f : (UniformSpaceCat.of E) ⟶ Y
  g : Y ⟶ (UniformSpaceCat.of E)
  x : E
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBUniformRetracePointOf (z : JBUniformRetraceOf E) : E :=
  (UniformSpaceCat.Hom.hom (CategoryTheory.CategoryStruct.comp z.f z.g)).val z.x
noncomputable abbrev JBUniformRetraceBaseOf (z : JBUniformRetraceOf E) : E :=
  (UniformSpaceCat.Hom.hom z.g).val ((UniformSpaceCat.Hom.hom z.f).val z.x)
noncomputable abbrev JBUniformRetraceContinuousOf (z : JBUniformRetraceOf E) : Prop :=
  UniformContinuous (UniformSpaceCat.Hom.hom z.f).val
noncomputable abbrev JBUniformRetraceReturnOf (z : JBUniformRetraceOf E) : Prop :=
  UniformContinuous (UniformSpaceCat.Hom.hom z.g).val
noncomputable abbrev JBUniformRetraceTotalOf (z : JBUniformRetraceOf E) : Prop :=
  Continuous (UniformSpaceCat.Hom.hom (CategoryTheory.CategoryStruct.comp z.f z.g)).val

end
section
open CategoryTheory
structure JBFiniteTopArrowOf (E : Type) [TopologicalSpace E] where
  [fin : Fintype E]
  f : FinTopCat.of E ⟶ FinTopCat.of E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBFiniteTopArrowTopOf (z : JBFiniteTopArrowOf E) : E :=
  let _ := z.fin
  (CategoryTheory.forget₂ FinTopCat TopCat).map z.f z.x
noncomputable abbrev JBFiniteTopArrowFiniteOf (z : JBFiniteTopArrowOf E) : E :=
  let _ := z.fin
  (CategoryTheory.forget₂ FinTopCat FintypeCat).map z.f z.x
noncomputable abbrev JBFiniteTopArrowIdentityOf (z : JBFiniteTopArrowOf E) : Prop :=
  let _ := z.fin
  (FinTopCat.of E : Type) = E
noncomputable abbrev JBFiniteTopArrowPointOf (z : JBFiniteTopArrowOf E) : Prop :=
  let _ := z.fin
  (CategoryTheory.forget₂ FinTopCat TopCat).map z.f z.x = z.f z.x
noncomputable abbrev JBFiniteTopArrowOtherOf (z : JBFiniteTopArrowOf E) : Prop :=
  let _ := z.fin
  (CategoryTheory.forget₂ FinTopCat FintypeCat).map z.f z.x = z.f z.x

end
section
open CategoryTheory
structure JBContinuousRestrictionOf (E : Type) [TopologicalSpace E] where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  g : ContinuousMap Y E
  x : X
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBContinuousRestrictionPointOf (z : JBContinuousRestrictionOf E) : E :=
  let r : ContinuousMap z.X E := (ContinuousMap.yonedaPresheaf (CategoryTheory.Functor.id TopCat.{0}) E).map z.f.op z.g
  r z.x
noncomputable abbrev JBContinuousRestrictionTopOf (z : JBContinuousRestrictionOf E) : E :=
  let r : ContinuousMap z.X E := (ContinuousMap.yonedaPresheaf'.{0,0} E).map z.f.op z.g
  r z.x
noncomputable abbrev JBContinuousRestrictionEvalOf (z : JBContinuousRestrictionOf E) : Prop :=
  let r : ContinuousMap z.X E := (ContinuousMap.yonedaPresheaf'.{0,0} E).map z.f.op z.g
  r z.x = z.g (z.f z.x)
noncomputable abbrev JBContinuousRestrictionComposeOf (z : JBContinuousRestrictionOf E) : Prop :=
  (ContinuousMap.yonedaPresheaf (CategoryTheory.Functor.id TopCat.{0}) E).map z.f.op z.g = z.g.comp z.f.hom
noncomputable abbrev JBContinuousRestrictionIdentityOf (z : JBContinuousRestrictionOf E) : Prop :=
  (ContinuousMap.yonedaPresheaf'.{0,0} E).map (𝟙 z.Y).op z.g = z.g

end
section
open CategoryTheory
structure JBOpenArrowsOf (E : Type) [TopologicalSpace E] where
  X : TopCat.{0}
  Y : TopCat.{0}
  f : X ⟶ Y
  g : Y ⟶ TopCat.of E
  hf : TopCat.isOpenEmbedding f
  hg : TopCat.isOpenEmbedding g
  x : X
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBOpenArrowsPointOf (z : JBOpenArrowsOf E) : E :=
  (z.f ≫ z.g) z.x
noncomputable abbrev JBOpenArrowsTopOf (z : JBOpenArrowsOf E) : E :=
  z.g (z.f z.x)
noncomputable abbrev JBOpenArrowsFirstOf (z : JBOpenArrowsOf E) : Prop :=
  Topology.IsOpenEmbedding z.f
noncomputable abbrev JBOpenArrowsComposeOf (z : JBOpenArrowsOf E) : Prop :=
  TopCat.isOpenEmbedding (z.f ≫ z.g)
noncomputable abbrev JBOpenArrowsRangeOf (z : JBOpenArrowsOf E) : Prop :=
  IsOpen (Set.range (z.f ≫ z.g))

end
section
open CategoryTheory
structure JBAlexandrovUnitOf (E : Type) [TopologicalSpace E] where
  [ad : AlexandrovDiscrete E]
  x : E
  y : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBAlexandrovUnitPointOf (z : JBAlexandrovUnitOf E) : E :=
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  e.inv (e.hom z.x)
noncomputable abbrev JBAlexandrovUnitOriginalOf (z : JBAlexandrovUnitOf E) : E :=
  z.x
noncomputable abbrev JBAlexandrovUnitSecondOf (z : JBAlexandrovUnitOf E) : Prop :=
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  e.inv (e.hom z.y) = z.y
noncomputable abbrev JBAlexandrovUnitEqualityOf (z : JBAlexandrovUnitOf E) : Prop :=
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  e.hom z.x = e.hom z.y → z.x = z.y
noncomputable abbrev JBAlexandrovUnitIdentityOf (z : JBAlexandrovUnitOf E) : Prop :=
  let _ := z.ad
  let e := alexDiscEquivPreord.unitIso.app (AlexDisc.of E)
  e.hom ≫ e.inv = 𝟙 (AlexDisc.of E)

end
section
open CategoryTheory
structure JBLocalePointImageOf (E : Type) [TopologicalSpace E] where
  U : TopologicalSpace.Opens E
  V : TopologicalSpace.Opens E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBLocalePointImagePointOf (z : JBLocalePointImageOf E) : Set E :=
  Locale.localePointOfSpacePoint E ⁻¹' (Locale.openOfElementHom (TopologicalSpace.Opens E) z.U)
noncomputable abbrev JBLocalePointImageBaseOf (z : JBLocalePointImageOf E) : Set E :=
  (↑z.U : Set E)
noncomputable abbrev JBLocalePointImageMemberOf (z : JBLocalePointImageOf E) : Prop :=
  Locale.localePointOfSpacePoint E z.x z.U ↔ z.x ∈ z.U
noncomputable abbrev JBLocalePointImageCounitOf (z : JBLocalePointImageOf E) : Prop :=
  let W : TopologicalSpace.Opens (Locale.PT (TopologicalSpace.Opens E)) := Locale.counitAppCont (topToLocale.obj (TopCat.of E)) z.U
  (↑W : Set (Locale.PT (TopologicalSpace.Opens E))) = Locale.openOfElementHom (TopologicalSpace.Opens E) z.U
noncomputable abbrev JBLocalePointImageIntersectOf (z : JBLocalePointImageOf E) : Prop :=
  Locale.localePointOfSpacePoint E z.x (z.U ⊓ z.V) ↔ z.x ∈ z.U ∧ z.x ∈ z.V

end
section
open CategoryTheory
structure JBContravariantOpensOf (E : Type) [TopologicalSpace E] where
  Y : TopCat.{0}
  f : TopCat.of E ⟶ Y
  U : TopologicalSpace.Opens Y
  V : TopologicalSpace.Opens Y
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBContravariantOpensPointOf (z : JBContravariantOpensOf E) : Set E :=
  let W : TopologicalSpace.Opens E := (topCatOpToFrm.map z.f.op) z.U
  (↑W : Set E)
noncomputable abbrev JBContravariantOpensBaseOf (z : JBContravariantOpensOf E) : Set E :=
  z.f ⁻¹' (↑z.U : Set z.Y)
noncomputable abbrev JBContravariantOpensMemberOf (z : JBContravariantOpensOf E) : Prop :=
  let W : TopologicalSpace.Opens E := (topCatOpToFrm.map z.f.op) z.U
  z.x ∈ W ↔ z.f z.x ∈ z.U
noncomputable abbrev JBContravariantOpensTopOf (z : JBContravariantOpensOf E) : Prop :=
  (topCatOpToFrm.map z.f.op) ⊤ = ⊤
noncomputable abbrev JBContravariantOpensMeetOf (z : JBContravariantOpensOf E) : Prop :=
  (topCatOpToFrm.map z.f.op) (z.U ⊓ z.V) = (topCatOpToFrm.map z.f.op) z.U ⊓ (topCatOpToFrm.map z.f.op) z.V

end
section
structure JBGenericPointIsoOf (E : Type) [TopologicalSpace E] where
  [qs : QuasiSober E]
  [t0 : T0Space E]
  U : TopologicalSpace.IrreducibleCloseds E
  x : E
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBGenericPointIsoPointOf (z : JBGenericPointIsoOf E) : Set E :=
  let _ := z.qs
  let _ := z.t0
  let _ := specializationOrder E
  TopologicalSpace.IrreducibleCloseds.Simps.coe ((irreducibleSetEquivPoints (α := E)).symm z.x)
noncomputable abbrev JBGenericPointIsoBaseOf (z : JBGenericPointIsoOf E) : Set E :=
  closure {z.x}
noncomputable abbrev JBGenericPointIsoMemberOf (z : JBGenericPointIsoOf E) : Prop :=
  let _ := z.qs
  let _ := z.t0
  let _ := specializationOrder E
  (irreducibleSetEquivPoints (α := E)) ((irreducibleSetEquivPoints (α := E)).symm z.x) = z.x
noncomputable abbrev JBGenericPointIsoRecoverOf (z : JBGenericPointIsoOf E) : Prop :=
  let _ := z.qs
  let _ := z.t0
  let _ := specializationOrder E
  (irreducibleSetEquivPoints (α := E)).symm ((irreducibleSetEquivPoints (α := E)) z.U) = z.U
noncomputable abbrev JBGenericPointIsoClosureOf (z : JBGenericPointIsoOf E) : Prop :=
  let _ := z.qs
  let _ := z.t0
  let _ := specializationOrder E
  closure {(irreducibleSetEquivPoints (α := E)) z.U} = (↑z.U : Set E)

end
section
structure JBPrespectralReconstructionOf (E : Type) [TopologicalSpace E] where
  [ps : PrespectralSpace E]
  U : TopologicalSpace.Opens E
  V : TopologicalSpace.Opens E
  K : TopologicalSpace.CompactOpens E
  J : Order.Ideal (TopologicalSpace.CompactOpens E)
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBPrespectralReconstructionPointOf (z : JBPrespectralReconstructionOf E) : Set E :=
  let _ := z.ps
  (↑((PrespectralSpace.opensEquiv (X := E)).symm ((PrespectralSpace.opensEquiv (X := E)) z.U)) : Set E)
noncomputable abbrev JBPrespectralReconstructionBaseOf (z : JBPrespectralReconstructionOf E) : Set E :=
  (↑z.U : Set E)
noncomputable abbrev JBPrespectralReconstructionMemberOf (z : JBPrespectralReconstructionOf E) : Prop :=
  let _ := z.ps
  z.K ∈ (PrespectralSpace.opensEquiv (X := E)) z.U ↔ (↑z.K : Set E) ⊆ z.U
noncomputable abbrev JBPrespectralReconstructionRecoverOf (z : JBPrespectralReconstructionOf E) : Prop :=
  let _ := z.ps
  (PrespectralSpace.opensEquiv (X := E)) ((PrespectralSpace.opensEquiv (X := E)).symm z.J) = z.J
noncomputable abbrev JBPrespectralReconstructionOrderOf (z : JBPrespectralReconstructionOf E) : Prop :=
  let _ := z.ps
  (PrespectralSpace.opensEquiv (X := E)) z.U ≤ (PrespectralSpace.opensEquiv (X := E)) z.V ↔ z.U ≤ z.V

end
section
structure JBFunctionIdealOpenOf (E : Type) [TopologicalSpace E] where
  [comp : CompactSpace E]
  [t2 : T2Space E]
  U : TopologicalSpace.Opens E
  J : Ideal (ContinuousMap E ℝ)
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBFunctionIdealOpenPointOf (z : JBFunctionIdealOpenOf E) : Set E :=
  ContinuousMap.setOfIdeal (ContinuousMap.idealOfSet ℝ (↑z.U : Set E))
noncomputable abbrev JBFunctionIdealOpenBaseOf (z : JBFunctionIdealOpenOf E) : Set E :=
  (↑z.U : Set E)
noncomputable abbrev JBFunctionIdealOpenInclusionOf (z : JBFunctionIdealOpenOf E) : Prop :=
  ContinuousMap.opensOfIdeal z.J ≤ z.U ↔ z.J ≤ ContinuousMap.idealOfSet ℝ (↑z.U : Set E)
noncomputable abbrev JBFunctionIdealOpenChoiceOf (z : JBFunctionIdealOpenOf E) : Prop :=
  let _ := z.comp
  let _ := z.t2
  ∀ h, (ContinuousMap.idealOpensGI E ℝ).choice z.J h = ContinuousMap.opensOfIdeal z.J
noncomputable abbrev JBFunctionIdealOpenCoverOf (z : JBFunctionIdealOpenOf E) : Prop :=
  z.U ≤ ContinuousMap.opensOfIdeal (ContinuousMap.idealOfSet ℝ (↑z.U : Set E))

end
section
structure JBUniformBallIntersectionOf (E : Type) [MetricSpace E] where
  [comp : CompleteSpace E]
  x : ℕ → E
  u : ℕ → ℕ
  V : ℕ → Set (E × E)
  h : (uniformity E).HasBasis (fun _ : ℕ => True) V
  i : ℕ
variable {E : Type} [MetricSpace E]
noncomputable abbrev JBUniformBallIntersectionPointOf (z : JBUniformBallIntersectionOf E) : Set E :=
  interUnionBalls z.x z.u z.V
noncomputable abbrev JBUniformBallIntersectionBaseOf (z : JBUniformBallIntersectionOf E) : Set E :=
  ⋂ n, ⋃ m ≤ z.u n, UniformSpace.ball (z.x m) (Prod.swap ⁻¹' z.V n)
noncomputable abbrev JBUniformBallIntersectionMemberOf (z : JBUniformBallIntersectionOf E) : Prop :=
  interUnionBalls z.x z.u z.V ⊆ ⋃ m ≤ z.u z.i, UniformSpace.ball (z.x m) (Prod.swap ⁻¹' z.V z.i)
noncomputable abbrev JBUniformBallIntersectionBoundedOf (z : JBUniformBallIntersectionOf E) : Prop :=
  TotallyBounded (interUnionBalls z.x z.u z.V)
noncomputable abbrev JBUniformBallIntersectionCompactOf (z : JBUniformBallIntersectionOf E) : Prop :=
  IsCompact (closure (interUnionBalls z.x z.u z.V))

end
section
structure JBScottChainSupOf (E : Type) [TopologicalSpace E] where
  [po : PartialOrder E]
  c : OmegaCompletePartialOrder.Chain E
  x : E
  h : Scott.IsωSup c x
  y : E
  hy : ∀ i, c i ≤ y
  i : ℕ
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBScottChainSupPointOf (z : JBScottChainSupOf E) : Set E :=
  let _ := z.po
  {u : E | Scott.IsωSup z.c u}
noncomputable abbrev JBScottChainSupBaseOf (z : JBScottChainSupOf E) : Set E :=
  let _ := z.po
  {u : E | IsLUB (Set.range z.c) u}
noncomputable abbrev JBScottChainSupMemberOf (z : JBScottChainSupOf E) : Prop :=
  let _ := z.po
  z.c z.i ≤ z.x
noncomputable abbrev JBScottChainSupBoundOf (z : JBScottChainSupOf E) : Prop :=
  let _ := z.po
  z.x ≤ z.y
noncomputable abbrev JBScottChainSupUniqueOf (z : JBScottChainSupOf E) : Prop :=
  let _ := z.po
  ∀ u, Scott.IsωSup z.c u → u = z.x

end
section
structure JBSMulSheetChartOf (E : Type) [TopologicalSpace E] where
  B : Type
  G : Type
  [tb : TopologicalSpace B]
  [gp : Group G]
  [act : MulAction G E]
  [ct : ContinuousConstSMul G E]
  [tg : TopologicalSpace G]
  [di : DiscreteTopology G]
  f : E → B
  hf : Topology.IsQuotientMap f
  orb : ∀ {x y}, f x = f y ↔ x ∈ MulAction.orbit G y
  U : Set E
  op : IsOpen U
  disj : ∀ g : G, ((g • ·) '' U ∩ U).Nonempty → g = 1
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBSMulSheetChartSourceOf (z : JBSMulSheetChartOf E) : Set E :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfSMulDisjoint (G := z.G) z.orb z.U z.op z.disj
  e.source
noncomputable abbrev JBSMulSheetChartSaturationOf (z : JBSMulSheetChartOf E) : Set E :=
  z.f ⁻¹' (z.f '' z.U)
noncomputable abbrev JBSMulSheetChartOpenOf (z : JBSMulSheetChartOf E) : Prop :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfSMulDisjoint (G := z.G) z.orb z.U z.op z.disj
  IsOpen e.source
noncomputable abbrev JBSMulSheetChartImageOf (z : JBSMulSheetChartOf E) : Prop :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfSMulDisjoint (G := z.G) z.orb z.U z.op z.disj
  e.baseSet = z.f '' z.U
noncomputable abbrev JBSMulSheetChartRangeOf (z : JBSMulSheetChartOf E) : Prop :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfSMulDisjoint (G := z.G) z.orb z.U z.op z.disj
  e.target = Set.prod (z.f '' z.U) Set.univ

end
section
structure JBVAddSheetChartOf (E : Type) [TopologicalSpace E] where
  B : Type
  G : Type
  [tb : TopologicalSpace B]
  [gp : AddGroup G]
  [act : AddAction G E]
  [ct : ContinuousConstVAdd G E]
  [tg : TopologicalSpace G]
  [di : DiscreteTopology G]
  f : E → B
  hf : Topology.IsQuotientMap f
  orb : ∀ {x y}, f x = f y ↔ x ∈ AddAction.orbit G y
  U : Set E
  op : IsOpen U
  disj : ∀ g : G, ((g +ᵥ ·) '' U ∩ U).Nonempty → g = 0
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBVAddSheetChartSourceOf (z : JBVAddSheetChartOf E) : Set E :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfVAddDisjoint (G := z.G) z.orb z.U z.op z.disj
  e.source
noncomputable abbrev JBVAddSheetChartSaturationOf (z : JBVAddSheetChartOf E) : Set E :=
  z.f ⁻¹' (z.f '' z.U)
noncomputable abbrev JBVAddSheetChartOpenOf (z : JBVAddSheetChartOf E) : Prop :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfVAddDisjoint (G := z.G) z.orb z.U z.op z.disj
  IsOpen e.source
noncomputable abbrev JBVAddSheetChartImageOf (z : JBVAddSheetChartOf E) : Prop :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfVAddDisjoint (G := z.G) z.orb z.U z.op z.disj
  e.baseSet = z.f '' z.U
noncomputable abbrev JBVAddSheetChartRangeOf (z : JBVAddSheetChartOf E) : Prop :=
  let _ := z.tb
  let _ := z.gp
  let _ := z.act
  let _ := z.ct
  let _ := z.tg
  let _ := z.di
  let e := z.hf.trivializationOfVAddDisjoint (G := z.G) z.orb z.U z.op z.disj
  e.target = Set.prod (z.f '' z.U) Set.univ

end
section
structure JBLineBundlePairingOf (E : Type) [TopologicalSpace E] where
  g : Bundle.ContinuousRiemannianMetric ℝ (Bundle.Trivial E ℝ)
  x : E
  v : Bundle.Trivial E ℝ x
  w : Bundle.Trivial E ℝ x
variable {E : Type} [TopologicalSpace E]
noncomputable abbrev JBLineBundlePairingPointOf (z : JBLineBundlePairingOf E) : ℝ :=
  z.g.toRiemannianMetric.inner z.x z.v z.w
noncomputable abbrev JBLineBundlePairingValueOf (z : JBLineBundlePairingOf E) : ℝ :=
  z.g.inner z.x z.v z.w
noncomputable abbrev JBLineBundlePairingSymmetryOf (z : JBLineBundlePairingOf E) : Prop :=
  z.g.toRiemannianMetric.inner z.x z.v z.w = z.g.toRiemannianMetric.inner z.x z.w z.v
noncomputable abbrev JBLineBundlePairingPositiveOf (z : JBLineBundlePairingOf E) : Prop :=
  z.v ≠ 0 → 0 < z.g.toRiemannianMetric.inner z.x z.v z.v
noncomputable abbrev JBLineBundlePairingZeroOf (z : JBLineBundlePairingOf E) : Prop :=
  z.g.toRiemannianMetric.inner z.x z.v 0 = 0

end
section FiberRepresentativeIsomorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiReIsVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : C ⥤ D
  [h : HasFibers.{0,0,0,0,0,0} p]
  X : D
  a : C
  e : p.obj a = X
abbrev JFFiReIsVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiReIsVaQData C
open Classical in
noncomputable abbrev JFFiReIsVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiReIsVaQInputOf C) : Prop := letI := S.d; letI := S.h; Functor.IsHomLift S.p (𝟙 S.X) (HasFibers.Fib.mkIsoSelf S.e).hom
end FiberRepresentativeIsomorphismValues
section ChosenFiberCartesianMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFChFiCaMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : C ⥤ D
  [h : HasFibers.{0,0,0,0,0,0} p]
  X : D
  a : C
  e : p.obj a = X
  [q : Functor.IsPreFibered p]
  Y : D
  f : Y ⟶ X
abbrev JFChFiCaMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFChFiCaMaVQData C
open Classical in
noncomputable abbrev JFChFiCaMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFChFiCaMaVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.q; Functor.IsCartesian S.p S.f (HasFibers.pullbackMap S.f S.e)
end ChosenFiberCartesianMapValues
section PrefiberedCartesianMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrFiCaMaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  p : C ⥤ D
  X : D
  a : C
  e : p.obj a = X
  [q : Functor.IsPreFibered p]
  Y : D
  f : Y ⟶ X
abbrev JFPrFiCaMaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrFiCaMaVQData C
open Classical in
noncomputable abbrev JFPrFiCaMaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrFiCaMaVQInputOf C) : Prop := letI := S.d; letI := S.q; Functor.IsCartesian S.p S.f (Functor.IsPreFibered.pullbackMap S.e S.f)
end PrefiberedCartesianMapValues
section SheafHomUnderlyingPresheafValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShHoUnPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  F : Sheaf J D
  G : Sheaf J D
abbrev JFShHoUnPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShHoUnPrVQData C
open Classical in
noncomputable abbrev JFShHoUnPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShHoUnPrVQInputOf C) : Prop := letI := S.d; (sheafHom S.F S.G).obj = sheafHom' S.F S.G
end SheafHomUnderlyingPresheafValues
section SheafHomSectionRoundTrips
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShHoSeRoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  F : Sheaf J D
  G : Sheaf J D
  f : F ⟶ G
abbrev JFShHoSeRoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShHoSeRoVQData C
open Classical in
noncomputable abbrev JFShHoSeRoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShHoSeRoVQInputOf C) : Prop := letI := S.d; let e := sheafHomSectionsEquiv S.F S.G; e (e.symm S.f) = S.f
end SheafHomSectionRoundTrips
section PseudoStrongModificationIdentityValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsStMoIdVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  X : C
  u : Pseudofunctor.StrongTrans F G
abbrev JFPsStMoIdVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsStMoIdVaQData C
open Classical in
noncomputable abbrev JFPsStMoIdVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsStMoIdVaQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.Modification.id S.u).app S.X = 𝟙 (S.u.app S.X)
end PseudoStrongModificationIdentityValues
section PseudoStrongModificationCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPsStMoCoVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  D : Type
  [d : Leanify.Types.SmallBicategory D]
  F : Pseudofunctor C D
  G : Pseudofunctor C D
  X : C
  u : Pseudofunctor.StrongTrans F G
  v : Pseudofunctor.StrongTrans F G
  w : Pseudofunctor.StrongTrans F G
  f : Pseudofunctor.StrongTrans.Modification u v
  g : Pseudofunctor.StrongTrans.Modification v w
abbrev JFPsStMoCoVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFPsStMoCoVaQData C
open Classical in
noncomputable abbrev JFPsStMoCoVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFPsStMoCoVaQInputOf C) : Prop := letI := S.d; (Pseudofunctor.StrongTrans.Modification.vcomp S.f S.g).app S.X = S.f.app S.X ≫ S.g.app S.X
end PseudoStrongModificationCompositionValues
section TransfiniteCompositionWeakeningValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCoWeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  [b : OrderBot J]
  [w : WellFoundedLT J]
  X : C
  Y : C
  f : X ⟶ Y
  W : MorphismProperty C
  t : W.TransfiniteCompositionOfShape J f
  V : MorphismProperty C
  e : W ≤ V
abbrev JFTrCoWeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCoWeVaQData C
open Classical in
noncomputable abbrev JFTrCoWeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCoWeVaQInputOf C) : Prop := letI := S.l; letI := S.s; letI := S.b; letI := S.w; (S.t.ofLE S.e).toTransfiniteCompositionOfShape = S.t.toTransfiniteCompositionOfShape
end TransfiniteCompositionWeakeningValues
section TransfiniteCompositionTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCoTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  [b : OrderBot J]
  [w : WellFoundedLT J]
  X : C
  Y : C
  f : X ⟶ Y
  W : MorphismProperty C
  t : W.TransfiniteCompositionOfShape J f
  A : C
  B : C
  g : A ⟶ B
  e : Arrow.mk f ≅ Arrow.mk g
abbrev JFTrCoTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCoTrVaQData C
open Classical in
noncomputable abbrev JFTrCoTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCoTrVaQInputOf C) : Prop := letI := S.l; letI := S.s; letI := S.b; letI := S.w; (S.t.ofArrowIso S.e).toTransfiniteCompositionOfShape = S.t.toTransfiniteCompositionOfShape.ofArrowIso S.e
end TransfiniteCompositionTransportValues
section TransfiniteCompositionMappingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCoMaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  [b : OrderBot J]
  [w : WellFoundedLT J]
  X : C
  Y : C
  f : X ⟶ Y
  W : MorphismProperty D
  F : C ⥤ D
  [u : PreservesWellOrderContinuousOfShape J F]
  [v : PreservesColimitsOfShape J F]
  t : (W.inverseImage F).TransfiniteCompositionOfShape J f
abbrev JFTrCoMaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCoMaVaQData C
open Classical in
noncomputable abbrev JFTrCoMaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCoMaVaQInputOf C) : Prop := letI := S.d; letI := S.l; letI := S.s; letI := S.b; letI := S.w; letI := S.u; letI := S.v; S.t.map.toTransfiniteCompositionOfShape = S.t.toTransfiniteCompositionOfShape.map S.F
end TransfiniteCompositionMappingValues
section QuiverPathTransformationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFQuPaTrVaQData (C : Type) [Leanify.Types.SmallQuiver C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : Paths C ⥤ D
  G : Paths C ⥤ D
  a : ∀ X : C, F.obj X ⟶ G.obj X
  h : ∀ {X Y : C} (f : X ⟶ Y), F.map f.toPath ≫ a Y = a X ≫ G.map f.toPath
  x : C
abbrev JFQuPaTrVaQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFQuPaTrVaQData C
open Classical in
noncomputable abbrev JFQuPaTrVaQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFQuPaTrVaQInputOf C) : Prop := letI := S.d; (Paths.liftNatTrans (F := S.F) (G := S.G) S.a S.h).app S.x = S.a S.x
end QuiverPathTransformationValues
section PrecoverageFamilyCriteria
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrCvFaCrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  K : Precoverage C
  X : C
  E : PreZeroHypercover.{0} X
abbrev JFPrCvFaCrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrCvFaCrVQData C
open Classical in
noncomputable abbrev JFPrCvFaCrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrCvFaCrVQInputOf C) : Prop := S.K.preZeroHypercoverFamily.property S.E ↔ S.E.presieve₀ ∈ S.K S.X
end PrecoverageFamilyCriteria
section SheafGlobalRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShGlReVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [w : HasWeakSheafify J D]
  [h : HasGlobalSectionsFunctor J D]
  F : Sheaf J D
  X : C
abbrev JFShGlReVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShGlReVaQData C
open Classical in
noncomputable abbrev JFShGlReVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShGlReVaQInputOf C) : Prop := letI := S.d; letI := S.w; letI := S.h; (Sheaf.natTransΓRes S.J S.D (op S.X)).app S.F = Sheaf.ΓRes S.F (op S.X)
end SheafGlobalRestrictionValues
section LeftDerivedComparisonNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeDeCoNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  L : C ⥤ D
  [h : L.IsLocalization W]
  F : C ⥤ E
  G : D ⥤ E
  H : D ⥤ E
  u : L ⋙ G ⟶ F
  v : L ⋙ H ⟶ F
  [p : G.IsLeftDerivedFunctor u W]
  [q : H.IsLeftDerivedFunctor v W]
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFLeDeCoNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeDeCoNaVQData C
open Classical in
noncomputable abbrev JFLeDeCoNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeDeCoNaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.p; letI := S.q; let e := Functor.leftDerivedUnique (L := S.L) (F := S.F) (α := S.u) (α'₂ := S.v) (W := S.W) S.H S.G; S.G.map S.f ≫ e.hom.app S.Y = e.hom.app S.X ≫ S.H.map S.f
end LeftDerivedComparisonNaturality
section RightDerivedComparisonNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiDeCoNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  W : MorphismProperty C
  L : C ⥤ D
  [h : L.IsLocalization W]
  F : C ⥤ E
  G : D ⥤ E
  H : D ⥤ E
  u : F ⟶ L ⋙ G
  v : F ⟶ L ⋙ H
  [p : G.IsRightDerivedFunctor u W]
  [q : H.IsRightDerivedFunctor v W]
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFRiDeCoNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiDeCoNaVQData C
open Classical in
noncomputable abbrev JFRiDeCoNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiDeCoNaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.p; letI := S.q; let e := Functor.rightDerivedUnique (L := S.L) (F := S.F) (α := S.u) (α'₂ := S.v) (W := S.W) S.G S.H; S.G.map S.f ≫ e.hom.app S.Y = e.hom.app S.X ≫ S.H.map S.f
end RightDerivedComparisonNaturality
section GroupoidProductProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrPrPrVaQData (C : Type) where
  F : C → Grpd.{0,0}
  i : C
abbrev JFGrPrPrVaQInputOf (C : Type) := JFGrPrPrVaQData C
open Classical in
noncomputable abbrev JFGrPrPrVaQLawOf {C : Type} (S : JFGrPrPrVaQInputOf C) : Prop := (Grpd.piIsoPi C S.F).hom ≫ Pi.π S.F S.i = CategoryTheory.Pi.eval _ S.i
end GroupoidProductProjectionValues
section SigmaCategoryArrowCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiCaArCoQData (C : Type) where
  D : C → Type
  [h : ∀ i, Leanify.Types.SmallCategory (D i)]
  i : C
  X : D i
  Y : D i
  Z : D i
  f : X ⟶ Y
  g : Y ⟶ Z
abbrev JFSiCaArCoQInputOf (C : Type) := JFSiCaArCoQData C
open Classical in
noncomputable abbrev JFSiCaArCoQLawOf {C : Type} (S : JFSiCaArCoQInputOf C) : Prop := letI := S.h; CategoryTheory.Sigma.SigmaHom.comp (C := S.D) (.mk (i := S.i) S.f) (.mk S.g) = .mk (S.f ≫ S.g)
end SigmaCategoryArrowCompositionValues
section UniversalElementLiftedYonedaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnElLiYoQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : C
  x : F.obj (op X)
  h : F.IsRepresentedBy x
abbrev JFUnElLiYoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnElLiYoQData C
open Classical in
noncomputable abbrev JFUnElLiYoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnElLiYoQInputOf C) : Prop := (S.h.uliftYonedaIso.hom.app (op S.X) ⟨𝟙 S.X⟩).down = S.x
end UniversalElementLiftedYonedaValues
section MatchingPullbackCriteria
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaPuCrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : Cᵒᵖ ⥤ Type
  X : C
  R : Presieve X
  [h : R.HasPairwisePullbacks]
  f : Presieve.FamilyOfElements P R
abbrev JFMaPuCrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaPuCrVaQData C
open Classical in
noncomputable abbrev JFMaPuCrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaPuCrVaQInputOf C) : Prop := letI := S.h; S.f.Compatible ↔ S.f.PullbackCompatible
end MatchingPullbackCriteria
section ImageSieveAmalgamationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFImSiAmVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  G : Cᵒᵖ ⥤ Type
  f : F ⟶ G
  X : Cᵒᵖ
  x : G.obj X
abbrev JFImSiAmVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFImSiAmVaQData C
open Classical in
noncomputable abbrev JFImSiAmVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFImSiAmVaQInputOf C) : Prop := ((Presieve.FamilyOfElements.localPreimage S.f S.x).map S.f).IsAmalgamation S.x
end ImageSieveAmalgamationValues
section ObjectCoverSectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFObCvSeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  I : Type
  Y : I → C
  u : J.CoversTop Y
  F : Cᵒᵖ ⥤ Type
  v : Presheaf.IsSheaf J F
  x : Presheaf.FamilyOfElementsOnObjects F Y
  h : x.IsCompatible
  i : I
abbrev JFObCvSeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFObCvSeVaQData C
open Classical in
noncomputable abbrev JFObCvSeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFObCvSeVaQInputOf C) : Prop := (S.h.section_ S.u S.v).val (op (S.Y S.i)) = S.x S.i
end ObjectCoverSectionValues
section SubpresheafLiftExtensionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuPrLiExVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  F : Cᵒᵖ ⥤ Type
  G : Subfunctor F
  H : Cᵒᵖ ⥤ Type
  h : Presieve.IsSheaf J H
  f : G.toFunctor ⟶ H
abbrev JFSuPrLiExVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuPrLiExVaQData C
open Classical in
noncomputable abbrev JFSuPrLiExVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuPrLiExVaQInputOf C) : Prop := Subfunctor.homOfLe (S.G.le_sheafify S.J) ≫ S.G.sheafifyLift S.f S.h = S.f
end SubpresheafLiftExtensionValues
section SheafPullbackRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShPuReVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasPullbacks C]
  J : GrothendieckTopology C
  F : Sheaf J D
  X : C
  Y : C
  f : X ⟶ Y
  U : Over Y
abbrev JFShPuReVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShPuReVaQData C
open Classical in
noncomputable abbrev JFShPuReVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPuReVaQInputOf C) : Prop := letI := S.d; letI := S.h; (Sheaf.toPushforwardOverPullback S.F S.f).hom.app (op S.U) = S.F.obj.map (pullback.fst S.U.hom S.f).op
end SheafPullbackRestrictionValues
section PresievePullbackElementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrPuElVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
  X : D
  Y : D
  P : Cᵒᵖ ⥤ Type
  T : Presieve (F.obj X)
  x : Presieve.FamilyOfElements P T
  f : Y ⟶ X
  h : T (F.map f)
abbrev JFPrPuElVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrPuElVaQData C
open Classical in
noncomputable abbrev JFPrPuElVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrPuElVaQInputOf C) : Prop := letI := S.d; (Presieve.FamilyOfElements.functorPullback S.F S.x) S.f S.h = S.x (S.F.map S.f) S.h
end PresievePullbackElementValues
section CompatibleSieveConeVertices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSiCoVeQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  P : Cᵒᵖ ⥤ D
  V : Sieve X
  E : Dᵒᵖ
  x : Presieve.FamilyOfElements (P ⋙ coyoneda.obj E) V.arrows
  h : x.SieveCompatible
abbrev JFCoSiCoVeQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSiCoVeQData C
open Classical in
noncomputable abbrev JFCoSiCoVeQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSiCoVeQInputOf C) : Prop := letI := S.d; S.h.cone.pt = S.E.unop
end CompatibleSieveConeVertices
section PreservedHypercoverMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrHyMaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  X : C
  E : GrothendieckTopology.OneHypercover.{0} J X
  F : C ⥤ D
  [h : E.IsPreservedBy F K]
abbrev JFPrHyMaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrHyMaVaQData C
open Classical in
noncomputable abbrev JFPrHyMaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrHyMaVaQInputOf C) : Prop := letI := S.d; letI := S.h; (S.E.map S.F S.K).toPreOneHypercover = S.E.toPreOneHypercover.map S.F
end PreservedHypercoverMapValues
section MayerVietorisSheafConstructionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaViShCnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [w : HasWeakSheafify J (Type 0)]
  q : Square C
  [m : Mono q.f₁₃]
  h : ∀ F : Sheaf J (Type 0), (q.op.map F.obj).IsPullback
abbrev JFMaViShCnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaViShCnVQData C
open Classical in
noncomputable abbrev JFMaViShCnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaViShCnVQInputOf C) : Prop := letI := S.w; letI := S.m; (GrothendieckTopology.MayerVietorisSquare.mk' (J := S.J) S.q S.h).toSquare = S.q
end MayerVietorisSheafConstructionValues
section MayerVietorisPullbackConstructionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMaViPuCnVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [w : HasWeakSheafify J (Type 0)]
  q : Square C
  [m : Mono q.f₂₄]
  [k : Mono q.f₃₄]
  h : q.IsPullback
  v : Sieve.ofTwoArrows q.f₂₄ q.f₃₄ ∈ J q.X₄
abbrev JFMaViPuCnVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMaViPuCnVQData C
open Classical in
noncomputable abbrev JFMaViPuCnVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMaViPuCnVQInputOf C) : Prop := letI := S.w; letI := S.m; letI := S.k; (GrothendieckTopology.MayerVietorisSquare.mk_of_isPullback (J := S.J) S.q S.h S.v).toSquare = S.q
end MayerVietorisPullbackConstructionValues
section RegularFactorizationCompositeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReFaCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [r : Regular C]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFReFaCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReFaCoVaQData C
open Classical in
noncomputable abbrev JFReFaCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReFaCoVaQInputOf C) : Prop := letI := S.r; let d := Regular.strongEpiMonoFactorisation S.f; d.e ≫ d.m = S.f
end RegularFactorizationCompositeValues
section BottomSiteFiberComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBoSiFiCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  [h : HasColimitsOfSize.{0,0} D]
  X : C
  F : Cᵒᵖ ⥤ D
  G : Cᵒᵖ ⥤ D
  f : F ⟶ G
abbrev JFBoSiFiCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBoSiFiCoVQData C
open Classical in
noncomputable abbrev JFBoSiFiCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBoSiFiCoVQInputOf C) : Prop := letI := S.d; letI := S.h; let e := GrothendieckTopology.pointBotPresheafFiberIso.{0} S.X S.D; S.f.app (op S.X) ≫ e.inv.app S.G = e.inv.app S.F ≫ (GrothendieckTopology.pointBot.{0} S.X).presheafFiber.map S.f
end BottomSiteFiberComparisonValues
section RightKanPointCriterion
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiKaPoCrQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  G : Functor.RightExtension L F
  X : D
abbrev JFRiKaPoCrQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiKaPoCrQData C
open Classical in
noncomputable abbrev JFRiKaPoCrQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiKaPoCrQInputOf C) : Prop := letI := S.d; letI := S.e; S.G.isPointwiseRightKanExtensionAt S.X ↔ Nonempty (S.G.IsPointwiseRightKanExtensionAt S.X)
end RightKanPointCriterion
section PointwiseLeftKanWitnessValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPoLeKaWiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ E
  G : D ⥤ E
  a : F ⟶ L ⋙ G
  [h : Functor.HasPointwiseLeftKanExtension L F]
  [k : G.IsLeftKanExtension a]
  X : D
  t : (Functor.LeftExtension.mk G a).IsPointwiseLeftKanExtensionAt X
abbrev JFPoLeKaWiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPoLeKaWiVQData C
open Classical in
noncomputable abbrev JFPoLeKaWiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPoLeKaWiVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.k; Functor.isPointwiseLeftKanExtensionOfIsLeftKanExtension S.G S.a S.X = S.t
end PointwiseLeftKanWitnessValues
section DensePointwiseWitnessValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDePoWiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [h : F.IsDense]
  X : D
  t : F.DenseAt X
abbrev JFDePoWiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDePoWiVaQData C
open Classical in
noncomputable abbrev JFDePoWiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDePoWiVaQInputOf C) : Prop := letI := S.d; letI := S.h; S.t = S.F.denseAt S.X
end DensePointwiseWitnessValues
section AutomorphismTransportArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAuTrArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  e : X ≅ Y
  f : Aut X
abbrev JFAuTrArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAuTrArVaQData C
open Classical in
noncomputable abbrev JFAuTrArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAuTrArVaQInputOf C) : Prop := (Aut.autMulEquivOfIso S.e S.f).hom = S.e.inv ≫ S.f.hom ≫ S.e.hom
end AutomorphismTransportArrowValues
section AdjunctionUnitIsoArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdUnIsArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  e : F ⋙ G ≅ 𝟭 C
  X : C
abbrev JFAdUnIsArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdUnIsArVQData C
open Classical in
noncomputable abbrev JFAdUnIsArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdUnIsArVQInputOf C) : Prop := letI := S.d; (S.a.unitAsIsoOfIso S.e).hom.app S.X = S.a.unit.app S.X
end AdjunctionUnitIsoArrowValues
section AdjunctionCounitIsoArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdCoIsArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  e : G ⋙ F ≅ 𝟭 D
  X : D
abbrev JFAdCoIsArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdCoIsArVQData C
open Classical in
noncomputable abbrev JFAdCoIsArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdCoIsArVQInputOf C) : Prop := letI := S.d; (S.a.counitAsIsoOfIso S.e).hom.app S.X = S.a.counit.app S.X
end AdjunctionCounitIsoArrowValues
section TransposedConeRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCnReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  K : J ⥤ D
  X : C
  t : (Functor.const J).obj (F.obj X) ⟶ K
abbrev JFTrCnReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCnReVQData C
open Classical in
noncomputable abbrev JFTrCnReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCnReVQInputOf C) : Prop := letI := S.d; letI := S.j; S.a.conesIsoComponentInv (K := S.K) (op S.X) (S.a.conesIsoComponentHom (K := S.K) (op S.X) S.t) = S.t
end TransposedConeRecoveryValues
section TransposedCoconeRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrCcReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  F : C ⥤ D
  G : D ⥤ C
  a : F ⊣ G
  K : J ⥤ C
  X : D
  t : K ⋙ F ⟶ (Functor.const J).obj X
abbrev JFTrCcReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrCcReVQData C
open Classical in
noncomputable abbrev JFTrCcReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrCcReVQInputOf C) : Prop := letI := S.d; letI := S.j; S.a.coconesIsoComponentInv (K := S.K) S.X (S.a.coconesIsoComponentHom (K := S.K) S.X S.t) = S.t
end TransposedCoconeRecoveryValues
section LeftExtensionIdentityUnitors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExIdUnVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
abbrev JFLeExIdUnVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExIdUnVaQData C
open Classical in
noncomputable abbrev JFLeExIdUnVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExIdUnVaQInputOf C) : Prop := (Bicategory.LeftExtension.alongId S.f).unit = (Bicategory.leftUnitor S.f).inv
end LeftExtensionIdentityUnitors
section LeftExtensionWhiskerIsoArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExWhIsArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  x : Bicategory.LeftExtension f g
  y : Bicategory.LeftExtension f g
  u : x ≅ y
  E : C
  h : D ⟶ E
abbrev JFLeExWhIsArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExWhIsArVQData C
open Classical in
noncomputable abbrev JFLeExWhIsArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExWhIsArVQInputOf C) : Prop := (Bicategory.LeftExtension.whiskerIso S.u S.h).hom = Bicategory.LeftExtension.whiskerHom S.u.hom S.h
end LeftExtensionWhiskerIsoArrowValues
section LeftLiftIdentityUnitors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiIdUnVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
abbrev JFLeLiIdUnVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiIdUnVaQData C
open Classical in
noncomputable abbrev JFLeLiIdUnVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiIdUnVaQInputOf C) : Prop := (Bicategory.LeftLift.alongId S.f).unit = (Bicategory.rightUnitor S.f).inv
end LeftLiftIdentityUnitors
section LeftLiftWhiskerIsoArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiWhIsArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  x : Bicategory.LeftLift f g
  y : Bicategory.LeftLift f g
  u : x ≅ y
  E : C
  h : E ⟶ D
abbrev JFLeLiWhIsArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiWhIsArVQData C
open Classical in
noncomputable abbrev JFLeLiWhIsArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiWhIsArVQInputOf C) : Prop := (Bicategory.LeftLift.whiskerIso S.u S.h).hom = Bicategory.LeftLift.whiskerHom S.u.hom S.h
end LeftLiftWhiskerIsoArrowValues
section RightLiftIdentityUnitors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiIdUnVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
abbrev JFRiLiIdUnVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiIdUnVaQData C
open Classical in
noncomputable abbrev JFRiLiIdUnVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiIdUnVaQInputOf C) : Prop := (Bicategory.RightLift.alongId S.f).counit = (Bicategory.rightUnitor S.f).hom
end RightLiftIdentityUnitors
section RightLiftWhiskerIsoArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiWhIsArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  x : Bicategory.RightLift f g
  y : Bicategory.RightLift f g
  u : x ≅ y
  E : C
  h : E ⟶ D
abbrev JFRiLiWhIsArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiWhIsArVQData C
open Classical in
noncomputable abbrev JFRiLiWhIsArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiWhIsArVQInputOf C) : Prop := (Bicategory.RightLift.whiskerIso S.u S.h).hom = Bicategory.RightLift.whiskerHom S.u.hom S.h
end RightLiftWhiskerIsoArrowValues
section BicategoryIdentityEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiIdEqVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
abbrev JFBiIdEqVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiIdEqVaQData C
open Classical in
noncomputable abbrev JFBiIdEqVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiIdEqVaQInputOf C) : Prop := (Bicategory.Equivalence.id S.X).hom = 𝟙 S.X
end BicategoryIdentityEquivalenceValues
section BicategoryAdjustedEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiAdEqVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  f : X ⟶ Y
  g : Y ⟶ X
  u : 𝟙 X ≅ f ≫ g
  e : g ≫ f ≅ 𝟙 Y
abbrev JFBiAdEqVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFBiAdEqVaQData C
open Classical in
noncomputable abbrev JFBiAdEqVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFBiAdEqVaQInputOf C) : Prop := (Bicategory.Equivalence.mkOfAdjointifyCounit S.u S.e).counit = Bicategory.adjointifyCounit S.u S.e
end BicategoryAdjustedEquivalenceValues
section LeftExtensionIsoKanComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExIsKaCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  t : Bicategory.LeftExtension f g
  s : Bicategory.LeftExtension f g
  e : t ≅ s
  h : t.IsKan
  v : s.IsKan
abbrev JFLeExIsKaCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExIsKaCoVQData C
open Classical in
noncomputable abbrev JFLeExIsKaCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExIsKaCoVQInputOf C) : Prop := Bicategory.LeftExtension.IsKan.ofIsoKan S.h S.e = S.v
end LeftExtensionIsoKanComparisonValues
section LeftExtensionIsoAbsoluteComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExIsAbCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  t : Bicategory.LeftExtension f g
  s : Bicategory.LeftExtension f g
  e : t ≅ s
  h : t.IsAbsKan
  v : s.IsKan
abbrev JFLeExIsAbCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExIsAbCoVQData C
open Classical in
noncomputable abbrev JFLeExIsAbCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExIsAbCoVQInputOf C) : Prop := Bicategory.LeftExtension.IsAbsKan.isKan (Bicategory.LeftExtension.IsAbsKan.ofIsoAbsKan S.h S.e) = S.v
end LeftExtensionIsoAbsoluteComparisonValues
section LeftExtensionWhiskeredUniversalArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExWhUnArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  t : Bicategory.LeftExtension f g
  h : t.IsAbsKan
  E : C
  u : D ⟶ E
  s : Bicategory.LeftExtension f (g ≫ u)
abbrev JFLeExWhUnArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExWhUnArVQData C
open Classical in
noncomputable abbrev JFLeExWhUnArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExWhUnArVQInputOf C) : Prop := Bicategory.LeftExtension.IsAbsKan.desc S.h (h := S.u) S.s = Bicategory.LeftExtension.IsKan.desc (S.h S.u) S.s
end LeftExtensionWhiskeredUniversalArrowValues
section LeftExtensionCancelKanComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExCaKaCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  t : Bicategory.LeftExtension f (g ≫ 𝟙 D)
  h : t.IsKan
  v : t.ofCompId.IsKan
abbrev JFLeExCaKaCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExCaKaCoVQData C
open Classical in
noncomputable abbrev JFLeExCaKaCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExCaKaCoVQInputOf C) : Prop := Bicategory.LeftExtension.IsKan.ofCompId S.t S.h = S.v
end LeftExtensionCancelKanComparisonValues
section LeftLiftIsoKanComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiIsKaCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.LeftLift f g
  s : Bicategory.LeftLift f g
  e : t ≅ s
  h : t.IsKan
  v : s.IsKan
abbrev JFLeLiIsKaCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiIsKaCoVQData C
open Classical in
noncomputable abbrev JFLeLiIsKaCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiIsKaCoVQInputOf C) : Prop := Bicategory.LeftLift.IsKan.ofIsoKan S.h S.e = S.v
end LeftLiftIsoKanComparisonValues
section LeftLiftIsoAbsoluteComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiIsAbCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.LeftLift f g
  s : Bicategory.LeftLift f g
  e : t ≅ s
  h : t.IsAbsKan
  v : s.IsKan
abbrev JFLeLiIsAbCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiIsAbCoVQData C
open Classical in
noncomputable abbrev JFLeLiIsAbCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiIsAbCoVQInputOf C) : Prop := Bicategory.LeftLift.IsAbsKan.isKan (Bicategory.LeftLift.IsAbsKan.ofIsoAbsKan S.h S.e) = S.v
end LeftLiftIsoAbsoluteComparisonValues
section LeftLiftWhiskeredUniversalArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiWhUnArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.LeftLift f g
  h : t.IsAbsKan
  E : C
  u : E ⟶ D
  s : Bicategory.LeftLift f (u ≫ g)
abbrev JFLeLiWhUnArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiWhUnArVQData C
open Classical in
noncomputable abbrev JFLeLiWhUnArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiWhUnArVQInputOf C) : Prop := Bicategory.LeftLift.IsAbsKan.desc S.h (h := S.u) S.s = Bicategory.LeftLift.IsKan.desc (S.h S.u) S.s
end LeftLiftWhiskeredUniversalArrowValues
section LeftLiftCancelKanComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiCaKaCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.LeftLift f (𝟙 D ≫ g)
  h : t.IsKan
  v : t.ofIdComp.IsKan
abbrev JFLeLiCaKaCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiCaKaCoVQData C
open Classical in
noncomputable abbrev JFLeLiCaKaCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiCaKaCoVQInputOf C) : Prop := Bicategory.LeftLift.IsKan.ofIdComp S.t S.h = S.v
end LeftLiftCancelKanComparisonValues
section RightLiftIsoKanComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiIsKaCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.RightLift f g
  s : Bicategory.RightLift f g
  e : t ≅ s
  h : t.IsKan
  v : s.IsKan
abbrev JFRiLiIsKaCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiIsKaCoVQData C
open Classical in
noncomputable abbrev JFRiLiIsKaCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiIsKaCoVQInputOf C) : Prop := Bicategory.RightLift.IsKan.ofIsoKan S.h S.e = S.v
end RightLiftIsoKanComparisonValues
section RightLiftIsoAbsoluteComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiIsAbCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.RightLift f g
  s : Bicategory.RightLift f g
  e : t ≅ s
  h : t.IsAbsKan
  v : s.IsKan
abbrev JFRiLiIsAbCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiIsAbCoVQData C
open Classical in
noncomputable abbrev JFRiLiIsAbCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiIsAbCoVQInputOf C) : Prop := Bicategory.RightLift.IsAbsKan.isKan (Bicategory.RightLift.IsAbsKan.ofIsoAbsKan S.h S.e) = S.v
end RightLiftIsoAbsoluteComparisonValues
section RightLiftWhiskeredUniversalArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiWhUnArVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.RightLift f g
  h : t.IsAbsKan
  E : C
  u : E ⟶ D
  s : Bicategory.RightLift f (u ≫ g)
abbrev JFRiLiWhUnArVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiWhUnArVQData C
open Classical in
noncomputable abbrev JFRiLiWhUnArVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiWhUnArVQInputOf C) : Prop := Bicategory.RightLift.IsAbsKan.desc S.h (h := S.u) S.s = Bicategory.RightLift.IsKan.desc (S.h S.u) S.s
end RightLiftWhiskeredUniversalArrowValues
section RightLiftCancelKanComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiCaKaCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  t : Bicategory.RightLift f (𝟙 D ≫ g)
  h : t.IsKan
  v : t.ofIdComp.IsKan
abbrev JFRiLiCaKaCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiCaKaCoVQData C
open Classical in
noncomputable abbrev JFRiLiCaKaCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiCaKaCoVQInputOf C) : Prop := Bicategory.RightLift.IsKan.ofIdComp S.t S.h = S.v
end RightLiftCancelKanComparisonValues
section LeftExtensionWhiskerKanTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExWhKaTrVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  s : Bicategory.LeftExtension f g
  E : C
  h : D ⟶ E
  t : Bicategory.LeftExtension f g
  u : s ≅ t
  m : (s.whisker h).IsKan
  v : (t.whisker h).IsKan
abbrev JFLeExWhKaTrVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExWhKaTrVQData C
open Classical in
noncomputable abbrev JFLeExWhKaTrVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExWhKaTrVQInputOf C) : Prop := Bicategory.LeftExtension.IsKan.whiskerOfCommute S.s S.t S.u S.h S.m = S.v
end LeftExtensionWhiskerKanTransportValues
section LeftExtensionAdjunctionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExAdUnVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
  t : Bicategory.LeftExtension f (𝟙 A)
  m : t.IsKan
  v : (t.whisker f).IsKan
abbrev JFLeExAdUnVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExAdUnVaQData C
open Classical in
noncomputable abbrev JFLeExAdUnVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExAdUnVaQInputOf C) : Prop := (Bicategory.LeftExtension.IsKan.adjunction S.m S.v).unit = S.t.unit
end LeftExtensionAdjunctionUnitValues
section LeftExtensionAbsoluteAdjunctionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExAbAdUnVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
  t : Bicategory.LeftExtension f (𝟙 A)
  m : t.IsAbsKan
abbrev JFLeExAbAdUnVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExAbAdUnVQData C
open Classical in
noncomputable abbrev JFLeExAbAdUnVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExAbAdUnVQInputOf C) : Prop := (Bicategory.LeftExtension.IsAbsKan.adjunction S.t S.m).unit = S.t.unit
end LeftExtensionAbsoluteAdjunctionUnitValues
section LeftExtensionAbsoluteAdjunctionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeExAbAdReVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
  g : B ⟶ A
  a : Bicategory.Adjunction f g
abbrev JFLeExAbAdReVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeExAbAdReVQData C
open Classical in
noncomputable abbrev JFLeExAbAdReVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeExAbAdReVQInputOf C) : Prop := (Bicategory.LeftExtension.IsAbsKan.adjunction _ S.a.isAbsoluteLeftKan).unit = S.a.unit
end LeftExtensionAbsoluteAdjunctionRecovery
section LeftLiftWhiskerKanTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiWhKaTrVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  s : Bicategory.LeftLift f g
  E : C
  h : E ⟶ D
  t : Bicategory.LeftLift f g
  u : s ≅ t
  m : (s.whisker h).IsKan
  v : (t.whisker h).IsKan
abbrev JFLeLiWhKaTrVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiWhKaTrVQData C
open Classical in
noncomputable abbrev JFLeLiWhKaTrVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiWhKaTrVQInputOf C) : Prop := Bicategory.LeftLift.IsKan.whiskerOfCommute S.s S.t S.u S.h S.m = S.v
end LeftLiftWhiskerKanTransportValues
section LeftLiftAdjunctionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiAdUnVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : B ⟶ A
  t : Bicategory.LeftLift f (𝟙 A)
  m : t.IsKan
  v : (t.whisker f).IsKan
abbrev JFLeLiAdUnVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiAdUnVaQData C
open Classical in
noncomputable abbrev JFLeLiAdUnVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiAdUnVaQInputOf C) : Prop := (Bicategory.LeftLift.IsKan.adjunction S.m S.v).unit = S.t.unit
end LeftLiftAdjunctionUnitValues
section LeftLiftAbsoluteAdjunctionUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiAbAdUnVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : B ⟶ A
  t : Bicategory.LeftLift f (𝟙 A)
  m : t.IsAbsKan
abbrev JFLeLiAbAdUnVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiAbAdUnVQData C
open Classical in
noncomputable abbrev JFLeLiAbAdUnVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiAbAdUnVQInputOf C) : Prop := (Bicategory.LeftLift.IsAbsKan.adjunction S.t S.m).unit = S.t.unit
end LeftLiftAbsoluteAdjunctionUnitValues
section LeftLiftAbsoluteAdjunctionRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeLiAbAdReVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
  g : B ⟶ A
  a : Bicategory.Adjunction f g
abbrev JFLeLiAbAdReVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFLeLiAbAdReVQData C
open Classical in
noncomputable abbrev JFLeLiAbAdReVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFLeLiAbAdReVQInputOf C) : Prop := (Bicategory.LeftLift.IsAbsKan.adjunction _ S.a.isAbsoluteLeftKanLift).unit = S.a.unit
end LeftLiftAbsoluteAdjunctionRecovery
section RightLiftWhiskerKanTransportValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiWhKaTrVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  s : Bicategory.RightLift f g
  E : C
  h : E ⟶ D
  t : Bicategory.RightLift f g
  u : s ≅ t
  m : (s.whisker h).IsKan
  v : (t.whisker h).IsKan
abbrev JFRiLiWhKaTrVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiWhKaTrVQData C
open Classical in
noncomputable abbrev JFRiLiWhKaTrVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiWhKaTrVQInputOf C) : Prop := Bicategory.RightLift.IsKan.whiskerOfCommute S.s S.t S.u S.h S.m = S.v
end RightLiftWhiskerKanTransportValues
section ExtractedLeftAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExLeAdVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
  [h : Bicategory.IsRightAdjoint f]
abbrev JFExLeAdVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFExLeAdVaQData C
open Classical in
noncomputable abbrev JFExLeAdVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFExLeAdVaQInputOf C) : Prop := letI := S.h; (Bicategory.Adjunction.ofIsRightAdjoint S.f).unit = (Bicategory.getLeftAdjoint S.f).adj.unit
end ExtractedLeftAdjunctionValues
section ExtractedRightAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExRiAdVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
  [h : Bicategory.IsLeftAdjoint f]
abbrev JFExRiAdVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFExRiAdVaQData C
open Classical in
noncomputable abbrev JFExRiAdVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFExRiAdVaQInputOf C) : Prop := letI := S.h; (Bicategory.Adjunction.ofIsLeftAdjoint S.f).unit = (Bicategory.getRightAdjoint S.f).adj.unit
end ExtractedRightAdjunctionValues
section RightExtensionIdentityCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiExIdCuVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  f : A ⟶ B
abbrev JFRiExIdCuVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiExIdCuVQData C
open Classical in
noncomputable abbrev JFRiExIdCuVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiExIdCuVQInputOf C) : Prop := (Bicategory.RightExtension.alongId S.f).counit = (Bicategory.leftUnitor S.f).hom
end RightExtensionIdentityCounitValues
section RightExtensionConstructedCounits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiExCoCuVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  h : B ⟶ D
  u : f ≫ h ⟶ g
abbrev JFRiExCoCuVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiExCoCuVaQData C
open Classical in
noncomputable abbrev JFRiExCoCuVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiExCoCuVaQInputOf C) : Prop := (Bicategory.RightExtension.mk (f := S.f) (g := S.g) S.h S.u).counit = S.u
end RightExtensionConstructedCounits
section RightLiftConstructedCounits
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiLiCoCuVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : B ⟶ A
  g : D ⟶ A
  h : D ⟶ B
  u : h ≫ f ⟶ g
abbrev JFRiLiCoCuVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiLiCoCuVaQData C
open Classical in
noncomputable abbrev JFRiLiCoCuVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiLiCoCuVaQInputOf C) : Prop := (Bicategory.RightLift.mk (f := S.f) (g := S.g) S.h S.u).counit = S.u
end RightLiftConstructedCounits
section RightExtensionMapConstructionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiExMaCoVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  A : C
  B : C
  D : C
  f : A ⟶ B
  g : A ⟶ D
  s : Bicategory.RightExtension f g
  t : Bicategory.RightExtension f g
  u : s.extension ⟶ t.extension
  w : Bicategory.whiskerLeft f u ≫ t.counit = s.counit
abbrev JFRiExMaCoVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFRiExMaCoVQData C
open Classical in
noncomputable abbrev JFRiExMaCoVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFRiExMaCoVQInputOf C) : Prop := (Bicategory.RightExtension.homMk (s := S.s) (t := S.t) S.u S.w).left = S.u
end RightExtensionMapConstructionValues
section BasedFunctorProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaFuPrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : D ⥤ C
abbrev JFBaFuPrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaFuPrVaQData C
open Classical in
noncomputable abbrev JFBaFuPrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaFuPrVaQInputOf C) : Prop := letI := S.d; (BasedCategory.ofFunctor S.F).p = S.F
end BasedFunctorProjectionValues
section BasedIsoConstructionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBaIsCnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : BasedCategory.{0,0} C
  Y : BasedCategory.{0,0} C
  F : BasedFunctor X Y
  G : BasedFunctor X Y
  e : F.toFunctor ≅ G.toFunctor
  h : ∀ a : X.obj, Functor.IsHomLift Y.p (𝟙 (X.p.obj a)) (e.hom.app a)
abbrev JFBaIsCnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBaIsCnVaQData C
open Classical in
noncomputable abbrev JFBaIsCnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBaIsCnVaQInputOf C) : Prop := (BasedNatIso.mkNatIso (F := S.F) (G := S.G) S.e S.h).hom.toNatTrans = S.e.hom
end BasedIsoConstructionValues
section HorizontalCommutingSquareRoundTrips
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHoCmSqRoQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  T : C ≌ D
  L : C ⥤ E
  R : D ⥤ J
  B : E ≌ J
  s : CatCommSq T.functor L R B.functor
abbrev JFHoCmSqRoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHoCmSqRoQData C
open Classical in
noncomputable abbrev JFHoCmSqRoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHoCmSqRoQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.j; let e := CatCommSq.hInvEquiv S.T S.L S.R S.B; e.symm (e S.s) = S.s
end HorizontalCommutingSquareRoundTrips
section VerticalCommutingSquareRoundTrips
open CategoryTheory CategoryTheory.Limits Opposite
structure JFVeCmSqRoQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  T : C ⥤ D
  L : C ≌ E
  R : D ≌ J
  B : E ⥤ J
  s : CatCommSq T L.functor R.functor B
abbrev JFVeCmSqRoQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFVeCmSqRoQData C
open Classical in
noncomputable abbrev JFVeCmSqRoQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFVeCmSqRoQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.j; let e := CatCommSq.vInvEquiv S.T S.L S.R S.B; e.symm (e S.s) = S.s
end VerticalCommutingSquareRoundTrips
section CatIsoForwardFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaIsFoFuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  e : Cat.of C ≅ Cat.of D
  X : C
abbrev JFCaIsFoFuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaIsFoFuVQData C
open Classical in
noncomputable abbrev JFCaIsFoFuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaIsFoFuVQInputOf C) : Prop := letI := S.d; (Cat.equivOfIso S.e).functor.obj S.X = S.e.hom.toFunctor.obj S.X
end CatIsoForwardFunctorValues
section DiscretePointTerminalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiPoTeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Discrete PUnit.{1}
abbrev JFDiPoTeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiPoTeVaQData C
open Classical in
noncomputable abbrev JFDiPoTeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiPoTeVaQInputOf C) : Prop := S.F.toCatHom = Cat.isTerminalDiscretePUnit.from (Cat.of C)
end DiscretePointTerminalValues
section TerminalCatDiscretePointValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTeCaDiPoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  h : IsTerminal (Cat.of C)
  X : C
abbrev JFTeCaDiPoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTeCaDiPoVQData C
open Classical in
noncomputable abbrev JFTeCaDiPoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTeCaDiPoVQInputOf C) : Prop := (Cat.isoDiscretePUnitOfIsTerminal S.h).hom.toFunctor.obj S.X = Discrete.mk PUnit.unit
end TerminalCatDiscretePointValues
section DiscreteUniqueTerminalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiUnTeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  [u : Unique C]
  [h : IsDiscrete C]
abbrev JFDiUnTeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiUnTeVaQData C
open Classical in
noncomputable abbrev JFDiUnTeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiUnTeVaQInputOf C) : Prop := letI := S.u; letI := S.h; (Cat.terminalIsoOfUniqueOfIsDiscrete (T := C)).hom = (Cat.isTerminalOfUniqueOfIsDiscrete (T := C)).from (⊤_ Cat.{0,0})
end DiscreteUniqueTerminalValues
section BundledStructureMapValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBuStMaVaQInputOf where
  C : Type
  c : Type → Type
  d : Type → Type
  f : ∀ {α}, c α → d α
  s : c C
open Classical in
noncomputable abbrev JFBuStMaVaQLawOf (S : JFBuStMaVaQInputOf) : Prop := (Bundled.map (c := S.c) (d := S.d) S.f (@Bundled.of S.c S.C S.s)).str = S.f S.s
end BundledStructureMapValues
section CokleisliCounitComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoKlCoCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  U : Comonad C
  X : C
abbrev JFCoKlCoCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoKlCoCpVQData C
open Classical in
noncomputable abbrev JFCoKlCoCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoKlCoCpVQInputOf C) : Prop := (Cokleisli.Adjunction.toCokleisliCompFromCokleisliIsoSelf S.U).hom.app S.X ≫ S.U.ε.app S.X = (Cokleisli.Adjunction.adj S.U).counit.app S.X
end CokleisliCounitComponentValues
section RightAdjointLiftBijectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightAdLfBjVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  F : D ⥤ C
  a : G ⊣ F
  A : C
  B : C
  X : D
  Y : D
  i : A ⟶ B
  p : X ⟶ Y
  u : G.obj A ⟶ X
  v : G.obj B ⟶ Y
  sq : CommSq u (G.map i) p v
  l : sq.LiftStruct
abbrev JFRightAdLfBjVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightAdLfBjVQData C
open Classical in
noncomputable abbrev JFRightAdLfBjVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightAdLfBjVQInputOf C) : Prop := letI := S.d; ((S.sq.rightAdjointLiftStructEquiv S.a) S.l).l = (S.a.homEquiv S.B S.X) S.l.l
end RightAdjointLiftBijectionValues
section LeftAdjointLiftBijectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftAdLfBjVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  G : C ⥤ D
  F : D ⥤ C
  a : G ⊣ F
  A : C
  B : C
  X : D
  Y : D
  i : A ⟶ B
  p : X ⟶ Y
  u : A ⟶ F.obj X
  v : B ⟶ F.obj Y
  sq : CommSq u i (F.map p) v
  l : sq.LiftStruct
abbrev JFLeftAdLfBjVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftAdLfBjVQData C
open Classical in
noncomputable abbrev JFLeftAdLfBjVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftAdLfBjVQInputOf C) : Prop := letI := S.d; ((S.sq.leftAdjointLiftStructEquiv S.a) S.l).l = (S.a.homEquiv S.B S.X).symm S.l.l
end LeftAdjointLiftBijectionValues
section ComonadTransportCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCmNdTrCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  T : Comonad C
  F : C ⥤ C
  i : (T : C ⥤ C) ≅ F
abbrev JFCmNdTrCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCmNdTrCoVQData C
open Classical in
noncomputable abbrev JFCmNdTrCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCmNdTrCoVQInputOf C) : Prop := (S.T.transport S.i).ε = S.i.inv ≫ S.T.ε
end ComonadTransportCounitValues
section ThreeStepPreorderFaceArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThreePrFaArVQInputOf where
  I : Type
  [i : Preorder I]
  x0 : I
  x1 : I
  x2 : I
  x3 : I
  h1 : x0 ≤ x1
  h2 : x1 ≤ x2
  h3 : x2 ≤ x3
open Classical in
noncomputable abbrev JFThreePrFaArVQLawOf (S : JFThreePrFaArVQInputOf) : Prop := letI := S.i; (ComposableArrows.threeδ₁Toδ₀' S.x0 S.x1 S.x2 S.x3 S.h1 S.h2 S.h3).app 0 = homOfLE S.h1 ∧ (ComposableArrows.threeδ₂Toδ₁' S.x0 S.x1 S.x2 S.x3 S.h1 S.h2 S.h3).app 1 = homOfLE S.h2 ∧ (ComposableArrows.threeδ₃Toδ₂' S.x0 S.x1 S.x2 S.x3 S.h1 S.h2 S.h3).app 2 = homOfLE S.h3
end ThreeStepPreorderFaceArrows
section FourStepPreorderFaceArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFourPrFaArVQInputOf where
  I : Type
  [i : Preorder I]
  x0 : I
  x1 : I
  x2 : I
  x3 : I
  x4 : I
  h1 : x0 ≤ x1
  h2 : x1 ≤ x2
  h3 : x2 ≤ x3
  h4 : x3 ≤ x4
open Classical in
noncomputable abbrev JFFourPrFaArVQLawOf (S : JFFourPrFaArVQInputOf) : Prop := letI := S.i; (ComposableArrows.fourδ₁Toδ₀' S.x0 S.x1 S.x2 S.x3 S.x4 S.h1 S.h2 S.h3 S.h4).app 0 = homOfLE S.h1 ∧ (ComposableArrows.fourδ₂Toδ₁' S.x0 S.x1 S.x2 S.x3 S.x4 S.h1 S.h2 S.h3 S.h4).app 1 = homOfLE S.h2 ∧ (ComposableArrows.fourδ₃Toδ₂' S.x0 S.x1 S.x2 S.x3 S.x4 S.h1 S.h2 S.h3 S.h4).app 2 = homOfLE S.h3 ∧ (ComposableArrows.fourδ₄Toδ₃' S.x0 S.x1 S.x2 S.x3 S.x4 S.h1 S.h2 S.h3 S.h4).app 3 = homOfLE S.h4
end FourStepPreorderFaceArrows
section LeftCoreFactorizationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftCoFaCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Groupoid.{0} G]
  D : Type
  [d : Groupoid.{0} D]
  H : G ⥤ C
  F : D ⥤ G
  X : D
abbrev JFLeftCoFaCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftCoFaCoVQData C
open Classical in
noncomputable abbrev JFLeftCoFaCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftCoFaCoVQInputOf C) : Prop := letI := S.g; letI := S.d; (Core.functorToCoreCompLeftIso S.H S.F).hom.app S.X = 𝟙 _
end LeftCoreFactorizationComponentValues
section RightCoreFactorizationComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightCoFaCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Groupoid.{0} G]
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : G ⥤ C
  F : C ⥤ D
  X : G
abbrev JFRightCoFaCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightCoFaCoVQData C
open Classical in
noncomputable abbrev JFRightCoFaCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightCoFaCoVQInputOf C) : Prop := letI := S.g; letI := S.d; (Core.functorToCoreCompRightIso S.H S.F).hom.app S.X = 𝟙 _
end RightCoreFactorizationComponentValues
section CoreInclusionFactorComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCrInFaCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : Core C
abbrev JFCrInFaCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCrInFaCoVQData C
open Classical in
noncomputable abbrev JFCrInFaCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCrInFaCoVQInputOf C) : Prop := (Core.functorToCoreInclusionIso (C := C)).hom.app S.X = 𝟙 S.X
end CoreInclusionFactorComponentValues
section GroupoidCoreSectionComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGrCoSeCoVQInputOf where
  G : Type
  [g : Groupoid.{0} G]
  X : Core G
open Classical in
noncomputable abbrev JFGrCoSeCoVQLawOf (S : JFGrCoSeCoVQInputOf) : Prop := letI := S.g; (Core.inclusionCompFunctorToCoreIso (G := S.G)).hom.app S.X = 𝟙 S.X
end GroupoidCoreSectionComponentValues
section PairedDiagonalCostructuredValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPaDiCoStVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C × C
  Y : CostructuredArrow (Functor.diag C) X
abbrev JFPaDiCoStVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPaDiCoStVQData C
open Classical in
noncomputable abbrev JFPaDiCoStVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPaDiCoStVQInputOf C) : Prop := ((CostructuredArrow.ofDiagEquivalence S.X).functor.obj S.Y).hom = S.Y.hom.2 ∧ ((CostructuredArrow.ofDiagEquivalence' S.X).functor.obj S.Y).hom = S.Y.hom.1
end PairedDiagonalCostructuredValues
section CostructuredProjectionLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsPrLgVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  Y : D
  X : C
  Z : CostructuredArrow (CostructuredArrow.proj F Y) X
abbrev JFCsPrLgVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsPrLgVaQData C
open Classical in
noncomputable abbrev JFCsPrLgVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsPrLgVaQInputOf C) : Prop := letI := S.d; ((CostructuredArrow.ofCostructuredArrowProjEquivalence S.F S.Y S.X).functor.obj S.Z).hom = S.Z.left.hom
end CostructuredProjectionLegValues
section CostructuredSliceLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCsSlLgVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  Y : Over X
  Z : CostructuredArrow (CostructuredArrow.toOver F X) Y
abbrev JFCsSlLgVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCsSlLgVaQData C
open Classical in
noncomputable abbrev JFCsSlLgVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCsSlLgVaQInputOf C) : Prop := letI := S.d; ((CostructuredArrow.costructuredArrowToOverEquivalence S.F S.Y).functor.obj S.Z).hom = S.Z.hom.left
end CostructuredSliceLegValues
section CoyonedaPreimageEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCyPrEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : coyoneda.obj (op X) ⟶ coyoneda.obj (op Y)
abbrev JFCyPrEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCyPrEvVQData C
open Classical in
noncomputable abbrev JFCyPrEvVQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyPrEvVQInputOf C) : S.Y ⟶ S.X := (Coyoneda.preimage S.f).unop
open Classical in
noncomputable abbrev JFCyPrEvVQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyPrEvVQInputOf C) : S.Y ⟶ S.X := S.f.app S.X (𝟙 S.X)
end CoyonedaPreimageEvaluationValues
section CoyonedaExtensionalityArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCyExArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  p : ∀ {Z : C}, (X ⟶ Z) → (Y ⟶ Z)
  q : ∀ {Z : C}, (Y ⟶ Z) → (X ⟶ Z)
  a : ∀ {Z : C} (f : X ⟶ Z), q (p f) = f
  b : ∀ {Z : C} (f : Y ⟶ Z), p (q f) = f
  n : ∀ {Z W : C} (f : Y ⟶ Z) (g : Z ⟶ W), q (f ≫ g) = q f ≫ g
abbrev JFCyExArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCyExArVQData C
open Classical in
noncomputable abbrev JFCyExArVQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyExArVQInputOf C) : S.X ⟶ S.Y := (Coyoneda.ext S.X S.Y S.p S.q S.a S.b S.n).hom
open Classical in
noncomputable abbrev JFCyExArVQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyExArVQInputOf C) : S.X ⟶ S.Y := S.q (𝟙 S.Y)
end CoyonedaExtensionalityArrowValues
section CoyonedaSingletonEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCySiEvVQInputOf where
  X : Type
  f : PUnit.{1} ⟶ X
open Classical in
noncomputable abbrev JFCySiEvVQLawOf (S : JFCySiEvVQInputOf) : Prop := Coyoneda.punitIso.hom.app S.X S.f = S.f PUnit.unit
end CoyonedaSingletonEvaluationValues
section CoyonedaOppositeEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCyOpEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : op Y ⟶ op X
abbrev JFCyOpEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCyOpEvVQData C
open Classical in
noncomputable abbrev JFCyOpEvVQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyOpEvVQInputOf C) : S.X ⟶ S.Y := ((Coyoneda.opIso (C := C)).hom.app (op S.X)).app S.Y S.f
open Classical in
noncomputable abbrev JFCyOpEvVQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCyOpEvVQInputOf C) : S.X ⟶ S.Y := S.f.unop
end CoyonedaOppositeEvaluationValues
section SignedEquivalencePowerValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiEqPoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  e : C ≌ C
  n : ℕ
abbrev JFSiEqPoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiEqPoVQData C
open Classical in
noncomputable abbrev JFSiEqPoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiEqPoVQInputOf C) : Prop := S.e.pow (Int.negSucc S.n) = S.e.symm.powNat (S.n + 1)
end SignedEquivalencePowerValues
section AdjustedEquivalenceCounitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFAdEqCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  u : 𝟭 C ≅ F ⋙ G
  v : G ⋙ F ≅ 𝟭 D
abbrev JFAdEqCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFAdEqCoVQData C
open Classical in
noncomputable abbrev JFAdEqCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFAdEqCoVQInputOf C) : Prop := letI := S.d; (CategoryTheory.Equivalence.mk S.F S.G S.u S.v).counitIso = S.v
end AdjustedEquivalenceCounitValues
section DualEquivalenceAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDuEqAdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : C ≌ D
  X : D
abbrev JFDuEqAdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDuEqAdVQData C
open Classical in
noncomputable abbrev JFDuEqAdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDuEqAdVQInputOf C) : Prop := letI := S.d; S.E.toAdjunction'.unit.app S.X = S.E.counitIso.inv.app S.X
end DualEquivalenceAdjunctionValues
section InverseTriangleEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInTrEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  G : D ⥤ C
  u : 𝟭 C ≅ F ⋙ G
  v : G ⋙ F ≅ 𝟭 D
  h : ∀ X : C, v.inv.app (F.obj X) ≫ F.map (u.inv.app X) = 𝟙 (F.obj X)
abbrev JFInTrEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFInTrEqVQData C
open Classical in
noncomputable abbrev JFInTrEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFInTrEqVQInputOf C) : Prop := letI := S.d; (Equivalence.mk'' S.F S.G S.u S.v S.h).unitIso = S.u
end InverseTriangleEquivalenceValues
section FiniteCategoryRepresentativeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiCaReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [f : FinCategory C]
  X : FinCategory.AsType C
abbrev JFFiCaReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiCaReVQData C
open Classical in
noncomputable abbrev JFFiCaReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiCaReVQInputOf C) : Prop := letI := S.f; (FinCategory.equivAsType C).functor.obj S.X = (FinCategory.objAsTypeEquiv C).functor.obj ((FinCategory.asTypeEquivObjAsType C).functor.obj S.X)
end FiniteCategoryRepresentativeValues
section OrthogonalReflectionCoproductLegs
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrReCpLgVQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  X : C
  Y : C
  Z : C
  f : X ⟶ Y
  h : W f
  g : X ⟶ Z
  [l : HasCoproduct (OrthogonalReflection.D₁.obj₁ (W := W) (Z := Z))]
  [r : HasCoproduct (OrthogonalReflection.D₁.obj₂ (W := W) (Z := Z))]
abbrev JFOrReCpLgVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrReCpLgVQData C
open Classical in
noncomputable abbrev JFOrReCpLgVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrReCpLgVQInputOf C) : Prop := letI := S.l; letI := S.r; OrthogonalReflection.D₁.ιLeft S.f S.h S.g ≫ OrthogonalReflection.D₁.l S.W S.Z = S.g ∧ OrthogonalReflection.D₁.ιLeft S.f S.h S.g ≫ OrthogonalReflection.D₁.t S.W S.Z = S.f ≫ OrthogonalReflection.D₁.ιRight S.f S.h S.g
end OrthogonalReflectionCoproductLegs
section LimitIterationStageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLmItStVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [b : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  [t : HasIterationOfShape J C]
  F : SmallObject.SuccStruct C
  j : J
  h : Order.IsSuccLimit j
  iter : ∀ i : J, i < j → F.Iteration i
  i : J
  k : i < j
abbrev JFLmItStVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLmItStVaQData C
open Classical in
noncomputable abbrev JFLmItStVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLmItStVaQInputOf C) : Prop := letI := S.l; letI := S.b; letI := S.s; letI := S.w; letI := S.t; (SmallObject.SuccStruct.Iteration.mkOfLimit.functor S.h S.iter).obj ⟨S.i, S.k.le⟩ = (SmallObject.SuccStruct.Iteration.mkOfLimit.inductiveSystem S.iter).obj ⟨S.i, S.k⟩
end LimitIterationStageValues
section CategorySumMorphismInductionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaSmMoInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : {x y : C ⊕ D} → (x ⟶ y) → Type
  a : ∀ x y : C, (f : x ⟶ y) → P ((CategoryTheory.Sum.inl_ C D).map f)
  b : ∀ x y : D, (f : x ⟶ y) → P ((CategoryTheory.Sum.inr_ C D).map f)
  X : C
  Y : C
  A : D
  B : D
  f : X ⟶ Y
  g : A ⟶ B
abbrev JFCaSmMoInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaSmMoInVQData C
open Classical in
noncomputable abbrev JFCaSmMoInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaSmMoInVQInputOf C) : Prop := letI := S.d; CategoryTheory.Sum.homInduction (P := S.P) S.a S.b ((CategoryTheory.Sum.inl_ C S.D).map S.f) = S.a S.X S.Y S.f ∧ CategoryTheory.Sum.homInduction (P := S.P) S.a S.b ((CategoryTheory.Sum.inr_ C S.D).map S.g) = S.b S.A S.B S.g
end CategorySumMorphismInductionValues
section LocalizedAdjunctionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoAdArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  G : C ⥤ D
  F : D ⥤ C
  a : G ⊣ F
  L : C ⥤ E
  M : D ⥤ H
  W : MorphismProperty C
  V : MorphismProperty D
  [l : L.IsLocalization W]
  [m : M.IsLocalization V]
  U : E ⥤ H
  T : H ⥤ E
  [g : CatCommSq G L M U]
  [f : CatCommSq F M L T]
abbrev JFLoAdArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoAdArVaQData C
open Classical in
noncomputable abbrev JFLoAdArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoAdArVaQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; letI := S.m; letI := S.g; letI := S.f; let A := S.a.localization S.L S.W S.M S.V S.U S.T; A.unit = Adjunction.Localization.ε S.a S.L S.W S.M S.U S.T ∧ A.counit = Adjunction.Localization.η S.a S.L S.M S.V S.U S.T
end LocalizedAdjunctionArrowValues
section DerivedAdjunctionArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeAdArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  G : C ⥤ D
  F : D ⥤ C
  a : G ⊣ F
  L : C ⥤ E
  M : D ⥤ H
  W : MorphismProperty C
  V : MorphismProperty D
  [l : L.IsLocalization W]
  [m : M.IsLocalization V]
  U : E ⥤ H
  T : H ⥤ E
  p : L ⋙ U ⟶ G ⋙ M
  q : F ⋙ L ⟶ M ⋙ T
  [u : U.IsLeftDerivedFunctor p W]
  [t : T.IsRightDerivedFunctor q V]
  [k : (U ⋙ T).IsLeftDerivedFunctor ((Functor.associator _ _ _).inv ≫ Functor.whiskerRight p T) W]
  [r : (T ⋙ U).IsRightDerivedFunctor (Functor.whiskerRight q U ≫ (Functor.associator _ _ _).hom) V]
abbrev JFDeAdArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeAdArVaQData C
open Classical in
noncomputable abbrev JFDeAdArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeAdArVaQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; letI := S.m; letI := S.u; letI := S.t; letI := S.k; letI := S.r; let A := S.a.derived S.W S.V S.p S.q; A.unit = S.a.derivedη S.W S.p S.q ∧ A.counit = S.a.derivedε S.V S.p S.q
end DerivedAdjunctionArrowValues
section DerivedAdjunctionPrescribedArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeAdPrArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  G : C ⥤ D
  F : D ⥤ C
  a : G ⊣ F
  L : C ⥤ E
  M : D ⥤ H
  W : MorphismProperty C
  V : MorphismProperty D
  [l : L.IsLocalization W]
  [m : M.IsLocalization V]
  U : E ⥤ H
  T : H ⥤ E
  p : L ⋙ U ⟶ G ⋙ M
  q : F ⋙ L ⟶ M ⋙ T
  [u : U.IsLeftDerivedFunctor p W]
  [t : T.IsRightDerivedFunctor q V]
  n : 𝟭 E ⟶ U ⋙ T
  z : T ⋙ U ⟶ 𝟭 H
  x : ∀ X : C, n.app (L.obj X) ≫ T.map (p.app X) = L.map (a.unit.app X) ≫ q.app (G.obj X)
  y : ∀ Y : D, U.map (q.app Y) ≫ z.app (M.obj Y) = p.app (F.obj Y) ≫ M.map (a.counit.app Y)
abbrev JFDeAdPrArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeAdPrArVQData C
open Classical in
noncomputable abbrev JFDeAdPrArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeAdPrArVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; letI := S.m; letI := S.u; letI := S.t; let A := S.a.derived' S.W S.V S.p S.q S.n S.z S.x S.y; A.unit = S.n ∧ A.counit = S.z
end DerivedAdjunctionPrescribedArrowValues
section CatLimitLiftEvaluationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaLmLfEvVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Cat.{0,0}
  s : Cone F
  i : C
abbrev JFCaLmLfEvVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCaLmLfEvVQData C
open Classical in
noncomputable abbrev JFCaLmLfEvVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCaLmLfEvVQInputOf C) : Prop := Cat.HasLimits.limitConeLift S.F S.s ≫ (Cat.HasLimits.limitCone S.F).π.app S.i = S.s.π.app S.i ∧ (Cat.HasLimits.limitConeIsLimit S.F).lift S.s = Cat.HasLimits.limitConeLift S.F S.s
end CatLimitLiftEvaluationValues
section StrictFilteredCompositeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStFiCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : FilteredObject C D
  Y : FilteredObject C D
  Z : FilteredObject C D
  f : X ⟶ Y
  g : Y ⟶ Z
  a : FilteredObject.isStrictHom C D f
  b : FilteredObject.isStrictHom C D g
abbrev JFStFiCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStFiCoVaQData C
open Classical in
noncomputable abbrev JFStFiCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStFiCoVaQInputOf C) : Prop := letI := S.d; FilteredObject.isStrictHom C S.D (S.f ≫ S.g)
end StrictFilteredCompositeValues
section FiltrationUnderlyingStageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiUnStVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : FilteredObject C D
  i : D
abbrev JFFiUnStVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiUnStVaQData C
open Classical in
noncomputable abbrev JFFiUnStVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiUnStVaQInputOf C) : Prop := letI := S.d; S.X.filtrationDiagram.obj S.i = (S.X.filtration.toMonoOver.obj S.i).obj.left
end FiltrationUnderlyingStageValues
section InducedBicategoryCellValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFInBcCeVaQData (C : Type) [Leanify.Types.SmallBicategory C] where
  B : Type
  F : B → C
  X : B
  Y : B
  f : F X ⟶ F Y
  g : F X ⟶ F Y
  a : f ⟶ g
abbrev JFInBcCeVaQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFInBcCeVaQData C
open Classical in
noncomputable abbrev JFInBcCeVaQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFInBcCeVaQInputOf C) : Prop := (Bicategory.InducedBicategory.mkHom₂ (F := S.F) (a := S.X) (b := S.Y) S.a).hom = S.a
end InducedBicategoryCellValues
section ExponentiablePullbackValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFExPbVaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : ChosenPullbacks C]
  X : C
  Y : C
  f : X ⟶ Y
  [h : ExponentiableMorphism f]
abbrev JFExPbVaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFExPbVaVQData C
open Classical in
noncomputable abbrev JFExPbVaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFExPbVaVQInputOf C) : Prop := letI : ChosenPullbacks C := S.p; IsExponentiable S.f
end ExponentiablePullbackValues
section LiftedSieveComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLiSiCpVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  V : Sieve X
abbrev JFLiSiCpVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLiSiCpVaQData C
open Classical in
noncomputable abbrev JFLiSiCpVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLiSiCpVaQInputOf C) : Prop := (Sieve.shrinkFunctorUliftFunctorIso.{0,0} S.V).inv ≫ Functor.whiskerRight (Sieve.shrinkFunctor.{0} S.V).ι CategoryTheory.uliftFunctor.{0,0} = (Sieve.shrinkFunctor.{0} S.V).ι ≫ shrinkYonedaUliftFunctorIso.{0,0}.inv.app S.X
end LiftedSieveComparisonValues
section ShrunkSieveUnderlyingArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShSiUnArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  V : Sieve X
  Y : Cᵒᵖ
  f : (Sieve.shrinkFunctor.{0} V).toFunctor.obj Y
abbrev JFShSiUnArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShSiUnArVQData C
open Classical in
noncomputable abbrev JFShSiUnArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShSiUnArVQInputOf C) : Prop := ((Sieve.shrinkFunctorIsoFunctor S.V).hom.app S.Y S.f).1 = shrinkYonedaObjObjEquiv S.f.1
end ShrunkSieveUnderlyingArrowValues
section TripleWhiskeringFirstComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFTrWhFiCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  I : Type
  [i : Leanify.Types.SmallCategory I]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  Z : Type
  [z : Leanify.Types.SmallCategory Z]
  F : C ⥤ D
  G : C ⥤ D
  a : F ⟶ G
  P : E ⥤ H
  Q : I ⥤ J
  T : D ⥤ H ⥤ J ⥤ Z
  X : C
  Y : E
  W : I
abbrev JFTrWhFiCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFTrWhFiCoVQData C
open Classical in
noncomputable abbrev JFTrWhFiCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFTrWhFiCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.i; letI := S.j; letI := S.z; ((((((Functor.whiskeringLeft₃Map S.E S.I S.H S.J S.Z S.a).app S.P).app S.Q).app S.T).app S.X).app S.Y).app S.W = ((S.T.map (S.a.app S.X)).app (S.P.obj S.Y)).app (S.Q.obj S.W)
end TripleWhiskeringFirstComponentValues
section BinaryCoproductClosureShapes
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiCoClShVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : C
abbrev JFBiCoClShVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiCoClShVaQData C
open Classical in
noncomputable abbrev JFBiCoClShVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiCoClShVaQInputOf C) : Prop := S.P.binaryCoproductsClosure S.X ↔ S.P.colimitClosure (Discrete WalkingPair) S.X
end BinaryCoproductClosureShapes
section ProductToFamilyComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrToFaCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  P : ObjectProperty C
  X : C
  Y : C
  f : X ⟶ Y
  h : P Y
  [p : HasProduct (P.productToFamily X)]
abbrev JFPrToFaCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrToFaCoVQData C
open Classical in
noncomputable abbrev JFPrToFaCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrToFaCoVQInputOf C) : Prop := letI := S.p; S.P.productTo S.X ≫ S.P.πProductTo S.f S.h = S.f
end ProductToFamilyComponentValues
section OrthogonalReflectionPushoutValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOrRePuVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  W : MorphismProperty C
  Z : C
  [l : HasCoproduct (OrthogonalReflection.D₁.obj₁ (W := W) (Z := Z))]
  [r : HasCoproduct (OrthogonalReflection.D₁.obj₂ (W := W) (Z := Z))]
  [p : HasPushouts C]
abbrev JFOrRePuVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOrRePuVaQData C
open Classical in
noncomputable abbrev JFOrRePuVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOrRePuVaQInputOf C) : Prop := letI := S.l; letI := S.r; letI := S.p; OrthogonalReflection.D₁.t S.W S.Z ≫ pushout.inl (OrthogonalReflection.D₁.t S.W S.Z) (OrthogonalReflection.D₁.l S.W S.Z) = OrthogonalReflection.D₁.l S.W S.Z ≫ OrthogonalReflection.toStep S.W S.Z
end OrthogonalReflectionPushoutValues
section ThinSkeletonMapComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkMaCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D ⥤ E
  X : ThinSkeleton C
  Y : ThinSkeleton C
  f : X ⟶ Y
  Z : ThinSkeleton D
abbrev JFThSkMaCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkMaCoVQData C
open Classical in
noncomputable abbrev JFThSkMaCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkMaCoVQInputOf C) : Prop := letI := S.d; letI := S.e; ((ThinSkeleton.map₂ S.F).map S.f).app S.Z = (ThinSkeleton.map₂NatTrans S.F S.f).app S.Z
end ThinSkeletonMapComponentValues
section ThinSkeletonOrderComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFThSkOrCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [t : Quiver.IsThin C]
  I : Type
  [o : PartialOrder I]
  e : C ≌ I
  X : ThinSkeleton C
  Y : ThinSkeleton C
abbrev JFThSkOrCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFThSkOrCpVQData C
open Classical in
noncomputable abbrev JFThSkOrCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFThSkOrCpVQInputOf C) : Prop := letI := S.t; letI := S.o; S.e.thinSkeletonOrderIso S.X ≤ S.e.thinSkeletonOrderIso S.Y ↔ S.X ≤ S.Y
end ThinSkeletonOrderComparisonValues
section ShrunkArrowMorphismValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShArMoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  A : Arrow (ShrinkHoms.{0} C)
abbrev JFShArMoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShArMoVaQData C
open Classical in
noncomputable abbrev JFShArMoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShArMoVaQInputOf C) : Prop := (Arrow.shrinkHomsEquiv.{0} C S.A).hom = (ShrinkHoms.equivalence.{0} C).inverse.map S.A.hom
end ShrunkArrowMorphismValues
section SmallRepresentativeArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmReArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  h : CoreSmallCategoryOfSet I C
  X : h.smallCategoryOfSet.obj
  Y : h.smallCategoryOfSet.obj
  f : X ⟶ Y
abbrev JFSmReArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmReArVaQData C
open Classical in
noncomputable abbrev JFSmReArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmReArVaQInputOf C) : Prop := (S.h.arrowEquiv (Arrow.mk S.f)).hom = S.h.equivalence.functor.map S.f ∧ S.h.fullyFaithfulFunctor.preimage (S.h.arrowEquiv (Arrow.mk S.f)).hom = S.f
end SmallRepresentativeArrowValues
section EndomorphismMonoidCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEnMoCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  f : X ⟶ X
  g : X ⟶ X
abbrev JFEnMoCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEnMoCoVaQData C
open Classical in
noncomputable abbrev JFEnMoCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEnMoCoVaQInputOf C) : Prop := CategoryTheory.End.asHom (CategoryTheory.End.of S.f * CategoryTheory.End.of S.g) = S.g ≫ S.f
end EndomorphismMonoidCompositionValues
section ReindexedFamilyDescentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFReFaDeVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  I : Type
  J : Type
  X : I → C
  B : C
  p : ∀ i, X i ⟶ B
  e : J ≃ I
  [h : EffectiveEpiFamily (fun j => X (e j)) (fun j => p (e j))]
  W : C
  f : ∀ i, X i ⟶ W
  a : ∀ {Z : C} (i k : I) (u : Z ⟶ X i) (v : Z ⟶ X k), u ≫ p i = v ≫ p k → u ≫ f i = v ≫ f k
  i : I
abbrev JFReFaDeVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFReFaDeVaQData C
open Classical in
noncomputable abbrev JFReFaDeVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFReFaDeVaQInputOf C) : Prop := letI := S.h; let P := EffectiveEpiFamilyStruct.reindex S.X S.p S.e (EffectiveEpiFamily.getStruct _ _); S.p S.i ≫ P.desc S.f S.a = S.f S.i
end ReindexedFamilyDescentValues
section OverPostSquareComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFOvPoSqCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : Over X
abbrev JFOvPoSqCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFOvPoSqCoVQData C
open Classical in
noncomputable abbrev JFOvPoSqCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFOvPoSqCoVQInputOf C) : Prop := letI := S.d; (TwoSquare.overPost S.F S.X).app S.Y = 𝟙 (S.F.obj S.Y.left)
end OverPostSquareComponentValues
section RightwardsStructuredArrowLegValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRiStArLgVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ H
  B : E ⥤ H
  w : TwoSquare T L R B
  X : C
  Y : D
  Z : E
  g : R.obj Y ⟶ B.obj Z
  a : Y ⟶ T.obj X
  b : L.obj X ⟶ Z
  k : R.map a ≫ w.app X ≫ B.map b = g
abbrev JFRiStArLgVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRiStArLgVQData C
open Classical in
noncomputable abbrev JFRiStArLgVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRiStArLgVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; let t := TwoSquare.StructuredArrowRightwards.mk S.w S.g S.X S.a S.b S.k; t.hom.left = S.a ∧ t.right.hom = S.b
end RightwardsStructuredArrowLegValues
section SpanBicategoryUnderlyingCellValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSpBiUnCeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  L : MorphismProperty C
  R : MorphismProperty C
  [l : L.ContainsIdentities]
  [r : R.ContainsIdentities]
  [p : L.HasPullbacksAgainst R]
  [u : L.IsStableUnderBaseChangeAgainst R]
  [v : R.IsStableUnderBaseChangeAgainst L]
  [w : L.IsStableUnderComposition]
  [z : R.IsStableUnderComposition]
  X : Span.SpanBicat C L R
  Y : Span.SpanBicat C L R
  A : X ⟶ Y
  B : X ⟶ Y
  f : A.apex ⟶ B.apex
  h : f ≫ B.l = A.l
  k : f ≫ B.r = A.r
abbrev JFSpBiUnCeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSpBiUnCeVQData C
open Classical in
noncomputable abbrev JFSpBiUnCeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSpBiUnCeVQInputOf C) : Prop := letI := S.l; letI := S.r; letI := S.p; letI := S.u; letI := S.v; letI := S.w; letI := S.z; (Span.SpanBicat.mkHom₂ (S := S.A) (S' := S.B) S.f S.h S.k).hom = S.f
end SpanBicategoryUnderlyingCellValues
section CardinalDirectedUnderlyingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaDiUnVaQInputOf where
  k : Cardinal.{0}
  [r : Fact k.IsRegular]
  J : PartOrdEmb.{0}
  [h : IsCardinalFiltered J k]
open Classical in
noncomputable abbrev JFCaDiUnVaQLawOf (S : JFCaDiUnVaQInputOf) : Prop := letI := S.r; letI := S.h; (CardinalDirectedPoset.ι (κ := S.k)).obj (CardinalDirectedPoset.of S.J) = S.J
end CardinalDirectedUnderlyingValues
section CardinalDirectedSingletonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaDiSiVaQInputOf where
  k : Cardinal.{0}
  [r : Fact k.IsRegular]
  X : Type
  x : X
open Classical in
noncomputable abbrev JFCaDiSiVaQLawOf (S : JFCaDiSiVaQInputOf) : Prop := letI := S.r; let A : (CardinalDirectedPoset.setCardinalLT S.k S.X).obj := CardinalDirectedPoset.SetCardinalLT.singleton S.k S.x; A.val = ({S.x} : Set S.X)
end CardinalDirectedSingletonValues
section CardinalDirectedRangeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCaDiRaVaQInputOf where
  k : Cardinal.{0}
  X : Type
  j : Set.Iio k
  f : j.val.ord.ToType → X
open Classical in
noncomputable abbrev JFCaDiRaVaQLawOf (S : JFCaDiRaVaQInputOf) : Prop := (CardinalDirectedPoset.SetCardinalLT.fromSigma S.k S.X ⟨S.j, S.f⟩).val = Set.range S.f
end CardinalDirectedRangeValues
section SmallTerminalDirectedValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmTeDiVaQInputOf where
  k : Cardinal.{0}
  [r : Fact k.IsRegular]
  J : CardinalDirectedPoset k
  [h : HasTerminal J.obj]
open Classical in
noncomputable abbrev JFSmTeDiVaQLawOf (S : JFSmTeDiVaQInputOf) : Prop := letI := S.r; CardinalDirectedPoset.hasCardinalLTWithTerminal S.k S.J ↔ HasCardinalLT S.J.obj S.k
end SmallTerminalDirectedValues
section DirectedColimitRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiCoReVQInputOf where
  k : Cardinal.{0}
  [r : Fact k.IsRegular]
  J : CardinalDirectedPoset k
open Classical in
noncomputable abbrev JFDiCoReVQLawOf (S : JFDiCoReVQInputOf) : Prop := letI := S.r; (CardinalDirectedPoset.isColimitCocone S.J).desc (CardinalDirectedPoset.cocone S.J) = 𝟙 _
end DirectedColimitRecoveryValues
section DirectedColimitWithTopRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiCoWithTopReVQInputOf where
  k : Cardinal.{0}
  [r : Fact k.IsRegular]
  J : CardinalDirectedPoset k
  l : Cardinal.{0}
  [s : Fact l.IsRegular]
open Classical in
noncomputable abbrev JFDiCoWithTopReVQLawOf (S : JFDiCoWithTopReVQInputOf) : Prop := letI := S.r; letI := S.s; (CardinalDirectedPoset.isColimitCoconeWithTop S.J S.l).desc (CardinalDirectedPoset.coconeWithTop S.J S.l) = 𝟙 _
end DirectedColimitWithTopRecoveryValues
section LeftPointwiseUniversalArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftPtUnArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.LeftExtension L F
  h : A.IsPointwiseLeftKanExtension
  B : Functor.LeftExtension L F
abbrev JFLeftPtUnArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftPtUnArVQData C
open Classical in
noncomputable abbrev JFLeftPtUnArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftPtUnArVQInputOf C) : Prop := letI := S.d; letI := S.ch; S.h.isUniversal.to S.B = S.h.homFrom S.B
end LeftPointwiseUniversalArrowValues
section LeftPointwiseObjectIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftPtObIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.LeftExtension L F
  X : D
  Y : D
  i : X ≅ Y
  h : A.IsPointwiseLeftKanExtensionAt X
abbrev JFLeftPtObIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftPtObIsVQData C
open Classical in
noncomputable abbrev JFLeftPtObIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftPtObIsVQInputOf C) : Prop := letI := S.d; letI := S.ch; S.A.isPointwiseLeftKanExtensionAtEquivOfIso' S.i S.h = S.A.isPointwiseLeftKanExtensionAtOfIso' S.h S.i
end LeftPointwiseObjectIsoValues
section LeftPointwiseExtensionIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftPtExIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.LeftExtension L F
  h : A.IsPointwiseLeftKanExtension
  B : Functor.LeftExtension L F
  i : A ≅ B
  X : D
abbrev JFLeftPtExIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftPtExIsVQData C
open Classical in
noncomputable abbrev JFLeftPtExIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftPtExIsVQInputOf C) : Prop := letI := S.d; letI := S.ch; Functor.LeftExtension.isPointwiseLeftKanExtensionEquivOfIso S.i S.h S.X = Functor.LeftExtension.isPointwiseLeftKanExtensionAtEquivOfIso S.i S.X (S.h S.X)
end LeftPointwiseExtensionIsoValues
section LeftPointwisePostcompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftPtPoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.LeftExtension L F
  h : A.IsPointwiseLeftKanExtension
  G : H ⥤ E
  [p : Functor.PreservesPointwiseLeftKanExtension G F L]
  X : D
abbrev JFLeftPtPoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftPtPoCoVQData C
open Classical in
noncomputable abbrev JFLeftPtPoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftPtPoCoVQInputOf C) : Prop := letI := S.d; letI := S.ch; letI := S.e; letI := S.p; S.h.postcompose S.G S.X = (S.h S.X).postcompose S.G
end LeftPointwisePostcompositionValues
section LeftUniversalPrecompositionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftUnPrCoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.LeftExtension L F
  h : A.IsUniversal
  G : E ⥤ C
  [p : G.IsEquivalence]
abbrev JFLeftUnPrCoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftUnPrCoReVQData C
open Classical in
noncomputable abbrev JFLeftUnPrCoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftUnPrCoReVQInputOf C) : Prop := letI := S.d; letI := S.ch; letI := S.e; letI := S.p; let u := Functor.LeftExtension.isUniversalPrecompEquiv S.L S.F S.G S.A; u.symm (u S.h) = S.h
end LeftUniversalPrecompositionRecoveryValues
section LeftUniversalPostcompositionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftUnPoCoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  M : C ⥤ E
  F : C ⥤ H
  G : D ⥤ E
  [p : G.IsEquivalence]
  i : L ⋙ G ≅ M
  A : Functor.LeftExtension M F
  h : A.IsUniversal
abbrev JFLeftUnPoCoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftUnPoCoReVQData C
open Classical in
noncomputable abbrev JFLeftUnPoCoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftUnPoCoReVQInputOf C) : Prop := letI := S.d; letI := S.ch; letI := S.e; letI := S.p; let u := Functor.LeftExtension.isUniversalPostcomp₁Equiv S.G S.i S.F S.A; u.symm (u S.h) = S.h
end LeftUniversalPostcompositionRecoveryValues
section LeftUniversalDiagramIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftUnDiIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.LeftExtension L F
  P : C ⥤ H
  B : Functor.LeftExtension L P
  i : F ≅ P
  j : A.right ≅ B.right
  w : A.hom ≫ Functor.whiskerLeft L j.hom = i.hom ≫ B.hom
  h : A.IsUniversal
abbrev JFLeftUnDiIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftUnDiIsVQData C
open Classical in
noncomputable abbrev JFLeftUnDiIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftUnDiIsVQInputOf C) : Prop := letI := S.d; letI := S.ch; let u := Functor.LeftExtension.isUniversalEquivOfIso₂ S.A S.B S.i S.j S.w; u.symm (u S.h) = S.h
end LeftUniversalDiagramIsoValues
section RightPointwiseUniversalArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightPtUnArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.RightExtension L F
  h : A.IsPointwiseRightKanExtension
  B : Functor.RightExtension L F
abbrev JFRightPtUnArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightPtUnArVQData C
open Classical in
noncomputable abbrev JFRightPtUnArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightPtUnArVQInputOf C) : Prop := letI := S.d; letI := S.ch; S.h.isUniversal.from S.B = S.h.homTo S.B
end RightPointwiseUniversalArrowValues
section RightPointwiseObjectIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightPtObIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.RightExtension L F
  X : D
  Y : D
  i : X ≅ Y
  h : A.IsPointwiseRightKanExtensionAt X
abbrev JFRightPtObIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightPtObIsVQData C
open Classical in
noncomputable abbrev JFRightPtObIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightPtObIsVQInputOf C) : Prop := letI := S.d; letI := S.ch; S.A.isPointwiseRightKanExtensionAtEquivOfIso' S.i S.h = S.A.isPointwiseRightKanExtensionAtOfIso' S.h S.i
end RightPointwiseObjectIsoValues
section RightPointwiseExtensionIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightPtExIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.RightExtension L F
  h : A.IsPointwiseRightKanExtension
  B : Functor.RightExtension L F
  i : A ≅ B
  X : D
abbrev JFRightPtExIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightPtExIsVQData C
open Classical in
noncomputable abbrev JFRightPtExIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightPtExIsVQInputOf C) : Prop := letI := S.d; letI := S.ch; Functor.RightExtension.isPointwiseRightKanExtensionEquivOfIso S.i S.h S.X = Functor.RightExtension.isPointwiseRightKanExtensionAtEquivOfIso S.i S.X (S.h S.X)
end RightPointwiseExtensionIsoValues
section RightPointwisePostcompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightPtPoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.RightExtension L F
  h : A.IsPointwiseRightKanExtension
  G : H ⥤ E
  [p : Functor.PreservesPointwiseRightKanExtension G F L]
  X : D
abbrev JFRightPtPoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightPtPoCoVQData C
open Classical in
noncomputable abbrev JFRightPtPoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightPtPoCoVQInputOf C) : Prop := letI := S.d; letI := S.ch; letI := S.e; letI := S.p; S.h.postcompose S.G S.X = (S.h S.X).postcompose S.G
end RightPointwisePostcompositionValues
section RightUniversalPrecompositionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightUnPrCoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.RightExtension L F
  h : A.IsUniversal
  G : E ⥤ C
  [p : G.IsEquivalence]
abbrev JFRightUnPrCoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightUnPrCoReVQData C
open Classical in
noncomputable abbrev JFRightUnPrCoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightUnPrCoReVQInputOf C) : Prop := letI := S.d; letI := S.ch; letI := S.e; letI := S.p; let u := Functor.RightExtension.isUniversalPrecompEquiv S.L S.F S.G S.A; u.symm (u S.h) = S.h
end RightUniversalPrecompositionRecoveryValues
section RightUniversalPostcompositionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightUnPoCoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  L : C ⥤ D
  M : C ⥤ E
  F : C ⥤ H
  G : D ⥤ E
  [p : G.IsEquivalence]
  i : L ⋙ G ≅ M
  A : Functor.RightExtension M F
  h : A.IsUniversal
abbrev JFRightUnPoCoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightUnPoCoReVQData C
open Classical in
noncomputable abbrev JFRightUnPoCoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightUnPoCoReVQInputOf C) : Prop := letI := S.d; letI := S.ch; letI := S.e; letI := S.p; let u := Functor.RightExtension.isUniversalPostcomp₁Equiv S.G S.i S.F S.A; u.symm (u S.h) = S.h
end RightUniversalPostcompositionRecoveryValues
section RightUniversalDiagramIsoValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightUnDiIsVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  H : Type
  [ch : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  F : C ⥤ H
  A : Functor.RightExtension L F
  P : C ⥤ H
  B : Functor.RightExtension L P
  i : F ≅ P
  j : A.left ≅ B.left
  w : Functor.whiskerLeft L j.hom ≫ B.hom = A.hom ≫ i.hom
  h : A.IsUniversal
abbrev JFRightUnDiIsVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightUnDiIsVQData C
open Classical in
noncomputable abbrev JFRightUnDiIsVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightUnDiIsVQInputOf C) : Prop := letI := S.d; letI := S.ch; let u := Functor.RightExtension.isUniversalEquivOfIso₂ S.A S.B S.i S.j S.w; u.symm (u S.h) = S.h
end RightUniversalDiagramIsoValues
section UniversalPastingOfLeftExtensions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFUnPaLeExVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  L : C ⥤ D
  M : D ⥤ E
  F : C ⥤ H
  G : D ⥤ H
  a : F ⟶ L ⋙ G
  u : (Functor.LeftExtension.mk G a).IsUniversal
  B : Functor.LeftExtension M G
  v : B.IsUniversal
abbrev JFUnPaLeExVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFUnPaLeExVQData C
open Classical in
noncomputable abbrev JFUnPaLeExVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFUnPaLeExVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; Functor.LeftExtension.isUniversalPrecomp₂Equiv S.a S.u S.B S.v = Functor.LeftExtension.isUniversalPrecomp₂ S.a S.u S.v
end UniversalPastingOfLeftExtensions
section DenseObjectFunctorTransports
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeObFnTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : D
  u : F.DenseAt X
  G : C ⥤ D
  i : F ≅ G
  Y : D
  j : X ≅ Y
abbrev JFDeObFnTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeObFnTrVQData C
open Classical in
noncomputable abbrev JFDeObFnTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeObFnTrVQInputOf C) : Prop := letI := S.d; (S.u.ofNatIso S.i).ofIso S.j = (S.u.ofIso S.j).ofNatIso S.i
end DenseObjectFunctorTransports
section DenseFinalPrecompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeFiPrCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  F : C ⥤ D
  X : D
  u : F.DenseAt X
  G : E ⥤ C
  [p : (CostructuredArrow.pre G F X).Final]
abbrev JFDeFiPrCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeFiPrCoVQData C
open Classical in
noncomputable abbrev JFDeFiPrCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeFiPrCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.p; Functor.DenseAt.precompEquivOfFinal S.G (S.u.precompOfFinal S.G) = S.u
end DenseFinalPrecompositionValues
section DenseEquivalencePostcompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeEqPoCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  F : C ⥤ D
  X : D
  u : F.DenseAt X
  G : D ⥤ E
  P : E ⥤ H
  [r : G.IsEquivalence]
  [t : P.IsEquivalence]
abbrev JFDeEqPoCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeEqPoCoVQData C
open Classical in
noncomputable abbrev JFDeEqPoCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeEqPoCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.r; letI := S.t; (S.u.postcompEquivalence S.G).postcompEquivalence S.P = S.u.postcompEquivalence (S.G ⋙ S.P)
end DenseEquivalencePostcompositionValues
section RepresentableInitialElementArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRepresentableInElArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  X : C
  h : F.RepresentableBy X
  A : F.Elements
abbrev JFRepresentableInElArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRepresentableInElArVQData C
open Classical in
noncomputable abbrev JFRepresentableInElArVQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRepresentableInElArVQInputOf C) : S.A.obj.unop ⟶ S.X := ((Functor.Elements.isInitialOfRepresentableBy S.h).to S.A).hom.unop
open Classical in
noncomputable abbrev JFRepresentableInElArVQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRepresentableInElArVQInputOf C) : S.A.obj.unop ⟶ S.X := S.h.homEquiv.symm S.A.val
end RepresentableInitialElementArrowValues
section CorepresentableInitialElementArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCorepresentableInElArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : C ⥤ Type
  X : C
  h : F.CorepresentableBy X
  A : F.Elements
abbrev JFCorepresentableInElArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCorepresentableInElArVQData C
open Classical in
noncomputable abbrev JFCorepresentableInElArVQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCorepresentableInElArVQInputOf C) : S.X ⟶ S.A.obj := ((Functor.Elements.isInitialOfCorepresentableBy S.h).to S.A).hom
open Classical in
noncomputable abbrev JFCorepresentableInElArVQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCorepresentableInElArVQInputOf C) : S.X ⟶ S.A.obj := S.h.homEquiv.symm S.A.val
end CorepresentableInitialElementArrowValues
section YonedaInitialElementArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFYoInElArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  A : (yoneda.obj X).Elements
abbrev JFYoInElArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFYoInElArVQData C
open Classical in
noncomputable abbrev JFYoInElArVQMappedOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoInElArVQInputOf C) : S.A.obj.unop ⟶ S.X := ((Functor.Elements.isInitialYonedaObj S.X).to S.A).hom.unop
open Classical in
noncomputable abbrev JFYoInElArVQImageOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFYoInElArVQInputOf C) : S.A.obj.unop ⟶ S.X := S.A.val
end YonedaInitialElementArrowValues
section ElementsShrunkYonedaProjectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFElShYoPrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  F : Cᵒᵖ ⥤ Type
  A : F.Elementsᵒᵖ
abbrev JFElShYoPrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFElShYoPrVQData C
open Classical in
noncomputable abbrev JFElShYoPrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFElShYoPrVQInputOf C) : Prop := (Functor.Elements.costructuredArrowShrinkYonedaEquivalenceFunctorCompProjIso S.F).hom.app S.A = 𝟙 _
end ElementsShrunkYonedaProjectionValues
section LeftExactSquarePointwiseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftExSqPoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ H
  B : E ⥤ H
  w : TwoSquare T L R B
  [p : w.GuitartExact]
  F : D ⥤ J
  A : Functor.LeftExtension R F
  u : A.IsPointwiseLeftKanExtension
  X : E
abbrev JFLeftExSqPoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftExSqPoVQData C
open Classical in
noncomputable abbrev JFLeftExSqPoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftExSqPoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.j; letI := S.p; S.u.compTwoSquare S.w S.X = (S.A.isPointwiseLeftKanExtensionAtCompTwoSquareEquiv S.w S.X).symm (S.u (S.B.obj S.X))
end LeftExactSquarePointwiseValues
section LeftExactSquareReflectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftExSqReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ H
  B : E ⥤ H
  w : TwoSquare T L R B
  [p : w.GuitartExact]
  F : D ⥤ J
  A : Functor.LeftExtension R F
  [q : B.EssSurj]
  v : (A.compTwoSquare w).IsPointwiseLeftKanExtension
abbrev JFLeftExSqReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftExSqReVQData C
open Classical in
noncomputable abbrev JFLeftExSqReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftExSqReVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.j; letI := S.p; letI := S.q; S.A.isPointwiseLeftKanExtensionEquivOfGuitartExact S.w S.v = S.A.isPointwiseLeftKanExtensionOfCompTwoSquare S.w S.v
end LeftExactSquareReflectionValues
section RightExactSquarePointwiseValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightExSqPoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ H
  B : E ⥤ H
  w : TwoSquare T L R B
  [p : w.GuitartExact]
  F : E ⥤ J
  A : Functor.RightExtension B F
  u : A.IsPointwiseRightKanExtension
  X : D
abbrev JFRightExSqPoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightExSqPoVQData C
open Classical in
noncomputable abbrev JFRightExSqPoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightExSqPoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.j; letI := S.p; S.u.compTwoSquare S.w S.X = (S.A.isPointwiseRightKanExtensionAtCompTwoSquareEquiv S.w S.X).symm (S.u (S.R.obj S.X))
end RightExactSquarePointwiseValues
section RightExactSquareReflectionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightExSqReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  H : Type
  [h : Leanify.Types.SmallCategory H]
  J : Type
  [j : Leanify.Types.SmallCategory J]
  T : C ⥤ D
  L : C ⥤ E
  R : D ⥤ H
  B : E ⥤ H
  w : TwoSquare T L R B
  [p : w.GuitartExact]
  F : E ⥤ J
  A : Functor.RightExtension B F
  [q : R.EssSurj]
  v : (A.compTwoSquare w).IsPointwiseRightKanExtension
abbrev JFRightExSqReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightExSqReVQData C
open Classical in
noncomputable abbrev JFRightExSqReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightExSqReVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.j; letI := S.p; letI := S.q; S.A.isPointwiseRightKanExtensionEquivOfGuitartExact S.w S.v = S.A.isPointwiseRightKanExtensionOfCompTwoSquare S.w S.v
end RightExactSquareReflectionValues
section CocartesianComparisonArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoCaCpArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : C ⥤ D
  X : D
  Y : D
  f : X ⟶ Y
  A : C
  B : C
  Z : C
  u : A ⟶ B
  v : A ⟶ Z
  [h : P.IsCocartesian f u]
  [k : P.IsCocartesian f v]
abbrev JFCoCaCpArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoCaCpArVQData C
open Classical in
noncomputable abbrev JFCoCaCpArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoCaCpArVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.k; (Functor.IsCocartesian.codomainUniqueUpToIso S.P S.f S.u S.v).hom = Functor.IsCocartesian.map S.P S.f S.u S.v
end CocartesianComparisonArrowValues
section StrongCocartesianComparisonArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFStCoCaCpArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : C ⥤ D
  X : D
  Y : D
  W : D
  f : X ⟶ Y
  g : X ⟶ W
  i : Y ≅ W
  a : g = f ≫ i.hom
  A : C
  B : C
  Z : C
  u : A ⟶ B
  v : A ⟶ Z
  [h : P.IsStronglyCocartesian f u]
  [k : P.IsStronglyCocartesian g v]
abbrev JFStCoCaCpArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFStCoCaCpArVQData C
open Classical in
noncomputable abbrev JFStCoCaCpArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFStCoCaCpArVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.k; (Functor.IsStronglyCocartesian.codomainIsoOfBaseIso S.P (g := S.i) S.a S.u S.v).hom = Functor.IsStronglyCocartesian.map S.P S.f S.u S.a S.v
end StrongCocartesianComparisonArrowValues
section FiberedPullbackTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFiPuTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  P : C ⥤ D
  [p : P.IsFibered]
  X : D
  Y : D
  Z : D
  A : C
  a : P.obj A = Z
  f : Y ⟶ Z
  g : X ⟶ Y
abbrev JFFiPuTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFiPuTrVaQData C
open Classical in
noncomputable abbrev JFFiPuTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFiPuTrVaQInputOf C) : Prop := letI := S.d; letI := S.p; (Functor.IsFibered.pullbackPullbackIso S.a S.f S.g).hom ≫ (Functor.IsPreFibered.pullbackMap (Functor.IsPreFibered.pullbackObj_proj S.a S.f) S.g ≫ Functor.IsPreFibered.pullbackMap S.a S.f) = Functor.IsPreFibered.pullbackMap S.a (S.g ≫ S.f)
end FiberedPullbackTriangleValues
section FreeGroupoidMapComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGrMaCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
abbrev JFFrGrMaCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGrMaCpVQData C
open Classical in
noncomputable abbrev JFFrGrMaCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGrMaCpVQInputOf C) : Prop := letI := S.d; (CategoryTheory.FreeGroupoid.ofCompMapIso S.F).hom.app S.X = 𝟙 _
end FreeGroupoidMapComparisonValues
section FreeGroupoidLiftFactorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrGrLfFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  G : Type
  [g : Groupoid.{0} G]
  F : C ⥤ G
abbrev JFFrGrLfFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFrGrLfFaVQData C
open Classical in
noncomputable abbrev JFFrGrLfFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFrGrLfFaVQInputOf C) : Prop := letI := S.g; let U := CategoryTheory.FreeGroupoid.strictUniversalPropertyFixedTarget (C := C) (G := S.G); CategoryTheory.FreeGroupoid.of C ⋙ U.lift S.F (by intro X Y f _; infer_instance) = S.F
end FreeGroupoidLiftFactorValues
section FreeBicategoryNormalUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrBiNoUnVQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : C
  Y : C
  f : FreeBicategory.Hom X Y
abbrev JFFrBiNoUnVQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiNoUnVQData C
open Classical in
noncomputable abbrev JFFrBiNoUnVQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiNoUnVQInputOf C) : Prop := letI : CategoryTheory.Category (FreeBicategory.Hom S.X S.Y) := FreeBicategory.homCategory (B := C) S.X S.Y; (FreeBicategory.normalizeUnitIso (B := C) S.X S.Y).hom.app S.f = (FreeBicategory.normalizeEquiv S.X S.Y).unitIso.hom.app S.f
end FreeBicategoryNormalUnitValues
section FreeBicategoryPathCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFrBiPaCoVQData (C : Type) [Leanify.Types.SmallQuiver C] where
  X : C
  Y : C
  Z : C
  f : Quiver.Path X Y
  g : Quiver.Path Y Z
abbrev JFFrBiPaCoVQInputOf (C : Type) [Leanify.Types.SmallQuiver C] := JFFrBiPaCoVQData C
open Classical in
noncomputable abbrev JFFrBiPaCoVQLawOf {C : Type} [Leanify.Types.SmallQuiver C] (S : JFFrBiPaCoVQInputOf C) : Prop := (FreeBicategory.inclusion C).mapComp (a := ⟨S.X⟩) (b := ⟨S.Y⟩) (c := ⟨S.Z⟩) ⟨S.f⟩ ⟨S.g⟩ = FreeBicategory.inclusionMapCompAux S.f S.g
end FreeBicategoryPathCompositionValues
section WellOrderedSectionInitialValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWeOrSeInVQInputOf where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  [b : OrderBot J]
  [w : WellFoundedLT J]
  F : Jᵒᵖ ⥤ Type
  D : F.WellOrderInductionData
  x : F.obj (op ⊥)
open Classical in
noncomputable abbrev JFWeOrSeInVQLawOf (S : JFWeOrSeInVQInputOf) : Prop := letI := S.l; letI := S.s; letI := S.b; letI := S.w; (S.D.sectionsMk S.x).val (op ⊥) = (Functor.WellOrderInductionData.Extension.zero S.D S.x).val
end WellOrderedSectionInitialValues
section WellOrderedSuccessorRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWeOrSuReVQInputOf where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  [b : OrderBot J]
  [w : WellFoundedLT J]
  F : Jᵒᵖ ⥤ Type
  D : F.WellOrderInductionData
  x : F.obj (op ⊥)
  j : J
  h : ¬IsMax j
  e : D.Extension x j
open Classical in
noncomputable abbrev JFWeOrSuReVQLawOf (S : JFWeOrSuReVQInputOf) : Prop := letI := S.l; letI := S.s; letI := S.b; letI := S.w; (S.e.succ S.h).ofLE (Order.le_succ S.j) = S.e
end WellOrderedSuccessorRestrictionValues
section WellOrderedLimitRestrictionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFWeOrLmReVQInputOf where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  [b : OrderBot J]
  [w : WellFoundedLT J]
  F : Jᵒᵖ ⥤ Type
  D : F.WellOrderInductionData
  x : F.obj (op ⊥)
  j : J
  h : Order.IsSuccLimit j
  e : ∀ i : J, i < j → D.Extension x i
  i : J
  u : i < j
open Classical in
noncomputable abbrev JFWeOrLmReVQLawOf (S : JFWeOrLmReVQInputOf) : Prop := letI := S.l; letI := S.s; letI := S.b; letI := S.w; (Functor.WellOrderInductionData.Extension.limit S.j S.h S.e).ofLE S.u.le = S.e S.i S.u
end WellOrderedLimitRestrictionValues
section SuccessorRestrictionComponentValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuReCoVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [s : SuccOrder J]
  j : J
  h : ¬IsMax j
  F : Set.Iic j ⥤ C
  X : C
  f : F.obj ⟨j, le_rfl⟩ ⟶ X
  i : Set.Iic j
abbrev JFSuReCoVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuReCoVaQData C
open Classical in
noncomputable abbrev JFSuReCoVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuReCoVaQInputOf C) : Prop := letI := S.l; letI := S.s; (SmallObject.SuccStruct.extendToSuccRestrictionLEIso S.h S.F S.f).app S.i = SmallObject.SuccStruct.extendToSuccObjIso S.h S.F S.f S.i.val S.i.prop ∧ SmallObject.SuccStruct.extendToSuccObjSuccIso S.h S.F S.f = SmallObject.SuccStruct.extendToSucc.objSuccIso S.h S.F S.X
end SuccessorRestrictionComponentValues
section SquareConjugateMatePastingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSquareConjugateMaPaVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  W : C
  g : X ⟶ Z
  h : Y ⟶ W
  A : X ⟶ Y
  B : Y ⟶ X
  D : Z ⟶ W
  E : W ⟶ Z
  F : Z ⟶ W
  G : W ⟶ Z
  a : Bicategory.Adjunction A B
  b : Bicategory.Adjunction D E
  c : Bicategory.Adjunction F G
  u : g ≫ D ⟶ A ≫ h
  v : F ⟶ D
abbrev JFSquareConjugateMaPaVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFSquareConjugateMaPaVQData C
open Classical in
noncomputable abbrev JFSquareConjugateMaPaVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFSquareConjugateMaPaVQInputOf C) : Prop := Bicategory.mateEquiv S.a S.c (Bicategory.leftAdjointSquareConjugate.vcomp S.u S.v) = Bicategory.rightAdjointSquareConjugate.vcomp (Bicategory.mateEquiv S.a S.b S.u) (Bicategory.conjugateEquiv S.b S.c S.v)
end SquareConjugateMatePastingValues
section ConjugateSquareMatePastingValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFConjugateSquareMaPaVQData (C : Type) [Leanify.Types.SmallBicategory C] where
  X : C
  Y : C
  Z : C
  W : C
  g : X ⟶ Z
  h : Y ⟶ W
  A : X ⟶ Y
  B : Y ⟶ X
  D : X ⟶ Y
  E : Y ⟶ X
  F : Z ⟶ W
  G : W ⟶ Z
  a : Bicategory.Adjunction A B
  b : Bicategory.Adjunction D E
  c : Bicategory.Adjunction F G
  u : D ⟶ A
  v : g ≫ F ⟶ D ≫ h
abbrev JFConjugateSquareMaPaVQInputOf (C : Type) [Leanify.Types.SmallBicategory C] := JFConjugateSquareMaPaVQData C
open Classical in
noncomputable abbrev JFConjugateSquareMaPaVQLawOf {C : Type} [Leanify.Types.SmallBicategory C] (S : JFConjugateSquareMaPaVQInputOf C) : Prop := Bicategory.mateEquiv S.a S.c (Bicategory.leftAdjointConjugateSquare.vcomp S.u S.v) = Bicategory.rightAdjointConjugateSquare.vcomp (Bicategory.conjugateEquiv S.a S.b S.u) (Bicategory.mateEquiv S.b S.c S.v)
end ConjugateSquareMatePastingValues
section IterationTruncationStageValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFItTrStVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : Type
  [l : LinearOrder J]
  [b : OrderBot J]
  [s : SuccOrder J]
  [w : WellFoundedLT J]
  [t : HasIterationOfShape J C]
  F : SmallObject.SuccStruct C
  j : J
  i : J
  k : J
  h : i ≤ j
  u : k ≤ i
  A : F.Iteration j
abbrev JFItTrStVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFItTrStVQData C
open Classical in
noncomputable abbrev JFItTrStVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFItTrStVQInputOf C) : Prop := letI := S.l; letI := S.b; letI := S.s; letI := S.w; letI := S.t; (S.A.trunc S.h).F.obj ⟨S.k, S.u⟩ = S.A.F.obj ⟨S.k, S.u.trans S.h⟩
end IterationTruncationStageValues
section CoverPullbackCoherenceComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoPuCoCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  Y : C
  Z : C
  f : Z ⟶ Y
  g : Y ⟶ X
abbrev JFCoPuCoCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoPuCoCpVQData C
open Classical in
noncomputable abbrev JFCoPuCoCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoPuCoCpVQInputOf C) : Prop := (S.J.pullbackId S.X).app S.V = S.V.pullbackId ∧ (S.J.pullbackComp S.f S.g).app S.V = S.V.pullbackComp S.f S.g
end CoverPullbackCoherenceComponents
section CoverBindLegFactorizations
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoBiLgFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  T : ∀ i : V.Arrow, J.Cover i.Y
  A : (V.bind T).Arrow
abbrev JFCoBiLgFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoBiLgFaVQData C
open Classical in
noncomputable abbrev JFCoBiLgFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoBiLgFaVQInputOf C) : Prop := S.A.toMiddle.f ≫ S.A.fromMiddle.f = (S.A.map (S.V.bindToBase S.T)).f
end CoverBindLegFactorizations
section CoverBaseRelationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoBaReVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  Y : C
  f : Y ⟶ X
  A : (V.pullback f).Arrow
  B : (V.pullback f).Arrow
  u : A.Relation B
abbrev JFCoBaReVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoBaReVaQData C
open Classical in
noncomputable abbrev JFCoBaReVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoBaReVaQInputOf C) : Prop := S.u.base.g₁ = S.u.g₁ ∧ S.u.base.g₂ = S.u.g₂
end CoverBaseRelationValues
section TopCoverObjectSieveValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFToCoObSiVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  I : Type
  Y : I → C
  a : J.CoversTop Y
  X : C
abbrev JFToCoObSiVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFToCoObSiVQData C
open Classical in
noncomputable abbrev JFToCoObSiVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFToCoObSiVQInputOf C) : Prop := (S.a.cover S.X).val = Sieve.ofObjects S.Y S.X
end TopCoverObjectSieveValues
section CoverMultiforkMapVertices
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoMuMaVeVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  P : Cᵒᵖ ⥤ D
  F : D ⥤ E
abbrev JFCoMuMaVeVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoMuMaVeVQData C
open Classical in
noncomputable abbrev JFCoMuMaVeVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoMuMaVeVQInputOf C) : Prop := letI := S.d; letI := S.e; (S.V.mapMultifork S.F S.P).hom.hom = 𝟙 _
end CoverMultiforkMapVertices
section SubcanonicalYonedaArrowRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSuYoArReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  [h : J.Subcanonical]
  X : C
  Y : C
  f : X ⟶ Y
abbrev JFSuYoArReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSuYoArReVQData C
open Classical in
noncomputable abbrev JFSuYoArReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSuYoArReVQInputOf C) : Prop := letI := S.h; S.J.yonedaFullyFaithful.preimage (S.J.yoneda.map S.f) = S.f ∧ (GrothendieckTopology.fullyFaithfulUliftYoneda.{0} S.J).preimage ((GrothendieckTopology.uliftYoneda.{0} S.J).map S.f) = S.f
end SubcanonicalYonedaArrowRecovery
section CoverageInsertionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoInReVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
abbrev JFCoInReVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoInReVaQData C
open Classical in
noncomputable abbrev JFCoInReVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoInReVaQInputOf C) : Prop := (Coverage.gi (C := C)).choice S.J.toCoverage (by rw [(Coverage.gi (C := C)).l_u_eq S.J]) = S.J
end CoverageInsertionRecoveryValues
section CompatibleSieveConeRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoSiCoReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  P : Cᵒᵖ ⥤ D
  V : Sieve X
  E : Dᵒᵖ
  x : Presieve.FamilyOfElements (P ⋙ coyoneda.obj E) V.arrows
  h : x.SieveCompatible
abbrev JFCoSiCoReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoSiCoReVQData C
open Classical in
noncomputable abbrev JFCoSiCoReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoSiCoReVQInputOf C) : Prop := letI := S.d; Presheaf.conesEquivSieveCompatibleFamily S.P S.V S.E S.h.cone.π = ⟨S.x, S.h⟩
end CompatibleSieveConeRecoveryValues
section ConeAmalgamationArrowValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoAmArVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  P : Cᵒᵖ ⥤ D
  V : Sieve X
  E : Dᵒᵖ
  x : Presieve.FamilyOfElements (P ⋙ coyoneda.obj E) V.arrows
  h : x.SieveCompatible
  f : h.cone ⟶ P.mapCone V.arrows.cocone.op
abbrev JFCoAmArVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoAmArVaQData C
open Classical in
noncomputable abbrev JFCoAmArVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoAmArVaQInputOf C) : Prop := letI := S.d; (Presheaf.homEquivAmalgamation S.h S.f).val = S.f.hom
end ConeAmalgamationArrowValues
section SheafMultiforkStructureValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShMuStVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  X : C
  V : J.Cover X
  P : Cᵒᵖ ⥤ D
  h : Presheaf.IsSheaf J P
abbrev JFShMuStVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShMuStVaQData C
open Classical in
noncomputable abbrev JFShMuStVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShMuStVaQInputOf C) : Prop := letI := S.d; Presheaf.isLimitOfIsSheaf S.J S.P S.V S.h = S.h.isLimitMultifork S.V
end SheafMultiforkStructureValues
section HypercoverMultiforkSelfLifts
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyMuSeLfVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  X : C
  V : J.OneHypercover.{0} X
  P : Sheaf J D
abbrev JFHyMuSeLfVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyMuSeLfVQData C
open Classical in
noncomputable abbrev JFHyMuSeLfVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyMuSeLfVQInputOf C) : Prop := letI := S.d; (S.V.isLimitMultifork S.P).lift (S.V.multifork S.P.obj) = 𝟙 _
end HypercoverMultiforkSelfLifts
section SheafTransportUnitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShTrUnVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  a : C ≌ D
  [q : a.inverse.IsDenseSubsite K J]
  [s : HasSheafify K E]
  P : Cᵒᵖ ⥤ E
abbrev JFShTrUnVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShTrUnVaQData C
open Classical in
noncomputable abbrev JFShTrUnVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShTrUnVaQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.q; letI := S.s; let A := S.a.transportSheafificationAdjunction S.J S.K S.E; let F := S.a.transportAndSheafify S.J S.K S.E; F.map (A.unit.app S.P) ≫ A.counit.app (F.obj S.P) = 𝟙 _
end SheafTransportUnitValues
section SheafTransportPresheafComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShTrPrCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  a : C ≌ D
  [q : a.inverse.IsDenseSubsite K J]
  P : Sheaf J E
  X : Cᵒᵖ
abbrev JFShTrPrCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShTrPrCoVQData C
open Classical in
noncomputable abbrev JFShTrPrCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShTrPrCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.q; ((S.a.transportIsoSheafToPresheaf S.J S.K S.E).hom.app S.P).app S.X = S.P.obj.map (S.a.op.unitIso.inv.app S.X)
end SheafTransportPresheafComponents
section SmallModelSheafificationValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSmMoShVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [s : HasSheafify ((equivSmallModel.{0} C).inverse.inducedTopology J) D]
  P : Cᵒᵖ ⥤ D
abbrev JFSmMoShVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSmMoShVaQData C
open Classical in
noncomputable abbrev JFSmMoShVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSmMoShVaQInputOf C) : Prop := letI := S.d; letI := S.s; (smallSheafify.{0} S.J S.D).obj S.P = ((equivSmallModel.{0} C).transportAndSheafify S.J ((equivSmallModel.{0} C).inverse.inducedTopology S.J) S.D).obj S.P
end SmallModelSheafificationValues
section HypercoverHomotopyLimitValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyHoLiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  f : E.Hom F
  g : F.Hom E
  a : PreOneHypercover.Homotopy (f.comp g) (.id E)
  k : PreOneHypercover.Homotopy (g.comp f) (.id F)
  P : Cᵒᵖ ⥤ D
  h : IsLimit (E.multifork P)
abbrev JFHyHoLiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyHoLiVaQData C
open Classical in
noncomputable abbrev JFHyHoLiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyHoLiVaQInputOf C) : Prop := letI := S.d; PreOneHypercover.Homotopy.isLimitMultiforkEquiv S.f S.g S.a S.k S.h = S.k.isLimitMultifork S.f S.g S.h
end HypercoverHomotopyLimitValues
section HypercoverCylinderIndexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyCyInVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  [p : HasPullbacks C]
  f : E.Hom F
  g : E.Hom F
  i : (PreOneHypercover.cylinder f g).I₀
abbrev JFHyCyInVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyCyInVaQData C
open Classical in
noncomputable abbrev JFHyCyInVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyCyInVaQInputOf C) : Prop := letI := S.p; (PreOneHypercover.cylinderHomotopy S.f S.g).H S.i = S.i.2
end HypercoverCylinderIndexValues
section HypercoverIntersectionIndexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyInIxVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  [p : HasPullbacks C]
  G : PreOneHypercover.{0} X
  f : G.Hom E
  g : G.Hom F
  i : G.I₀
  j : G.I₀
  k : G.I₁ i j
abbrev JFHyInIxVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyInIxVaQData C
open Classical in
noncomputable abbrev JFHyInIxVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyInIxVaQInputOf C) : Prop := letI := S.p; (PreOneHypercover.interLift S.f S.g).s₁ S.k = ⟨S.f.s₁ S.k, S.g.s₁ S.k⟩
end HypercoverIntersectionIndexValues
section HypercoverIsoLimitRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFHyIsLiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  E : PreOneHypercover.{0} X
  F : PreOneHypercover.{0} X
  i : E ≅ F
  P : Cᵒᵖ ⥤ D
  h : IsLimit (E.multifork P)
abbrev JFHyIsLiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFHyIsLiReVQData C
open Classical in
noncomputable abbrev JFHyIsLiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFHyIsLiReVQInputOf C) : Prop := letI := S.d; let u := PreOneHypercover.isLimitEquivOfIso S.i S.P; u.symm (u S.h) = S.h
end HypercoverIsoLimitRecoveryValues
section ShrunkFamilyRefinementValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShFaReVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  i : E.I₀
abbrev JFShFaReVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShFaReVaQData C
open Classical in
noncomputable abbrev JFShFaReVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShFaReVaQInputOf C) : Prop := let r := S.E.toShrink.comp S.E.fromShrink; r.h₀ S.i ≫ S.E.f (r.s₀ S.i) = S.E.f S.i
end ShrunkFamilyRefinementValues
section LeftCoverPullbackIndexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLeftCoPuIxVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasPullbacks C]
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  E : PreZeroHypercover.{0} X
  i : E.I₀
abbrev JFLeftCoPuIxVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLeftCoPuIxVQData C
open Classical in
noncomputable abbrev JFLeftCoPuIxVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLeftCoPuIxVQInputOf C) : Prop := letI := S.p; (PreZeroHypercover.pullbackCoverOfLeftIsoPullback₁ S.E S.f S.g).hom.s₀ S.i = S.i
end LeftCoverPullbackIndexValues
section RightCoverPullbackIndexValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFRightCoPuIxVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasPullbacks C]
  X : C
  Y : C
  Z : C
  f : X ⟶ Z
  g : Y ⟶ Z
  E : PreZeroHypercover.{0} Y
  i : E.I₀
abbrev JFRightCoPuIxVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFRightCoPuIxVQData C
open Classical in
noncomputable abbrev JFRightCoPuIxVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFRightCoPuIxVQInputOf C) : Prop := letI := S.p; (PreZeroHypercover.pullbackCoverOfRightIsoPullback₂ S.E S.f S.g).hom.s₀ S.i = S.i
end RightCoverPullbackIndexValues
section SaturatedCoverDiagonalValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSaCoDiVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  E : PreZeroHypercover.{0} X
  [p : E.HasPullbacks]
  i : E.I₀
abbrev JFSaCoDiVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSaCoDiVaQData C
open Classical in
noncomputable abbrev JFSaCoDiVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSaCoDiVaQInputOf C) : Prop := letI := S.p; S.E.toPreOneHypercoverHomotopy.a S.i = S.E.fromSaturateToSaturateHomotopy.a S.i
end SaturatedCoverDiagonalValues
section SaturatedCoverLimitRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSaCoLiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  X : C
  E : PreZeroHypercover.{0} X
  [p : E.HasPullbacks]
  F : Cᵒᵖ ⥤ D
  h : IsLimit (E.saturate.multifork F)
abbrev JFSaCoLiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSaCoLiReVQData C
open Classical in
noncomputable abbrev JFSaCoLiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSaCoLiReVQInputOf C) : Prop := letI := S.d; letI := S.p; let u := S.E.isLimitSaturateEquivOfHasPullbacks S.F; u.symm (u S.h) = S.h
end SaturatedCoverLimitRecovery
section BinarySieveLatticeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFBiSiLaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  V : Sieve X
  W : Sieve X
  Y : C
  f : Y ⟶ X
abbrev JFBiSiLaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFBiSiLaVaQData C
open Classical in
noncomputable abbrev JFBiSiLaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFBiSiLaVaQInputOf C) : Prop := (Sieve.union S.V S.W S.f ↔ S.V S.f ∨ S.W S.f) ∧ (Sieve.inter S.V S.W S.f ↔ S.V S.f ∧ S.W S.f)
end BinarySieveLatticeValues
section ArbitrarySieveLatticeValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFArSiLaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  T : Set (Sieve X)
  Y : C
  f : Y ⟶ X
abbrev JFArSiLaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFArSiLaVaQData C
open Classical in
noncomputable abbrev JFArSiLaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFArSiLaVaQInputOf C) : Prop := (Sieve.sup S.T S.f ↔ ∃ V ∈ S.T, V S.f) ∧ (Sieve.inf S.T S.f ↔ ∀ V ∈ S.T, V S.f)
end ArbitrarySieveLatticeValues
section PresieveBindFactorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrSiBiFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  V : Presieve X
  T : ∀ ⦃W⦄ ⦃f : W ⟶ X⦄, V f → Presieve W
  f : Y ⟶ X
  a : Presieve.bind V T f
abbrev JFPrSiBiFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrSiBiFaVQData C
open Classical in
noncomputable abbrev JFPrSiBiFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSiBiFaVQInputOf C) : Prop := let t := Presieve.bind.bindStruct S.a; t.g ≫ t.f = S.f
end PresieveBindFactorValues
section PresievePushforwardFactorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrSiPuFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  X : C
  Y : D
  V : Presieve X
  f : Y ⟶ F.obj X
  h : V.functorPushforward F f
abbrev JFPrSiPuFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrSiPuFaVQData C
open Classical in
noncomputable abbrev JFPrSiPuFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrSiPuFaVQInputOf C) : Prop := letI := S.d; let t := Presieve.getFunctorPushforwardStructure S.h; S.f = t.lift ≫ S.F.map t.premap
end PresievePushforwardFactorValues
section MonoSieveInsertionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMonoSiInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : Y ⟶ X
  [a : Mono f]
  V : Sieve Y
abbrev JFMonoSiInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMonoSiInVQData C
open Classical in
noncomputable abbrev JFMonoSiInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMonoSiInVQInputOf C) : Prop := letI := S.a; (Sieve.galoisCoinsertionOfMono S.f).choice (Sieve.pushforward S.f S.V) (by rw [(Sieve.galoisCoinsertionOfMono S.f).u_l_eq S.V]) = S.V
end MonoSieveInsertionValues
section SplitEpiSieveInsertionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSplitEpiSiInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : Y ⟶ X
  [a : IsSplitEpi f]
  V : Sieve X
abbrev JFSplitEpiSiInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSplitEpiSiInVQData C
open Classical in
noncomputable abbrev JFSplitEpiSiInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSplitEpiSiInVQInputOf C) : Prop := letI := S.a; (Sieve.galoisInsertionOfIsSplitEpi S.f).choice (Sieve.pullback S.f S.V) (by rw [(Sieve.galoisInsertionOfIsSplitEpi S.f).l_u_eq S.V]) = S.V
end SplitEpiSieveInsertionValues
section FullFaithfulSieveInsertionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFullFaithfulSiInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [a : F.Full]
  [b : F.Faithful]
  X : C
  V : Sieve X
abbrev JFFullFaithfulSiInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFullFaithfulSiInVQData C
open Classical in
noncomputable abbrev JFFullFaithfulSiInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFullFaithfulSiInVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; (Sieve.fullyFaithfulFunctorGaloisCoinsertion S.F S.X).choice (Sieve.functorPushforward S.F S.V) (by rw [(Sieve.fullyFaithfulFunctorGaloisCoinsertion S.F S.X).u_l_eq S.V]) = S.V
end FullFaithfulSieveInsertionValues
section EssentialFullSieveInsertionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEssentialFullSiInVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  F : C ⥤ D
  [a : F.Full]
  [b : F.EssSurj]
  X : C
  V : Sieve (F.obj X)
abbrev JFEssentialFullSiInVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEssentialFullSiInVQData C
open Classical in
noncomputable abbrev JFEssentialFullSiInVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEssentialFullSiInVQInputOf C) : Prop := letI := S.d; letI := S.a; letI := S.b; (Sieve.essSurjFullFunctorGaloisInsertion S.F S.X).choice (Sieve.functorPullback S.F S.V) (by rw [(Sieve.essSurjFullFunctorGaloisInsertion S.F S.X).l_u_eq S.V]) = S.V
end EssentialFullSieveInsertionValues
section SieveGenerationRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFSiGeReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  V : Sieve X
abbrev JFSiGeReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFSiGeReVQData C
open Classical in
noncomputable abbrev JFSiGeReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSiGeReVQInputOf C) : Prop := (Sieve.giGenerate (X := S.X)).choice S.V.arrows (by rw [(Sieve.giGenerate (X := S.X)).l_u_eq S.V]) = S.V
end SieveGenerationRecoveryValues
section PretopologyInsertionRecoveryValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFPrToInReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  [p : HasPullbacks C]
  J : GrothendieckTopology C
abbrev JFPrToInReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFPrToInReVQData C
open Classical in
noncomputable abbrev JFPrToInReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFPrToInReVQInputOf C) : Prop := letI := S.p; (Pretopology.gi (C := C)).choice S.J.toPretopology (by rw [(Pretopology.gi (C := C)).l_u_eq S.J]) = S.J
end PretopologyInsertionRecoveryValues
section CompatibleFamilyPushforwardValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoFaPuVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  K : GrothendieckTopology D
  F : C ⥤ D
  a : CompatiblePreserving.{0} K F
  P : Sheaf K (Type 0)
  X : C
  Y : C
  V : Presieve X
  x : Presieve.FamilyOfElements (F.op ⋙ P.obj) V
  h : x.Compatible
  f : Y ⟶ X
  u : V f
abbrev JFCoFaPuVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoFaPuVaQData C
open Classical in
noncomputable abbrev JFCoFaPuVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoFaPuVaQInputOf C) : Prop := letI := S.d; S.x.functorPushforward S.F (S.F.map S.f) (Presieve.image_mem_functorPushforward S.F S.V S.u) = S.x S.f S.u
end CompatibleFamilyPushforwardValues
section DenseHypercoverExtensionObjects
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyExObVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsDenseSubsite J K]
  [l : HasLimitsOfSize.{0,0} E]
  G : Sheaf J E
  a : ∀ X, F.OneHypercoverDenseData.{0} J K X
  X : D
abbrev JFDeHyExObVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyExObVQData C
open Classical in
noncomputable abbrev JFDeHyExObVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyExObVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; (Functor.OneHypercoverDenseData.essSurj.sheaf S.a S.G).obj = Functor.OneHypercoverDenseData.essSurj.presheaf S.a S.G ∧ (Functor.OneHypercoverDenseData.essSurj.presheaf S.a S.G).obj (op S.X) = Functor.OneHypercoverDenseData.essSurj.presheafObj S.a S.G S.X
end DenseHypercoverExtensionObjects
section DenseHypercoverExtensionRestrictions
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyExReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsDenseSubsite J K]
  [l : HasLimitsOfSize.{0,0} E]
  G : Sheaf J E
  a : ∀ X, F.OneHypercoverDenseData.{0} J K X
  X : D
  Y : D
  f : X ⟶ Y
  i : (a X).I₀
abbrev JFDeHyExReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyExReVQData C
open Classical in
noncomputable abbrev JFDeHyExReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyExReVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; Functor.OneHypercoverDenseData.essSurj.presheafMap S.a S.G S.f ≫ Functor.OneHypercoverDenseData.essSurj.presheafObjπ S.a S.G S.X S.i = Functor.OneHypercoverDenseData.essSurj.restriction S.a S.G ((S.a S.X).f S.i ≫ S.f)
end DenseHypercoverExtensionRestrictions
section DenseHypercoverExtensionMultiforks
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyExMuVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsDenseSubsite J K]
  [l : HasLimitsOfSize.{0,0} E]
  G : Sheaf J E
  a : ∀ X, F.OneHypercoverDenseData.{0} J K X
  X : D
abbrev JFDeHyExMuVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyExMuVQData C
open Classical in
noncomputable abbrev JFDeHyExMuVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyExMuVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; (Functor.OneHypercoverDenseData.essSurj.presheafObjIsLimit S.a S.G S.X).lift (Functor.OneHypercoverDenseData.essSurj.presheafObjMultifork S.a S.G S.X) = 𝟙 _
end DenseHypercoverExtensionMultiforks
section DenseHypercoverComparisonComponents
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyCpCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsDenseSubsite J K]
  [l : HasLimitsOfSize.{0,0} E]
  G : Sheaf J E
  a : ∀ X, F.OneHypercoverDenseData.{0} J K X
  X : C
abbrev JFDeHyCpCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyCpCoVQData C
open Classical in
noncomputable abbrev JFDeHyCpCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyCpCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; let i := Functor.OneHypercoverDenseData.essSurj.presheafObjObjIso S.a S.G S.X; i.hom = Functor.OneHypercoverDenseData.essSurj.presheafObjObjIso.hom S.a S.G S.X ∧ i.inv = Functor.OneHypercoverDenseData.essSurj.presheafObjObjIso.inv S.a S.G S.X
end DenseHypercoverComparisonComponents
section DenseHypercoverSheafRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyShReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsDenseSubsite J K]
  [l : HasLimitsOfSize.{0,0} E]
  G : Sheaf J E
  a : ∀ X, F.OneHypercoverDenseData.{0} J K X
  X : C
abbrev JFDeHyShReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyShReVQData C
open Classical in
noncomputable abbrev JFDeHyShReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyShReVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; ((sheafToPresheaf S.J S.E).map (Functor.OneHypercoverDenseData.essSurj.sheafIso S.a S.G).hom).app (op S.X) = (Functor.OneHypercoverDenseData.essSurj.compPresheafIso S.a S.G).hom.app (op S.X)
end DenseHypercoverSheafRecovery
section DenseHypercoverRestrictionFactors
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyReFaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsDenseSubsite J K]
  [l : HasLimitsOfSize.{0,0} E]
  G : Sheaf J E
  a : ∀ X, F.OneHypercoverDenseData.{0} J K X
  X : D
  A : C
  B : C
  f : F.obj A ⟶ X
  g : B ⟶ A
  u : (a X).SieveStruct f g
abbrev JFDeHyReFaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyReFaVQData C
open Classical in
noncomputable abbrev JFDeHyReFaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyReFaVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.l; Functor.OneHypercoverDenseData.essSurj.restriction S.a S.G S.f ≫ S.G.obj.map S.g.op = Functor.OneHypercoverDenseData.essSurj.restriction.res S.a S.G S.u
end DenseHypercoverRestrictionFactors
section DenseHypercoverChoiceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeHyChVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [p : F.IsDenseSubsite J K]
  [h : Functor.IsOneHypercoverDense.{0} F J K]
  X : D
abbrev JFDeHyChVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeHyChVaQData C
open Classical in
noncomputable abbrev JFDeHyChVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeHyChVaQInputOf C) : Prop := letI := S.d; letI := S.p; letI := S.h; (S.F.oneHypercoverDenseData S.J S.K S.X).toOneHypercover.sieve₀ ∈ S.K S.X
end DenseHypercoverChoiceValues
section EffectiveEpiSieveRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEfEpSiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  X : C
  Y : C
  f : Y ⟶ X
  h : IsColimit (Sieve.generateSingleton f : Presieve X).cocone
abbrev JFEfEpSiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEfEpSiReVQData C
open Classical in
noncomputable abbrev JFEfEpSiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEfEpSiReVQInputOf C) : Prop := isColimitOfEffectiveEpiStruct S.f (effectiveEpiStructOfIsColimit S.f S.h) = S.h
end EffectiveEpiSieveRecovery
section EffectiveEpiFamilySieveRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEfEpFamilySiReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  B : C
  I : Type
  X : I → C
  p : ∀ i, X i ⟶ B
  h : IsColimit (Sieve.generateFamily X p : Presieve B).cocone
abbrev JFEfEpFamilySiReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEfEpFamilySiReVQData C
open Classical in
noncomputable abbrev JFEfEpFamilySiReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEfEpFamilySiReVQInputOf C) : Prop := isColimitOfEffectiveEpiFamilyStruct S.X S.p (effectiveEpiFamilyStructOfIsColimit S.X S.p S.h) = S.h
end EffectiveEpiFamilySieveRecovery
section EmptyCoverTerminalArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFEmCoTeArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  P : Sheaf J D
  X : C
  a : ⊥ ∈ J X
  Y : D
  f : Y ⟶ P.obj.obj (op X)
abbrev JFEmCoTeArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFEmCoTeArVQData C
open Classical in
noncomputable abbrev JFEmCoTeArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFEmCoTeArVQInputOf C) : Prop := letI := S.d; S.f = (S.P.isTerminalOfBotCover S.X S.a).from S.Y
end EmptyCoverTerminalArrows
section DiscreteTopologyTerminalSheafArrows
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDiToTeShArVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  h : J = ⊤
  P : Sheaf J D
  Q : Sheaf J D
  f : P ⟶ Q
abbrev JFDiToTeShArVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDiToTeShArVQData C
open Classical in
noncomputable abbrev JFDiToTeShArVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDiToTeShArVQInputOf C) : Prop := letI := S.d; S.f = (Sheaf.isTerminalOfEqTop S.h S.Q).from S.P
end DiscreteTopologyTerminalSheafArrows
section GlobalSectionsTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : HasWeakSheafify J D]
  [g : HasGlobalSectionsFunctor J D]
  X : D
abbrev JFGlSeTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeTrVaQData C
open Classical in
noncomputable abbrev JFGlSeTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeTrVaQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.g; let a := constantSheafΓAdj S.J S.D; let F := constantSheaf S.J S.D; F.map (a.unit.app S.X) ≫ a.counit.app (F.obj S.X) = 𝟙 _
end GlobalSectionsTriangleValues
section GlobalSectionsTerminalNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeTeNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : HasWeakSheafify J D]
  [g : HasTerminal C]
  X : C
  a : IsTerminal X
  P : Sheaf J D
  Q : Sheaf J D
  f : P ⟶ Q
abbrev JFGlSeTeNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeTeNaVQData C
open Classical in
noncomputable abbrev JFGlSeTeNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeTeNaVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.g; let t := Sheaf.ΓNatIsoSheafSections S.J S.D S.a; (Sheaf.Γ S.J S.D).map S.f ≫ t.hom.app S.Q = t.hom.app S.P ≫ ((sheafSections S.J S.D).obj (op S.X)).map S.f
end GlobalSectionsTerminalNaturality
section GlobalSectionsLimitNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeLmNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : HasWeakSheafify J D]
  [g : HasLimitsOfShape Cᵒᵖ D]
  P : Sheaf J D
  Q : Sheaf J D
  f : P ⟶ Q
abbrev JFGlSeLmNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeLmNaVQData C
open Classical in
noncomputable abbrev JFGlSeLmNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeLmNaVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.g; let t := Sheaf.ΓNatIsoLim S.J S.D; (Sheaf.Γ S.J S.D).map S.f ≫ t.hom.app S.Q = t.hom.app S.P ≫ lim.map ((sheafToPresheaf S.J S.D).map S.f)
end GlobalSectionsLimitNaturality
section GlobalSectionSectionsFunctorValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeSectionsFunctorVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  P : Sheaf J (Type 0)
  x : (Sheaf.Γ J (Type 0)).obj P
abbrev JFGlSeSectionsFunctorVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeSectionsFunctorVaQData C
open Classical in
noncomputable abbrev JFGlSeSectionsFunctorVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeSectionsFunctorVaQInputOf C) : Prop := (Sheaf.ΓNatIsoSectionsFunctor S.J).hom.app S.P S.x = Sheaf.ΓObjEquivSections S.J S.P S.x
end GlobalSectionSectionsFunctorValues
section GlobalSectionCoyonedaValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFGlSeCoyonedaVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  J : GrothendieckTopology C
  P : Sheaf J (Type 0)
  x : (Sheaf.Γ J (Type 0)).obj P
abbrev JFGlSeCoyonedaVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFGlSeCoyonedaVaQData C
open Classical in
noncomputable abbrev JFGlSeCoyonedaVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFGlSeCoyonedaVaQInputOf C) : Prop := (Sheaf.ΓNatIsoCoyoneda S.J PUnit.{1}).hom.app S.P S.x = Sheaf.ΓObjEquivHom S.J S.P PUnit.{1} S.x
end GlobalSectionCoyonedaValues
section LocalSitePointFiberNaturality
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoSiPoFiNaVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : J.IsLocalSite]
  [l : HasColimitsOfSize.{0,0} D]
  [s : HasWeakSheafify J D]
  P : Sheaf J D
  Q : Sheaf J D
  f : P ⟶ Q
abbrev JFLoSiPoFiNaVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoSiPoFiNaVQData C
open Classical in
noncomputable abbrev JFLoSiPoFiNaVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoSiPoFiNaVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.l; letI := S.s; let i := GrothendieckTopology.IsLocalSite.pointSheafFiberIso.{0} S.J S.D; (GrothendieckTopology.IsLocalSite.point.{0} S.J).sheafFiber.map S.f ≫ i.hom.app S.Q = i.hom.app S.P ≫ (Sheaf.Γ S.J S.D).map S.f
end LocalSitePointFiberNaturality
section LocalSiteAdjointTripleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoSiAdTrVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : J.IsLocalSite]
  [l : HasColimitsOfSize.{0,0} D]
  [s : HasWeakSheafify J D]
  [p : HasProducts.{0} D]
abbrev JFLoSiAdTrVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoSiAdTrVQData C
open Classical in
noncomputable abbrev JFLoSiAdTrVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoSiAdTrVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.l; letI := S.s; letI := S.p; let t := GrothendieckTopology.IsLocalSite.constantΓCoconstantTriple.{0} S.J S.D; t.adj₁ = constantSheafΓAdj S.J S.D ∧ t.adj₂ = GrothendieckTopology.IsLocalSite.ΓCoconstantSheafAdj.{0} S.J S.D
end LocalSiteAdjointTripleValues
section LocalSiteFullyFaithfulRecovery
open CategoryTheory CategoryTheory.Limits Opposite
structure JFLoSiFuFaReVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [h : J.IsLocalSite]
  [l : HasColimitsOfSize.{0,0} D]
  [s : HasWeakSheafify J D]
  [p : HasProducts.{0} D]
  X : D
  Y : D
  f : X ⟶ Y
abbrev JFLoSiFuFaReVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFLoSiFuFaReVQData C
open Classical in
noncomputable abbrev JFLoSiFuFaReVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFLoSiFuFaReVQInputOf C) : Prop := letI := S.d; letI := S.h; letI := S.l; letI := S.s; letI := S.p; (GrothendieckTopology.IsLocalSite.fullyFaithfulConstantSheaf.{0} S.J S.D).preimage ((constantSheaf S.J S.D).map S.f) = S.f ∧ (GrothendieckTopology.IsLocalSite.fullyFaithfulCoconstantSheaf.{0} S.J S.D).preimage ((GrothendieckTopology.IsLocalSite.coconstantSheaf.{0} S.J S.D).map S.f) = S.f
end LocalSiteFullyFaithfulRecovery
section ModelSheafificationTriangleValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFMoShTrVaQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  J : GrothendieckTopology C
  [s : HasSheafify ((equivSmallModel.{0} C).inverse.inducedTopology J) D]
  P : Cᵒᵖ ⥤ D
abbrev JFMoShTrVaQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFMoShTrVaQData C
open Classical in
noncomputable abbrev JFMoShTrVaQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFMoShTrVaQInputOf C) : Prop := letI := S.d; letI := S.s; let A := smallSheafificationAdjunction.{0} S.J S.D; let F := smallSheafify.{0} S.J S.D; F.map (A.unit.app S.P) ≫ A.counit.app (F.obj S.P) = 𝟙 _
end ModelSheafificationTriangleValues
section DenseSubsiteSheafificationComparisonValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFDeSuShCpVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [h : F.IsDenseSubsite J K]
  [a : (F.sheafPushforwardContinuous E J K).IsEquivalence]
  [s : HasWeakSheafify J E]
  [u : HasWeakSheafify K E]
abbrev JFDeSuShCpVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFDeSuShCpVQData C
open Classical in
noncomputable abbrev JFDeSuShCpVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFDeSuShCpVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.h; letI := S.a; letI := S.s; letI := S.u; Functor.IsDenseSubsite.sheafEquivSheafificationCompatibility S.J S.K S.F S.E = (Functor.IsDenseSubsite.sheafifyOfIsEquivalenceCompIso S.J S.K S.F S.E).symm ≪≫ Functor.isoWhiskerRight ((Functor.IsDenseSubsite.sheafifyAdjunctionOfIsEquivalence S.J S.K S.F S.E).leftAdjointUniq (sheafificationAdjunction S.K S.E)) (Functor.IsDenseSubsite.sheafEquiv S.J S.K S.F S.E).inverse
end DenseSubsiteSheafificationComparisonValues
section CoverDenseInducedSheafEquivalenceValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFCoDeInShEqVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  K : GrothendieckTopology D
  F : C ⥤ D
  [a : F.IsLocallyFull K]
  [b : F.IsLocallyFaithful K]
  [q : F.IsCoverDense K]
  [l : ∀ X : Dᵒᵖ, HasLimitsOfShape (StructuredArrow X F.op) E]
abbrev JFCoDeInShEqVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFCoDeInShEqVQData C
open Classical in
noncomputable abbrev JFCoDeInShEqVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFCoDeInShEqVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.b; letI := S.q; letI := S.l; S.F.sheafInducedTopologyEquivOfIsCoverDense S.K S.E = Functor.IsDenseSubsite.sheafEquiv (S.F.inducedTopology S.K) S.K S.F S.E
end CoverDenseInducedSheafEquivalenceValues
section SheafPullbackComparisonAdjunctionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFShPuCpAdVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  K : GrothendieckTopology D
  F : C ⥤ D
  [a : F.IsContinuous J K]
  [q : ∀ P : Cᵒᵖ ⥤ E, F.op.HasLeftKanExtension P]
  [s : HasWeakSheafify K E]
abbrev JFShPuCpAdVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFShPuCpAdVQData C
open Classical in
noncomputable abbrev JFShPuCpAdVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFShPuCpAdVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.a; letI := S.q; letI := S.s; Functor.sheafPullbackConstruction.sheafPullbackIso S.F S.E S.J S.K = (S.F.sheafAdjunctionContinuous S.E S.J S.K).leftAdjointUniq (Functor.sheafPullbackConstruction.sheafAdjunctionContinuous S.F S.E S.J S.K)
end SheafPullbackComparisonAdjunctionValues
section FullyFaithfulSheafCompositionValues
open CategoryTheory CategoryTheory.Limits Opposite
structure JFFuFaShCoVQData (C : Type) [Leanify.Types.SmallCategory C] where
  D : Type
  [d : Leanify.Types.SmallCategory D]
  E : Type
  [e : Leanify.Types.SmallCategory E]
  J : GrothendieckTopology C
  F : D ⥤ E
  a : F.FullyFaithful
  [s : J.HasSheafCompose F]
  P : Sheaf J D
  Q : Sheaf J D
  f : P ⟶ Q
abbrev JFFuFaShCoVQInputOf (C : Type) [Leanify.Types.SmallCategory C] := JFFuFaShCoVQData C
open Classical in
noncomputable abbrev JFFuFaShCoVQLawOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFFuFaShCoVQInputOf C) : Prop := letI := S.d; letI := S.e; letI := S.s; (fullyFaithfulSheafCompose S.J S.a).preimage ((sheafCompose S.J S.F).map S.f) = S.f ∧ (fullyFaithfulSheafComposeCompSheafToPresheaf S.J S.a).preimage ((sheafCompose S.J S.F ⋙ sheafToPresheaf S.J S.E).map S.f) = S.f
end FullyFaithfulSheafCompositionValues
end Leanify.Types
