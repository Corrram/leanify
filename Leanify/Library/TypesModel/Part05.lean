import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section JBRingUniversalObjectsModels
open CategoryTheory CategoryTheory.Limits
/-- a map from the lifted integers to a commutative ring -/
abbrev JBInitialCommRingArrow : Type _ := Σ R : CommRingCat.{0}, (CommRingCat.of (ULift.{0} ℤ) ⟶ R)
noncomputable abbrev JBInitialCommRingArrowProperty (x : JBInitialCommRingArrow) : Prop := by
  rcases x with ⟨R,f⟩
  exact f = CommRingCat.isInitial.to R
/-- a map from a commutative ring to the trivial ring -/
abbrev JBTerminalCommRingArrow : Type _ := Σ R : CommRingCat.{0}, (R ⟶ CommRingCat.of PUnit.{1})
noncomputable abbrev JBTerminalCommRingArrowProperty (x : JBTerminalCommRingArrow) : Prop := by
  rcases x with ⟨R,f⟩
  exact f = CommRingCat.punitIsTerminal.from R
/-- a family of commutative rings and a tuple of their elements -/
abbrev JBRingProductConversion : Type _ := Σ I : Type, Σ R : I → Type, (∀ i, CommRing (R i)) × (∀ i, R i)
noncomputable abbrev JBRingProductConversionProperty (x : JBRingProductConversion) : Prop := by
  rcases x with ⟨I,R,r,x⟩
  exact let e := RingEquiv.piEquivPi R; e (e.symm x) = x
end JBRingUniversalObjectsModels
section JBOrdinaryMonoidFilteredDescentsModels
open CategoryTheory CategoryTheory.Limits
/-- a small filtered diagram of monoids with a cocone and an index -/
abbrev JBFilteredDescMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ MonCat.{0}, PLift (IsFiltered J) × Cocone F × J
noncomputable abbrev JBFilteredDescMonCatProperty (x : JBFilteredDescMonCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,t,i⟩
  exact (MonCat.FilteredColimits.colimitCocone F).ι.app i ≫ MonCat.FilteredColimits.colimitDesc F t = t.ι.app i
/-- a small filtered diagram of additive monoids with a cocone and an index -/
abbrev JBFilteredDescAddMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddMonCat.{0}, PLift (IsFiltered J) × Cocone F × J
noncomputable abbrev JBFilteredDescAddMonCatProperty (x : JBFilteredDescAddMonCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,t,i⟩
  exact (AddMonCat.FilteredColimits.colimitCocone F).ι.app i ≫ AddMonCat.FilteredColimits.colimitDesc F t = t.ι.app i
end JBOrdinaryMonoidFilteredDescentsModels
section JBCommutativeMonoidFilteredDescentsModels
open CategoryTheory CategoryTheory.Limits
/-- a small filtered diagram of commutative monoids with a cocone and an index -/
abbrev JBFilteredDescCommMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ CommMonCat.{0}, PLift (IsFiltered J) × Cocone F × J
noncomputable abbrev JBFilteredDescCommMonCatProperty (x : JBFilteredDescCommMonCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,t,i⟩
  exact (CommMonCat.FilteredColimits.colimitCocone F).ι.app i ≫ (CommMonCat.FilteredColimits.colimitCoconeIsColimit F).desc t = t.ι.app i
/-- a small filtered diagram of commutative additive monoids with a cocone and an index -/
abbrev JBFilteredDescAddCommMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddCommMonCat.{0}, PLift (IsFiltered J) × Cocone F × J
noncomputable abbrev JBFilteredDescAddCommMonCatProperty (x : JBFilteredDescAddCommMonCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,t,i⟩
  exact (AddCommMonCat.FilteredColimits.colimitCocone F).ι.app i ≫ (AddCommMonCat.FilteredColimits.colimitCoconeIsColimit F).desc t = t.ι.app i
end JBCommutativeMonoidFilteredDescentsModels
section JBMonCatCompatibleFamiliesModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of monoids -/
abbrev JBConstantSectionMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ MonCat.{0})
noncomputable abbrev JBConstantSectionMonCatProperty (x : JBConstantSectionMonCat) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (1 : ∀ i, F.obj i) ∈ MonCat.sectionsSubmonoid F
/-- a small diagram of monoids and an index -/
abbrev JBLimitProjectionMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ MonCat.{0}) × J
noncomputable abbrev JBLimitProjectionMonCatProperty (x : JBLimitProjectionMonCat) : Prop := by
  rcases x with ⟨J,j,F,i⟩
  exact (MonCat.limitπMonoidHom F i) 1 = 1
end JBMonCatCompatibleFamiliesModels
section JBAddMonCatCompatibleFamiliesModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of additive monoids -/
abbrev JBConstantSectionAddMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ AddMonCat.{0})
noncomputable abbrev JBConstantSectionAddMonCatProperty (x : JBConstantSectionAddMonCat) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (0 : ∀ i, F.obj i) ∈ AddMonCat.sectionsAddSubmonoid F
/-- a small diagram of additive monoids and an index -/
abbrev JBLimitProjectionAddMonCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ AddMonCat.{0}) × J
noncomputable abbrev JBLimitProjectionAddMonCatProperty (x : JBLimitProjectionAddMonCat) : Prop := by
  rcases x with ⟨J,j,F,i⟩
  exact (AddMonCat.limitπAddMonoidHom F i) 0 = 0
end JBAddMonCatCompatibleFamiliesModels
section JBSemiRingCatCompatibleFamiliesModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of semirings -/
abbrev JBConstantSectionSemiRingCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ SemiRingCat.{0})
noncomputable abbrev JBConstantSectionSemiRingCatProperty (x : JBConstantSectionSemiRingCat) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (1 : ∀ i, F.obj i) ∈ SemiRingCat.sectionsSubsemiring F
/-- a small diagram of semirings and an index -/
abbrev JBLimitProjectionSemiRingCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ SemiRingCat.{0}) × J
noncomputable abbrev JBLimitProjectionSemiRingCatProperty (x : JBLimitProjectionSemiRingCat) : Prop := by
  rcases x with ⟨J,j,F,i⟩
  exact (SemiRingCat.limitπRingHom F i) 1 = 1
end JBSemiRingCatCompatibleFamiliesModels
section JBSemiringQuotientDescentsModels
open CategoryTheory CategoryTheory.Limits SemiRingCat.FilteredColimits.colimitCoconeIsColimit
/-- a filtered diagram of semirings with a cocone and an element at one stage -/
abbrev JBSemiringdescAddMonoidHom : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ SemiRingCat.{0}, PLift (IsFiltered J) × Cocone F × (Σ i : J, F.obj i)
noncomputable abbrev JBSemiringdescAddMonoidHomProperty (x : JBSemiringdescAddMonoidHom) : Prop := by
  rcases x with ⟨J,j,F,⟨u⟩,s,i,x⟩
  exact descAddMonoidHom s (Quot.mk _ ⟨i,x⟩) = s.ι.app i x
/-- a filtered diagram of semirings with a cocone and an element at one stage -/
abbrev JBSemiringdescMonoidHom : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ SemiRingCat.{0}, PLift (IsFiltered J) × Cocone F × (Σ i : J, F.obj i)
noncomputable abbrev JBSemiringdescMonoidHomProperty (x : JBSemiringdescMonoidHom) : Prop := by
  rcases x with ⟨J,j,F,⟨u⟩,s,i,x⟩
  exact descMonoidHom s (Quot.mk _ ⟨i,x⟩) = s.ι.app i x
end JBSemiringQuotientDescentsModels
section JBBaseChangeProductConesModels
open CategoryTheory CategoryTheory.Limits
/-- a commutative base ring and a commutative algebra over it -/
abbrev JBTensorPushoutUnder : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S
noncomputable abbrev JBTensorPushoutUnderProperty (x : JBTensorPushoutUnder) : Prop := by
  rcases x with ⟨R,S,u⟩
  exact let e := CommRingCat.tensorProdIsoPushout R S; e.hom ≫ e.inv = 𝟙 _
/-- a family of algebras over a commutative ring and a chosen index -/
abbrev JBProductConeUnder : Type _ := Σ R : CommRingCat.{0}, Σ I : Type, (I → Under R) × I
noncomputable abbrev JBProductConeUnderProperty (x : JBProductConeUnder) : Prop := by
  rcases x with ⟨R,I,P,i⟩
  exact let c := CommRingCat.Under.piFan P; (CommRingCat.Under.piFanIsLimit P).lift c ≫ c.π.app ⟨i⟩ = c.π.app ⟨i⟩
/-- a commutative base ring and a commutative algebra over it with a finite family of base algebras -/
abbrev JBTensorProductFanUnder : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ u : Algebra R S, letI := u; Σ n : ℕ, (Fin n → Under R)
noncomputable abbrev JBTensorProductFanUnderProperty (x : JBTensorProductFanUnder) : Prop := by
  rcases x with ⟨R,S,u,n,P⟩
  exact let e : CommRingCat.Under.tensorProductFan S P ≅ CommRingCat.Under.tensorProductFan' S P := CommRingCat.Under.tensorProductFanIso (S := S) P; e.hom ≫ e.inv = 𝟙 _
end JBBaseChangeProductConesModels
section JBBaseChangeEqualizerConesModels
open CategoryTheory CategoryTheory.Limits
/-- a flat extension of commutative rings and two parallel arrows of base algebras -/
abbrev JBFlatEqualizerIso : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ u : Algebra R S, letI := u; Σ A : Under R, Σ B : Under R, PLift (Module.Flat R S) × (A ⟶ B) × (A ⟶ B)
noncomputable abbrev JBFlatEqualizerIsoProperty (x : JBFlatEqualizerIso) : Prop := by
  rcases x with ⟨R,S,u,A,B,⟨w⟩,f,g⟩
  exact let e := CommRingCat.Under.equalizerForkTensorProdIso (S := S) f g; e.hom ≫ e.inv = 𝟙 _
/-- an extension of commutative rings and two parallel arrows of base algebras -/
abbrev JBTensorEqualizerCone : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ u : Algebra R S, letI := u; Σ A : Under R, Σ B : Under R, (A ⟶ B) × (A ⟶ B)
noncomputable abbrev JBTensorEqualizerConeProperty (x : JBTensorEqualizerCone) : Prop := by
  rcases x with ⟨R,S,u,A,B,f,g⟩
  exact let e := CommRingCat.Under.tensorProdEqualizer (S := S) f g; e.ι ≫ (CommRingCat.tensorProd R S).map f = e.ι ≫ (CommRingCat.tensorProd R S).map g
/-- a pair of parallel commutative algebra homomorphisms -/
abbrev JBAlgebraEqualizerFork : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : CommAlgCat.{0} R, Σ B : CommAlgCat.{0} R, (A →ₐ[R] B) × (A →ₐ[R] B)
noncomputable abbrev JBAlgebraEqualizerForkProperty (x : JBAlgebraEqualizerFork) : Prop := by
  rcases x with ⟨R,r,A,B,f,g⟩
  exact let c := CommRingCat.Under.equalizerFork' (R := CommRingCat.of R) f g; (CommRingCat.Under.equalizerFork'IsLimit (R := CommRingCat.of R) f g).lift c ≫ c.ι = c.ι
end JBBaseChangeEqualizerConesModels
section JBRingDiagramAdditiveLimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of rings -/
abbrev JBRingDiagramSection : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ RingCat.{0})
noncomputable abbrev JBRingDiagramSectionProperty (x : JBRingDiagramSection) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (1 : ∀ i, F.obj i) ∈ RingCat.sectionsSubring F
/-- a small diagram of rings with a cone over its underlying additive diagram and a chosen index -/
abbrev JBRingAdditiveLimit : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ RingCat.{0}, Cone (F ⋙ forget₂ RingCat AddCommGrpCat) × J
noncomputable abbrev JBRingAdditiveLimitProperty (x : JBRingAdditiveLimit) : Prop := by
  rcases x with ⟨J,j,F,s,i⟩
  exact (RingCat.forget₂AddCommGroupPreservesLimitsAux F).lift s ≫ ((forget₂ RingCat AddCommGrpCat).mapCone (RingCat.limitCone F)).π.app i = s.π.app i
end JBRingDiagramAdditiveLimitsModels
section JBFreeAdditiveMonoidAdjunctionModels
open CategoryTheory CategoryTheory.Limits
/-- a map of types from a set to the carrier of an additive monoid -/
abbrev JBAddMonFreeAdjunctionElement : Type _ := Σ X : Type, Σ Y : AddMonCat.{0}, (X ⟶ (forget AddMonCat).obj Y)
noncomputable abbrev JBAddMonFreeAdjunctionElementProperty (x : JBAddMonFreeAdjunctionElement) : Prop := by
  rcases x with ⟨X,Y,x⟩
  exact let e := AddMonCat.adj.homEquiv X Y; e (e.symm x) = x
end JBFreeAdditiveMonoidAdjunctionModels
section JBGroupIsomorphismConversionsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of groups and a source element -/
abbrev JBGroupIsoConversion : Type _ := Σ X : GrpCat.{0}, Σ Y : GrpCat.{0}, (X ≅ Y) × X
noncomputable abbrev JBGroupIsoConversionProperty (x : JBGroupIsoConversion) : Prop := by
  rcases x with ⟨X,Y,e,x⟩
  exact let e := e.groupIsoToMulEquiv; e.symm (e x) = x
/-- two commutative groups -/
abbrev JBGroupIsoEquiv0 : Type _ := CommGrpCat.{0} × CommGrpCat.{0}
noncomputable abbrev JBGroupIsoEquiv0Property (x : JBGroupIsoEquiv0) : Prop := by
  rcases x with ⟨X,Y⟩
  exact let e := mulEquivIsoCommGroupIso (X := X) (Y := Y); e.hom ≫ e.inv = 𝟙 _
/-- two commutative additive groups -/
abbrev JBGroupIsoEquiv1 : Type _ := AddCommGrpCat.{0} × AddCommGrpCat.{0}
noncomputable abbrev JBGroupIsoEquiv1Property (x : JBGroupIsoEquiv1) : Prop := by
  rcases x with ⟨X,Y⟩
  exact let e := addEquivIsoAddCommGroupIso (X := X) (Y := Y); e.hom ≫ e.inv = 𝟙 _
end JBGroupIsomorphismConversionsModels
section JBTypeAutomorphismPermutationsModels
open CategoryTheory CategoryTheory.Limits
/-- a type -/
abbrev JBTypeAutPermIso : Type _ := Type
noncomputable abbrev JBTypeAutPermIsoProperty (x : JBTypeAutPermIso) : Prop := by
  let X := x
  exact let e := CategoryTheory.Aut.isoPerm (α := X); e.hom ≫ e.inv = 𝟙 _
/-- a type and a permutation -/
abbrev JBTypeAutPermEquiv : Type _ := Σ X : Type, Equiv.Perm X
noncomputable abbrev JBTypeAutPermEquivProperty (x : JBTypeAutPermEquiv) : Prop := by
  rcases x with ⟨X,x⟩
  exact let e := CategoryTheory.Aut.mulEquivPerm (α := X); e (e.symm x) = x
end JBTypeAutomorphismPermutationsModels
section JBAbelianGroupKernelConesModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of abelian groups -/
abbrev JBGroupKernelCone : Type _ := Σ G : AddCommGrpCat.{0}, Σ H : AddCommGrpCat.{0}, (G ⟶ H)
noncomputable abbrev JBGroupKernelConeProperty (x : JBGroupKernelCone) : Prop := by
  rcases x with ⟨G,H,f⟩
  exact (AddCommGrpCat.kernelCone f).ι ≫ f = 0
/-- a morphism of abelian groups -/
abbrev JBGroupCokernelCocone : Type _ := Σ G : AddCommGrpCat.{0}, Σ H : AddCommGrpCat.{0}, (G ⟶ H)
noncomputable abbrev JBGroupCokernelCoconeProperty (x : JBGroupCokernelCocone) : Prop := by
  rcases x with ⟨G,H,f⟩
  exact f ≫ (AddCommGrpCat.cokernelCocone f).π = 0
/-- a morphism of abelian groups -/
abbrev JBGroupRangeRestriction : Type _ := Σ G : AddCommGrpCat.{0}, Σ H : AddCommGrpCat.{0}, (G ⟶ H)
noncomputable abbrev JBGroupRangeRestrictionProperty (x : JBGroupRangeRestriction) : Prop := by
  rcases x with ⟨G,H,f⟩
  exact AddCommGrpCat.factorThruImage f ≫ AddCommGrpCat.image.ι f = f
end JBAbelianGroupKernelConesModels
section JBAbelianGroupKernelComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of abelian groups -/
abbrev JBGroupComparisonkernelIsoKer : Type _ := Σ G : AddCommGrpCat.{0}, Σ H : AddCommGrpCat.{0}, (G ⟶ H)
noncomputable abbrev JBGroupComparisonkernelIsoKerProperty (x : JBGroupComparisonkernelIsoKer) : Prop := by
  rcases x with ⟨G,H,f⟩
  exact let e := AddCommGrpCat.kernelIsoKer f; e.hom ≫ e.inv = 𝟙 _
/-- a morphism of abelian groups -/
abbrev JBGroupComparisonimageIsoRange : Type _ := Σ G : AddCommGrpCat.{0}, Σ H : AddCommGrpCat.{0}, (G ⟶ H)
noncomputable abbrev JBGroupComparisonimageIsoRangeProperty (x : JBGroupComparisonimageIsoRange) : Prop := by
  rcases x with ⟨G,H,f⟩
  exact let e := AddCommGrpCat.imageIsoRange f; e.hom ≫ e.inv = 𝟙 _
/-- a morphism of abelian groups -/
abbrev JBGroupComparisoncokernelIsoQuotient : Type _ := Σ G : AddCommGrpCat.{0}, Σ H : AddCommGrpCat.{0}, (G ⟶ H)
noncomputable abbrev JBGroupComparisoncokernelIsoQuotientProperty (x : JBGroupComparisoncokernelIsoQuotient) : Prop := by
  rcases x with ⟨G,H,f⟩
  exact let e := AddCommGrpCat.cokernelIsoQuotient f; e.hom ≫ e.inv = 𝟙 _
end JBAbelianGroupKernelComparisonsModels
section JBGroupColimitQuotientLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of abelian groups with decidable equality of indices and an element of the direct sum quotient -/
abbrev JBGroupQuotientLift : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ e : DecidableEq J, letI := e; Σ F : J ⥤ AddCommGrpCat.{0}, AddCommGrpCat.Colimits.Quot F
noncomputable abbrev JBGroupQuotientLiftProperty (x : JBGroupQuotientLift) : Prop := by
  rcases x with ⟨J,j,e,F,x⟩
  exact AddCommGrpCat.Colimits.quotUliftToQuot.{0} F (AddCommGrpCat.Colimits.quotToQuotUlift.{0} F x) = x
/-- a small diagram of abelian groups with decidable equality of indices and a quotient element -/
abbrev JBGroupQuotientLiftEquiv : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ e : DecidableEq J, letI := e; Σ F : J ⥤ AddCommGrpCat.{0}, AddCommGrpCat.Colimits.Quot F
noncomputable abbrev JBGroupQuotientLiftEquivProperty (x : JBGroupQuotientLiftEquiv) : Prop := by
  rcases x with ⟨J,j,e,F,x⟩
  exact let e := AddCommGrpCat.Colimits.quotQuotUliftAddEquiv.{0} F; e.symm (e x) = x
end JBGroupColimitQuotientLiftsModels
section JBGroupColimitRelationsModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of abelian groups with decidable equality of indices, an arrow and a source element -/
abbrev JBGroupColimitRelation : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ e : DecidableEq J, letI := e; Σ F : J ⥤ AddCommGrpCat.{0}, Σ i : J, Σ k : J, (i ⟶ k) × F.obj i
noncomputable abbrev JBGroupColimitRelationProperty (x : JBGroupColimitRelation) : Prop := by
  rcases x with ⟨J,j,e,F,i,k,f,x⟩
  exact DFinsupp.single k (F.map f x) - DFinsupp.single i x ∈ AddCommGrpCat.Colimits.Relations F
/-- a small diagram of abelian groups with decidable equality of indices, a cocone inducing a bijective descent, another cocone and an index -/
abbrev JBGroupColimitDescent : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ e : DecidableEq J, letI := e; Σ F : J ⥤ AddCommGrpCat.{0}, Σ s : Cocone F, PLift (Function.Bijective (AddCommGrpCat.Colimits.Quot.desc F s)) × Cocone F × J
noncomputable abbrev JBGroupColimitDescentProperty (x : JBGroupColimitDescent) : Prop := by
  rcases x with ⟨J,j,e,F,s,⟨h⟩,q,i⟩
  exact s.ι.app i ≫ (AddCommGrpCat.Colimits.isColimit_of_bijective_desc F s h).desc q = q.ι.app i
end JBGroupColimitRelationsModels
section JBGrpCatSectionProjectionsModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of groups -/
abbrev JBGroupSectionGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ GrpCat.{0})
noncomputable abbrev JBGroupSectionGrpCatProperty (x : JBGroupSectionGrpCat) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (1 : ∀ i, F.obj i) ∈ GrpCat.sectionsSubgroup F
/-- a small diagram of groups and an index -/
abbrev JBGroupSectionProjectionGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ GrpCat.{0}) × J
noncomputable abbrev JBGroupSectionProjectionGrpCatProperty (x : JBGroupSectionProjectionGrpCat) : Prop := by
  rcases x with ⟨J,j,F,k⟩
  exact (GrpCat.sectionsπMonoidHom F k) 1 = 1
end JBGrpCatSectionProjectionsModels
section JBAddGrpCatSectionProjectionsModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of additive groups -/
abbrev JBGroupSectionAddGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ AddGrpCat.{0})
noncomputable abbrev JBGroupSectionAddGrpCatProperty (x : JBGroupSectionAddGrpCat) : Prop := by
  rcases x with ⟨J,j,F⟩
  exact (0 : ∀ i, F.obj i) ∈ AddGrpCat.sectionsAddSubgroup F
/-- a small diagram of additive groups and an index -/
abbrev JBGroupSectionProjectionAddGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ AddGrpCat.{0}) × J
noncomputable abbrev JBGroupSectionProjectionAddGrpCatProperty (x : JBGroupSectionProjectionAddGrpCat) : Prop := by
  rcases x with ⟨J,j,F,k⟩
  exact (AddGrpCat.sectionsπAddMonoidHom F k) 0 = 0
end JBAddGrpCatSectionProjectionsModels
section JBGrpCatFilteredRepresentativesModels
open CategoryTheory CategoryTheory.Limits
/-- a small filtered diagram of groups with a cocone and an index -/
abbrev JBGroupDescGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ GrpCat.{0}, PLift (IsFiltered J) × Cocone F × J
noncomputable abbrev JBGroupDescGrpCatProperty (x : JBGroupDescGrpCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,s,k⟩
  exact (GrpCat.FilteredColimits.colimitCocone F).ι.app k ≫ (GrpCat.FilteredColimits.colimitCoconeIsColimit F).desc s = s.ι.app k
/-- a small filtered diagram of groups and two related representatives -/
abbrev JBGroupInvGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ GrpCat.{0}, PLift (IsFiltered J) × (Σ u : Σ j, F.obj j, Σ v : Σ j, F.obj j, PLift (Types.FilteredColimit.Rel (F ⋙ forget GrpCat) u v))
noncomputable abbrev JBGroupInvGrpCatProperty (x : JBGroupInvGrpCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,u,v,⟨p⟩⟩
  exact GrpCat.FilteredColimits.colimitInvAux F u = GrpCat.FilteredColimits.colimitInvAux F v
end JBGrpCatFilteredRepresentativesModels
section JBAddGrpCatFilteredRepresentativesModels
open CategoryTheory CategoryTheory.Limits
/-- a small filtered diagram of additive groups with a cocone and an index -/
abbrev JBGroupDescAddGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddGrpCat.{0}, PLift (IsFiltered J) × Cocone F × J
noncomputable abbrev JBGroupDescAddGrpCatProperty (x : JBGroupDescAddGrpCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,s,k⟩
  exact (AddGrpCat.FilteredColimits.colimitCocone F).ι.app k ≫ (AddGrpCat.FilteredColimits.colimitCoconeIsColimit F).desc s = s.ι.app k
/-- a small filtered diagram of additive groups and two related representatives -/
abbrev JBGroupInvAddGrpCat : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddGrpCat.{0}, PLift (IsFiltered J) × (Σ u : Σ j, F.obj j, Σ v : Σ j, F.obj j, PLift (Types.FilteredColimit.Rel (F ⋙ forget AddGrpCat) u v))
noncomputable abbrev JBGroupInvAddGrpCatProperty (x : JBGroupInvAddGrpCat) : Prop := by
  rcases x with ⟨J,j,F,⟨h⟩,u,v,⟨p⟩⟩
  exact AddGrpCat.FilteredColimits.colimitNegAux F u = AddGrpCat.FilteredColimits.colimitNegAux F v
end JBAddGrpCatFilteredRepresentativesModels
section JBLeftExactGroupReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a small preadditive category with finite biproducts and a left exact functor into abelian groups -/
abbrev JBAbLeftExactForgetUnit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; PLift (HasFiniteBiproducts C) × (C ⥤ₗ AddCommGrpCat.{0})
noncomputable abbrev JBAbLeftExactForgetUnitProperty (x : JBAbLeftExactForgetUnit) : Prop := by
  rcases x with ⟨C,c,a,⟨b⟩,F⟩
  exact let e := (AddCommGrpCat.leftExactFunctorForgetEquivalence C).unitIso.app F; e.hom ≫ e.inv = 𝟙 _
/-- a small preadditive category with finite biproducts and a left exact functor into abelian groups with a chosen source object -/
abbrev JBAbLeftExactObjectUnit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; PLift (HasFiniteBiproducts C) × (Σ F : C ⥤ AddCommGrpCat.{0}, PLift (PreservesFiniteLimits F) × C)
noncomputable abbrev JBAbLeftExactObjectUnitProperty (x : JBAbLeftExactObjectUnit) : Prop := by
  rcases x with ⟨C,c,a,⟨b⟩,F,⟨v⟩,X⟩
  exact let e := AddCommGrpCat.leftExactFunctorForgetEquivalence.unitIsoAux F X; e.hom ≫ e.inv = 𝟙 _
end JBLeftExactGroupReconstructionsModels
section JBLeftExactGroupLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a small preadditive category with finite biproducts and a left exact functor into types -/
abbrev JBLeftExactGroupinverse : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; PLift (HasFiniteBiproducts C) × (C ⥤ₗ Type)
noncomputable abbrev JBLeftExactGroupinverseProperty (x : JBLeftExactGroupinverse) : Prop := by
  rcases x with ⟨C,c,a,⟨b⟩,F⟩
  exact (AddCommGrpCat.leftExactFunctorForgetEquivalence.inverse (C := C)).map (𝟙 F) = 𝟙 _
/-- a small preadditive category with finite biproducts and a left exact functor into types -/
abbrev JBLeftExactGroupinverseAux : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; PLift (HasFiniteBiproducts C) × (C ⥤ₗ Type)
noncomputable abbrev JBLeftExactGroupinverseAuxProperty (x : JBLeftExactGroupinverseAux) : Prop := by
  rcases x with ⟨C,c,a,⟨b⟩,F⟩
  exact (AddCommGrpCat.leftExactFunctorForgetEquivalence.inverseAux (C := C)).map (𝟙 F) = 𝟙 _
end JBLeftExactGroupLiftsModels
section JBAbelianGroupKernelOverModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of abelian groups -/
abbrev JBAbelianKernelOver : Type _ := Σ G : AddCommGrpCat.{0}, Σ H : AddCommGrpCat.{0}, (G ⟶ H)
noncomputable abbrev JBAbelianKernelOverProperty (x : JBAbelianKernelOver) : Prop := by
  rcases x with ⟨G,H,f⟩
  exact let e := AddCommGrpCat.kernelIsoKerOver f; e.hom ≫ e.inv = 𝟙 _
/-- an abelian group -/
abbrev JBFiniteAbGroupCarrier : Type _ := AddCommGrpCat.{0}
noncomputable abbrev JBFiniteAbGroupCarrierProperty (x : JBFiniteAbGroupCarrier) : Prop := by
  let G := x
  exact AddCommGrpCat.isFinite G ↔ Finite G
end JBAbelianGroupKernelOverModels
section JBCommutativeGroupUnderlyingConesModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of commutative groups with a cone on the underlying monoids and an index -/
abbrev JBCommMonLimitComparison : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ CommGrpCat.{0}, Cone (F ⋙ forget₂ CommGrpCat CommMonCat) × J
noncomputable abbrev JBCommMonLimitComparisonProperty (x : JBCommMonLimitComparison) : Prop := by
  rcases x with ⟨J,j,F,s,k⟩
  exact (CommGrpCat.forget₂CommMon_preservesLimitsAux F).lift s ≫ ((forget₂ CommGrpCat CommMonCat).mapCone (CommGrpCat.limitCone F)).π.app k = s.π.app k
/-- a small diagram of commutative additive groups with a cone on the underlying monoids and an index -/
abbrev JBAddCommMonLimitComparison : Type _ := Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ AddCommGrpCat.{0}, Cone (F ⋙ forget₂ AddCommGrpCat AddCommMonCat) × J
noncomputable abbrev JBAddCommMonLimitComparisonProperty (x : JBAddCommMonLimitComparison) : Prop := by
  rcases x with ⟨J,j,F,s,k⟩
  exact (AddCommGrpCat.forget₂AddCommMon_preservesLimitsAux F).lift s ≫ ((forget₂ AddCommGrpCat AddCommMonCat).mapCone (AddCommGrpCat.limitCone F)).π.app k = s.π.app k
end JBCommutativeGroupUnderlyingConesModels
section JBConcreteModuleFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of modules over a ring -/
abbrev JBConcreteModuleMono : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, (M ⟶ N)
noncomputable abbrev JBConcreteModuleMonoProperty (x : JBConcreteModuleMono) : Prop := by
  rcases x with ⟨R,r,M,N,f⟩
  exact let a := ModuleCat.monoFactorisation f; a.e ≫ a.m = f
/-- a morphism of modules over a ring together with a factorization through a monomorphism -/
abbrev JBConcreteModuleImage : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ f : M ⟶ N, MonoFactorisation f
noncomputable abbrev JBConcreteModuleImageProperty (x : JBConcreteModuleImage) : Prop := by
  rcases x with ⟨R,r,M,N,f,s⟩
  exact (ModuleCat.isImage f).lift s ≫ s.m = (ModuleCat.monoFactorisation f).m
/-- a morphism of modules over a ring -/
abbrev JBConcreteModuleKernel : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, (M ⟶ N)
noncomputable abbrev JBConcreteModuleKernelProperty (x : JBConcreteModuleKernel) : Prop := by
  rcases x with ⟨R,r,M,N,f⟩
  exact ModuleCat.toKernelSubobject (f := f) 0 = 0
end JBConcreteModuleFactorizationsModels
section JBConcreteModuleKernelLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of modules over a ring with a kernel fork -/
abbrev JBConcreteModuleLift0 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ f : M ⟶ N, KernelFork f
noncomputable abbrev JBConcreteModuleLift0Property (x : JBConcreteModuleLift0) : Prop := by
  rcases x with ⟨R,r,M,N,f,s⟩
  exact (ModuleCat.kernelIsLimit f).lift s ≫ (ModuleCat.kernelCone f).ι = s.ι
/-- a morphism of modules over a ring with a cokernel cofork -/
abbrev JBConcreteModuleLift1 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ f : M ⟶ N, CokernelCofork f
noncomputable abbrev JBConcreteModuleLift1Property (x : JBConcreteModuleLift1) : Prop := by
  rcases x with ⟨R,r,M,N,f,s⟩
  exact (ModuleCat.cokernelCocone f).π ≫ (ModuleCat.cokernelIsColimit f).desc s = s.π
end JBConcreteModuleKernelLiftsModels
section JBModuleSequenceBasisCoordinatesModels
open CategoryTheory CategoryTheory.Limits
/-- a short exact sequence of modules with bases of its outer terms and a vector in its middle term -/
abbrev JBModuleShortExactCoordinates : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ S : ShortComplex (ModuleCat.{0} R), Σ I : Type, Σ J : Type, PLift S.ShortExact × Module.Basis I R S.X₁ × Module.Basis J R S.X₃ × S.X₂
noncomputable abbrev JBModuleShortExactCoordinatesProperty (x : JBModuleShortExactCoordinates) : Prop := by
  rcases x with ⟨R,r,S,I,J,⟨h⟩,b,c,x⟩
  exact let e := (ModuleCat.Basis.ofShortExact h b c).repr; e.symm (e x) = x
/-- a ring and an element -/
abbrev JBModuleForgetfulScalar : Type _ := Σ R : Type, Σ r : Ring R, letI := r; R
noncomputable abbrev JBModuleForgetfulScalarProperty (x : JBModuleForgetfulScalar) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact let e := ringEquivEndForget₂ R; e.symm (e x) = x
end JBModuleSequenceBasisCoordinatesModels
section JBFreeLinearCategoryExtensionsModels
open CategoryTheory CategoryTheory.Limits
/-- a commutative ring, a small linear category over it and an endofunctor -/
abbrev JBFreeCategoryRestriction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ v : Linear R C, letI := v; (C ⥤ C)
noncomputable abbrev JBFreeCategoryRestrictionProperty (x : JBFreeCategoryRestriction) : Prop := by
  rcases x with ⟨R,r,C,c,a,v,F⟩
  exact let e := CategoryTheory.Free.embeddingLiftIso R F; e.hom ≫ e.inv = 𝟙 _
/-- a commutative ring, a small linear category over it and an endofunctor with a linear extension along the free embedding -/
abbrev JBFreeCategoryUniqueness : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ v : Linear R C, letI := v; Σ F : C ⥤ C, Σ L : CategoryTheory.Free R C ⥤ C, PLift L.Additive × PLift (L.Linear R) × (CategoryTheory.Free.embedding R C ⋙ L ≅ F)
noncomputable abbrev JBFreeCategoryUniquenessProperty (x : JBFreeCategoryUniqueness) : Prop := by
  rcases x with ⟨R,r,C,c,a,v,F,L,⟨b⟩,⟨u⟩,e⟩
  exact let e := CategoryTheory.Free.liftUnique R F L e; e.hom ≫ e.inv = 𝟙 _
end JBFreeLinearCategoryExtensionsModels
section JBModuleUniversalPresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of modules over a ring and a chosen index -/
abbrev JBModuleLimitLinear : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ J : Type, Σ j : SmallCategory J, letI := j; (J ⥤ ModuleCat.{0} R) × J
noncomputable abbrev JBModuleLimitLinearProperty (x : JBModuleLimitLinear) : Prop := by
  rcases x with ⟨R,r,J,j,F,i⟩
  exact (ModuleCat.limitπLinearMap F i) 0 = 0
/-- a module over a ring -/
abbrev JBModuleProjectiveResolution : Type _ := Σ R : Type, Σ r : Ring R, letI := r; ModuleCat.{0} R
noncomputable abbrev JBModuleProjectiveResolutionProperty (x : JBModuleProjectiveResolution) : Prop := by
  rcases x with ⟨R,r,M⟩
  exact Epi ((ModuleCat.projectiveResolution R).π.app M)
end JBModuleUniversalPresentationsModels
section JBModulePresheafSectionsModels
open CategoryTheory CategoryTheory.Limits
/-- a presheaf of modules over a presheaf of rings on a small category with a compatible family and an index -/
abbrev JBModuleSectionAssembly : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ s : ∀ X, M.obj X, PLift (∀ ⦃X Y : Cᵒᵖ⦄ (f : X ⟶ Y), M.map f (s X) = s Y) × Cᵒᵖ
noncomputable abbrev JBModuleSectionAssemblyProperty (x : JBModuleSectionAssembly) : Prop := by
  rcases x with ⟨C,c,R,M,s,⟨h⟩,i⟩
  exact (PresheafOfModules.sectionsMk (M := M) s h).val i = s i
/-- a presheaf of modules over a presheaf of rings on a small category with a local element -/
abbrev JBModuleFreeYonedaEvaluation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ X : C, M.obj (Opposite.op X)
noncomputable abbrev JBModuleFreeYonedaEvaluationProperty (x : JBModuleFreeYonedaEvaluation) : Prop := by
  rcases x with ⟨C,c,R,M,X,x⟩
  exact let e := PresheafOfModules.freeYonedaEquiv (M := M) (X := X); e (e.symm x) = x
end JBModulePresheafSectionsModels
section JBFreeYonedaModulePresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- a presheaf of rings on a small category and an object -/
abbrev JBModuleFreeYonedaObject : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ _R : Cᵒᵖ ⥤ RingCat.{0}, C
noncomputable abbrev JBModuleFreeYonedaObjectProperty (x : JBModuleFreeYonedaObject) : Prop := by
  rcases x with ⟨C,c,R,X⟩
  exact PresheafOfModules.freeYoneda R ((PresheafOfModules.free R).obj (yoneda.obj X))
/-- a presheaf of modules over a presheaf of rings on a small category -/
abbrev JBFreeYonedaCokernel : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, PresheafOfModules.{0} R
noncomputable abbrev JBFreeYonedaCokernelProperty (x : JBFreeYonedaCokernel) : Prop := by
  rcases x with ⟨C,c,R,M⟩
  exact let s := M.freeYonedaCoproductsCokernelCofork; s.π ≫ M.isColimitFreeYonedaCoproductsCokernelCofork.desc s = s.π
end JBFreeYonedaModulePresentationsModels
section JBEvaluatedModuleConesModels
open CategoryTheory CategoryTheory.Limits
/-- a small diagram of module presheaves with a pointwise limit, another cone and an index -/
abbrev JBEvaluateModuleLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ PresheafOfModules.{0} R, Σ s : Cone F, (∀ X : Cᵒᵖ, IsLimit ((PresheafOfModules.evaluation R X).mapCone s)) × Cone F × J
noncomputable abbrev JBEvaluateModuleLimitProperty (x : JBEvaluateModuleLimit) : Prop := by
  rcases x with ⟨C,c,R,J,j,F,s,h,q,k⟩
  exact (PresheafOfModules.evaluationJointlyReflectsLimits F s h).lift q ≫ s.π.app k = q.π.app k
/-- a small diagram of module presheaves with a pointwise colimit, another cocone and an index -/
abbrev JBEvaluateModuleColimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ J : Type, Σ j : SmallCategory J, letI := j; Σ F : J ⥤ PresheafOfModules.{0} R, Σ s : Cocone F, (∀ X : Cᵒᵖ, IsColimit ((PresheafOfModules.evaluation R X).mapCocone s)) × Cocone F × J
noncomputable abbrev JBEvaluateModuleColimitProperty (x : JBEvaluateModuleColimit) : Prop := by
  rcases x with ⟨C,c,R,J,j,F,s,h,q,k⟩
  exact s.ι.app k ≫ (PresheafOfModules.evaluationJointlyReflectsColimits F s h).desc q = q.ι.app k
end JBEvaluatedModuleConesModels
section JBModulePresheafPushforwardsModels
open CategoryTheory CategoryTheory.Limits
/-- two presheaves of rings on a small category, an endofunctor and a ring map to the precomposition -/
abbrev JBModulePushforwardUnderlying : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ S : Cᵒᵖ ⥤ RingCat.{0}, Σ F : C ⥤ C, (S ⟶ F.op ⋙ R)
noncomputable abbrev JBModulePushforwardUnderlyingProperty (x : JBModulePushforwardUnderlying) : Prop := by
  rcases x with ⟨C,c,R,S,F,f⟩
  exact let e := PresheafOfModules.pushforwardCompToPresheaf.{0} f; e.hom ≫ e.inv = 𝟙 _
/-- a presheaf of rings on a small category and an endofunctor -/
abbrev JBModulePushforwardUnderlyingZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ _R : Cᵒᵖ ⥤ RingCat.{0}, (C ⥤ C)
noncomputable abbrev JBModulePushforwardUnderlyingZeroProperty (x : JBModulePushforwardUnderlyingZero) : Prop := by
  rcases x with ⟨C,c,R,F⟩
  exact let e := PresheafOfModules.pushforward₀CompToPresheaf.{0} F R; e.hom ≫ e.inv = 𝟙 _
/-- a morphism of presheaves of rings on a small category -/
abbrev JBModuleRestrictUnderlying : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ S : Cᵒᵖ ⥤ RingCat.{0}, (S ⟶ R)
noncomputable abbrev JBModuleRestrictUnderlyingProperty (x : JBModuleRestrictUnderlying) : Prop := by
  rcases x with ⟨C,c,R,S,f⟩
  exact let e := PresheafOfModules.restrictScalarsCompToPresheaf.{0} f; e.hom ≫ e.inv = 𝟙 _
end JBModulePresheafPushforwardsModels
section JBFreeModulePullbackExistenceModels
open CategoryTheory CategoryTheory.Limits
/-- two presheaves of rings on a small category, an endofunctor and a ring map to the precomposition with a chosen object -/
abbrev JBFreeModulePullback : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ S : Cᵒᵖ ⥤ RingCat.{0}, Σ F : C ⥤ C, (S ⟶ F.op ⋙ R) × C
noncomputable abbrev JBFreeModulePullbackProperty (x : JBFreeModulePullback) : Prop := by
  rcases x with ⟨C,c,R,S,F,f,X⟩
  exact PresheafOfModules.pullbackObjIsDefined f ((PresheafOfModules.free S).obj (yoneda.obj X))
/-- two presheaves of rings on a small category, an endofunctor and a ring map to the precomposition together with a morphism from the free module over an image object -/
abbrev JBFreeModuleCorepresentable : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ S : Cᵒᵖ ⥤ RingCat.{0}, Σ F : C ⥤ C, (S ⟶ F.op ⋙ R) × (Σ X : C, Σ M : PresheafOfModules.{0} R, ((PresheafOfModules.free R).obj (yoneda.obj (F.obj X)) ⟶ M))
noncomputable abbrev JBFreeModuleCorepresentableProperty (x : JBFreeModuleCorepresentable) : Prop := by
  rcases x with ⟨C,c,R,S,F,f,X,M,x⟩
  exact let e := (PresheafOfModules.pushforwardCompCoyonedaFreeYonedaCorepresentableBy f X).homEquiv (Y := M); e.symm (e x) = x
end JBFreeModulePullbackExistenceModels
section JBModuleSheafForgetfulComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site and a morphism of sheaves of modules -/
abbrev JBModuleSheafForgetfulLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, Σ N : SheafOfModules.{0} R, (M ⟶ N)
noncomputable abbrev JBModuleSheafForgetfulLiftProperty (x : JBModuleSheafForgetfulLift) : Prop := by
  rcases x with ⟨C,c,J,R,M,N,f⟩
  exact (SheafOfModules.fullyFaithfulForget R).preimage ((SheafOfModules.forget R).map f) = f
/-- a sheaf of rings on a small site with an isomorphism of initial objects of the opposite category -/
abbrev JBModuleInitialSiteChange : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ _R : Sheaf J RingCat.{0}, Σ X : Cᵒᵖ, Σ Y : Cᵒᵖ, IsInitial X × IsInitial Y × (X ≅ Y)
noncomputable abbrev JBModuleInitialSiteChangeProperty (x : JBModuleInitialSiteChange) : Prop := by
  rcases x with ⟨C,c,J,R,X,Y,h,k,e⟩
  exact let e := SheafOfModules.forgetToSheafModuleCatOfIso.{0,0,0,0} R X Y h k e; e.hom ≫ e.inv = 𝟙 _
/-- a sheaf of rings on a small site -/
abbrev JBModuleUnderlyingSheaf : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Sheaf J RingCat.{0}
noncomputable abbrev JBModuleUnderlyingSheafProperty (x : JBModuleUnderlyingSheaf) : Prop := by
  rcases x with ⟨C,c,J,R⟩
  exact let e := SheafOfModules.toSheafCompSheafToPresheafIso.{0} R; e.hom ≫ e.inv = 𝟙 _
end JBModuleSheafForgetfulComparisonsModels
section JBModuleSheafificationComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site and a locally bijective map from a presheaf of rings -/
abbrev JBModuleSheafificationsheafificationCompToSheaf : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Cᵒᵖ ⥤ RingCat.{0}, Σ f : S ⟶ R.obj, PLift (Presheaf.IsLocallyInjective J f) × PLift (Presheaf.IsLocallySurjective J f)
noncomputable abbrev JBModuleSheafificationsheafificationCompToSheafProperty (x : JBModuleSheafificationsheafificationCompToSheaf) : Prop := by
  rcases x with ⟨C,c,J,R,S,f,⟨h⟩,⟨k⟩⟩
  exact let e := PresheafOfModules.sheafificationCompToSheaf.{0} f; e.hom ≫ e.inv = 𝟙 _
/-- a sheaf of rings on a small site and a locally bijective map from a presheaf of rings -/
abbrev JBModuleSheafificationsheafificationCompForgetCompToPresheaf : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Cᵒᵖ ⥤ RingCat.{0}, Σ f : S ⟶ R.obj, PLift (Presheaf.IsLocallyInjective J f) × PLift (Presheaf.IsLocallySurjective J f)
noncomputable abbrev JBModuleSheafificationsheafificationCompForgetCompToPresheafProperty (x : JBModuleSheafificationsheafificationCompForgetCompToPresheaf) : Prop := by
  rcases x with ⟨C,c,J,R,S,f,⟨h⟩,⟨k⟩⟩
  exact let e := PresheafOfModules.sheafificationCompForgetCompToPresheaf.{0} f; e.hom ≫ e.inv = 𝟙 _
end JBModuleSheafificationComparisonsModels
section JBModuleLocalBijectionsModels
open CategoryTheory CategoryTheory.Limits
/-- a locally bijective morphism of presheaves of modules on a small site and a morphism from its target into a sheaf -/
abbrev JBModuleLocalBijective : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ N : PresheafOfModules.{0} R, Σ P : PresheafOfModules.{0} R, Σ J : GrothendieckTopology C, Σ f : M ⟶ N, PLift (PresheafOfModules.IsLocallyInjective J f) × PLift (PresheafOfModules.IsLocallySurjective J f) × PLift (Presheaf.IsSheaf J P.presheaf) × (N ⟶ P)
noncomputable abbrev JBModuleLocalBijectiveProperty (x : JBModuleLocalBijective) : Prop := by
  rcases x with ⟨C,c,R,M,N,P,J,f,⟨h⟩,⟨k⟩,⟨w⟩,x⟩
  exact let e := PresheafOfModules.homEquivOfIsLocallyBijective f w; e.symm (e x) = x
end JBModuleLocalBijectionsModels
section JBSelectedHomologyProjectionsModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex in a small abelian category -/
abbrev JBSelectedShortLeft : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex C
noncomputable abbrev JBSelectedShortLeftProperty (x : JBSelectedShortLeft) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.leftHomologyData.i ≫ S.g = 0
/-- a short complex in a small abelian category -/
abbrev JBSelectedShortRight : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex C
noncomputable abbrev JBSelectedShortRightProperty (x : JBSelectedShortRight) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.f ≫ S.rightHomologyData.p = 0
end JBSelectedHomologyProjectionsModels
section JBOneSidedHomologyIdentificationsModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex in a small abelian category with zero first arrow -/
abbrev JBVanishingLeftArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (S.f = 0)
noncomputable abbrev JBVanishingLeftArrowProperty (x : JBVanishingLeftArrow) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩⟩
  exact IsIso (ShortComplex.LeftHomologyData.ofHasKernel S h).π
/-- a short complex in a small abelian category with zero second arrow -/
abbrev JBVanishingRightArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (S.g = 0)
noncomputable abbrev JBVanishingRightArrowProperty (x : JBVanishingRightArrow) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩⟩
  exact IsIso (ShortComplex.RightHomologyData.ofHasCokernel S h).ι
end JBOneSidedHomologyIdentificationsModels
section JBKernelHomologySquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex in a small abelian category with zero first arrow -/
abbrev JBLimitKernelForkHomologyMap0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (S.f = 0)
noncomputable abbrev JBLimitKernelForkHomologyMap0Property (x : JBLimitKernelForkHomologyMap0) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩⟩
  exact let a := ShortComplex.HomologyMapData.ofIsLimitKernelFork (𝟙 S) h _ (kernelIsKernel S.g) h _ (kernelIsKernel S.g) (𝟙 _) (by simp); a.left.φH ≫ (ShortComplex.HomologyData.ofIsLimitKernelFork S h _ (kernelIsKernel S.g)).iso.hom = (ShortComplex.HomologyData.ofIsLimitKernelFork S h _ (kernelIsKernel S.g)).iso.hom ≫ a.right.φH
/-- a short complex in a small abelian category with both arrows zero -/
abbrev JBLimitKernelForkHomologyMap1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (S.f = 0) × PLift (S.g = 0)
noncomputable abbrev JBLimitKernelForkHomologyMap1Property (x : JBLimitKernelForkHomologyMap1) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩,⟨g⟩⟩
  exact let a := ShortComplex.HomologyMapData.compatibilityOfZerosOfIsLimitKernelFork h g _ (kernelIsKernel S.g); a.left.φH ≫ (ShortComplex.HomologyData.ofZeros S h g).iso.hom = (ShortComplex.HomologyData.ofIsLimitKernelFork S h _ (kernelIsKernel S.g)).iso.hom ≫ a.right.φH
end JBKernelHomologySquaresModels
section JBCokernelHomologySquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex in a small abelian category with zero second arrow -/
abbrev JBColimitCokernelCoforkHomologyMap0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (S.g = 0)
noncomputable abbrev JBColimitCokernelCoforkHomologyMap0Property (x : JBColimitCokernelCoforkHomologyMap0) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩⟩
  exact let a := ShortComplex.HomologyMapData.ofIsColimitCokernelCofork (𝟙 S) h _ (cokernelIsCokernel S.f) h _ (cokernelIsCokernel S.f) (𝟙 _) (by simp); a.left.φH ≫ (ShortComplex.HomologyData.ofIsColimitCokernelCofork S h _ (cokernelIsCokernel S.f)).iso.hom = (ShortComplex.HomologyData.ofIsColimitCokernelCofork S h _ (cokernelIsCokernel S.f)).iso.hom ≫ a.right.φH
/-- a short complex in a small abelian category with both arrows zero -/
abbrev JBColimitCokernelCoforkHomologyMap1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (S.g = 0) × PLift (S.f = 0)
noncomputable abbrev JBColimitCokernelCoforkHomologyMap1Property (x : JBColimitCokernelCoforkHomologyMap1) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩,⟨g⟩⟩
  exact let a := ShortComplex.HomologyMapData.compatibilityOfZerosOfIsColimitCokernelCofork g h _ (cokernelIsCokernel S.f); a.left.φH ≫ (ShortComplex.HomologyData.ofIsColimitCokernelCofork S h _ (cokernelIsCokernel S.f)).iso.hom = (ShortComplex.HomologyData.ofZeros S g h).iso.hom ≫ a.right.φH
end JBCokernelHomologySquaresModels
section JBLeftExtendedHomologyLimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a complex in a small abelian category with a shape embedding, a degree and left homology data at that degree -/
abbrev JBExtendedHomologyLeftLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ _e : s.Embedding t, Σ K : HomologicalComplex C s, Σ j : I, (K.sc' (s.prev j) j (s.next j)).LeftHomologyData
noncomputable abbrev JBExtendedHomologyLeftLimitProperty (x : JBExtendedHomologyLeftLimit) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,j,h⟩
  exact let q := HomologicalComplex.extend.leftHomologyData.cokernelCofork K e (j := j) rfl rfl rfl rfl rfl (KernelFork.ofι h.i h.wi) h.hi (CokernelCofork.ofπ h.π h.wπ); q.π ≫ (HomologicalComplex.extend.leftHomologyData.isColimitCokernelCofork K e (j := j) rfl rfl rfl rfl rfl _ h.hi _ h.hπ).desc q = q.π
end JBLeftExtendedHomologyLimitsModels
section JBRightExtendedHomologyLimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a complex in a small abelian category with a shape embedding, a degree and right homology data at that degree -/
abbrev JBExtendedHomologyRightLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ _e : s.Embedding t, Σ K : HomologicalComplex C s, Σ j : I, (K.sc' (s.prev j) j (s.next j)).RightHomologyData
noncomputable abbrev JBExtendedHomologyRightLimitProperty (x : JBExtendedHomologyRightLimit) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,j,h⟩
  exact let q := HomologicalComplex.extend.rightHomologyData.kernelFork K e (j := j) rfl rfl rfl rfl rfl (CokernelCofork.ofπ h.p h.wp) h.hp (KernelFork.ofι h.ι h.wι); (HomologicalComplex.extend.rightHomologyData.isLimitKernelFork K e (j := j) rfl rfl rfl rfl rfl _ h.hp _ h.hι).lift q ≫ q.ι = q.ι
end JBRightExtendedHomologyLimitsModels
section JBTruncationKernelFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a complex in a small abelian category with a lower truncation, a boundary index and a fork over the outgoing differential -/
abbrev JBTruncatedKernelFactor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ K : HomologicalComplex C t, Σ j : I, Σ u : PLift e.IsTruncGE, letI := u.down; PLift (e.BoundaryGE j) × KernelFork ((K.truncGE' e).d j (s.next j))
noncomputable abbrev JBTruncatedKernelFactorProperty (x : JBTruncatedKernelFactor) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,j,⟨u⟩,⟨v⟩,q⟩
  exact (HomologicalComplex.truncGE'.isLimitKernelFork K e j (s.next j) rfl rfl v).lift q ≫ (K.homologyι (e.f j) ≫ (K.truncGE'XIsoOpcycles e rfl v).inv) = q.ι
end JBTruncationKernelFactorizationsModels
section JBScaledHomotopyComponentsModels
open CategoryTheory CategoryTheory.Limits
/-- a cochain homotopy in a small preadditive category and a degree and an integer scalar -/
abbrev JBHomotopyDiagonal0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, Homotopy f g × ℤ × ℤ
noncomputable abbrev JBHomotopyDiagonal0Property (x : JBHomotopyDiagonal0) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,h,n,r⟩
  exact (h.smul r).hom n n = 0
/-- a cochain homotopy in the opposite of a small preadditive category and a degree -/
abbrev JBHomotopyDiagonal1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex Cᵒᵖ ℤ, Σ L : CochainComplex Cᵒᵖ ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, Homotopy f g × ℤ
noncomputable abbrev JBHomotopyDiagonal1Property (x : JBHomotopyDiagonal1) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,h,n⟩
  exact h.unop.hom n n = 0
end JBScaledHomotopyComponentsModels
section JBExactModuleUniversalMapsModels
open CategoryTheory CategoryTheory.Limits
/-- an exact pair of module homomorphisms with injective first arrow and a kernel fork -/
abbrev JBModuleExactUniversal0 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ f : M ⟶ N, Σ g : N ⟶ P, PLift (Function.Exact f.hom g.hom) × PLift (Function.Injective f.hom) × KernelFork g
noncomputable abbrev JBModuleExactUniversal0Property (x : JBModuleExactUniversal0) : Prop := by
  rcases x with ⟨R,r,M,N,P,f,g,⟨h⟩,⟨k⟩,s⟩
  exact (ModuleCat.isLimitKernelFork f g h k).lift s ≫ f = s.ι
/-- an exact pair of module homomorphisms with surjective second arrow and a cokernel cofork -/
abbrev JBModuleExactUniversal1 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ f : M ⟶ N, Σ g : N ⟶ P, PLift (Function.Exact f.hom g.hom) × PLift (Function.Surjective g.hom) × CokernelCofork f
noncomputable abbrev JBModuleExactUniversal1Property (x : JBModuleExactUniversal1) : Prop := by
  rcases x with ⟨R,r,M,N,P,f,g,⟨h⟩,⟨k⟩,s⟩
  exact g ≫ (ModuleCat.isColimitCokernelCofork f g h k).desc s = s.π
end JBExactModuleUniversalMapsModels
section JBModuleSheafFreeCoproductsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site and a pointed index type -/
abbrev JBModuleFreeCoproduct : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ _R : Sheaf J RingCat.{0}, Σ I : Type, I
noncomputable abbrev JBModuleFreeCoproductProperty (x : JBModuleFreeCoproduct) : Prop := by
  rcases x with ⟨C,c,J,R,I,i⟩
  exact let q := SheafOfModules.freeCofan (R := R) I; q.ι.app ⟨i⟩ ≫ (SheafOfModules.isColimitFreeCofan (R := R) I).desc q = q.ι.app ⟨i⟩
/-- a morphism of presheaves of commutative rings on a small category -/
abbrev JBModulePresheafDifferentials : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ CommRingCat.{0}, Σ S : Cᵒᵖ ⥤ CommRingCat.{0}, (S ⟶ R)
noncomputable abbrev JBModulePresheafDifferentialsProperty (x : JBModulePresheafDifferentials) : Prop := by
  rcases x with ⟨C,c,R,S,f⟩
  exact PresheafOfModulesOfCommRing.HasDifferentials (F := 𝟭 C) f
end JBModuleSheafFreeCoproductsModels
section JBModuleCoverShrinkagesModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site and a sheaf of modules with local generators -/
abbrev JBShrunkModuleCover0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, SheafOfModules.LocalGeneratorsData.{0} M
noncomputable abbrev JBShrunkModuleCover0Property (x : JBShrunkModuleCover0) : Prop := by
  rcases x with ⟨C,c,J,R,M,q⟩
  exact J.CoversTop q.shrink.X
/-- a sheaf of rings on a small site and a sheaf of modules with local presentations -/
abbrev JBShrunkModuleCover1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, SheafOfModules.QuasicoherentData.{0} M
noncomputable abbrev JBShrunkModuleCover1Property (x : JBShrunkModuleCover1) : Prop := by
  rcases x with ⟨C,c,J,R,M,q⟩
  exact J.CoversTop q.shrink.X
end JBModuleCoverShrinkagesModels
section JBModulePresentationCoversModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site with binary products and a sheaf of modules with a presentation -/
abbrev JBGlobalModulePresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, PLift (HasBinaryProducts C) × M.Presentation
noncomputable abbrev JBGlobalModulePresentationProperty (x : JBGlobalModulePresentation) : Prop := by
  rcases x with ⟨C,c,J,R,M,⟨b⟩,P⟩
  exact J.CoversTop P.quasicoherentData.X
/-- a sheaf of rings on a small site and a sheaf of modules with local presentations over a cover -/
abbrev JBLocalModulePresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, Σ I : Type, Σ X : I → C, PLift (J.CoversTop X) × (∀ i, SheafOfModules.QuasicoherentData.{0} (M.over (X i)))
noncomputable abbrev JBLocalModulePresentationProperty (x : JBLocalModulePresentation) : Prop := by
  rcases x with ⟨C,c,J,R,M,I,X,⟨h⟩,q⟩
  exact J.CoversTop (SheafOfModules.QuasicoherentData.bind M X h q).X
end JBModulePresentationCoversModels
section JBModuleSubsheafRestrictionsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site and a sheaf of modules with a submodule -/
abbrev JBModuleSubsheafUnderlying : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, M.Submodule
noncomputable abbrev JBModuleSubsheafUnderlyingProperty (x : JBModuleSubsheafUnderlying) : Prop := by
  rcases x with ⟨C,c,J,R,M,N⟩
  exact Presheaf.IsSheaf J N.toSheafOfModules.val.presheaf
/-- a locally surjective map of presheaves of rings and a module map over the target with sheaf codomain -/
abbrev JBModuleRestrictionLocal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ S : Cᵒᵖ ⥤ RingCat.{0}, Σ f : R ⟶ S, Σ M : PresheafOfModules.{0} S, Σ N : PresheafOfModules.{0} S, PLift (Presheaf.IsLocallySurjective J f) × PLift (Presheaf.IsSheaf J N.presheaf) × (M ⟶ N)
noncomputable abbrev JBModuleRestrictionLocalProperty (x : JBModuleRestrictionLocal) : Prop := by
  rcases x with ⟨C,c,J,R,S,f,M,N,⟨h⟩,⟨k⟩,x⟩
  exact let e := PresheafOfModules.restrictHomEquivOfIsLocallySurjective (M₁ := M) f k; e.symm (e x) = x
end JBModuleSubsheafRestrictionsModels
section JBModuleSheafIdentityComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site -/
abbrev JBModuleSheafpushforwardId : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Sheaf J RingCat.{0}
noncomputable abbrev JBModuleSheafpushforwardIdProperty (x : JBModuleSheafpushforwardId) : Prop := by
  rcases x with ⟨C,c,J,R⟩
  exact let e := SheafOfModules.pushforwardId.{0} R; e.hom ≫ e.inv = 𝟙 _
/-- a sheaf of rings on a small site -/
abbrev JBModuleSheafpullbackId : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Sheaf J RingCat.{0}
noncomputable abbrev JBModuleSheafpullbackIdProperty (x : JBModuleSheafpullbackId) : Prop := by
  rcases x with ⟨C,c,J,R⟩
  exact let e := SheafOfModules.pullbackId.{0} R; e.hom ≫ e.inv = 𝟙 _
end JBModuleSheafIdentityComparisonsModels
section JBModuleSliceAdjunctionsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site with pullbacks, an arrow and a module sheaf on the source slice -/
abbrev JBModuleSlicePullback : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ X : C, Σ Y : C, Σ _f : X ⟶ Y, Σ u : PLift (HasPullbacks C), letI := u.down; SheafOfModules.{0} (R.over X)
noncomputable abbrev JBModuleSlicePullbackProperty (x : JBModuleSlicePullback) : Prop := by
  rcases x with ⟨C,c,J,R,X,Y,f,⟨u⟩,M⟩
  exact (SheafOfModules.overPullback R f).map (𝟙 M) = 𝟙 _
/-- a sheaf of rings on a small site with pullbacks, an arrow, two module sheaves on its slices and a map from the image of the first -/
abbrev JBModuleSliceAdjunction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ u : PLift (HasPullbacks C), letI := u.down; Σ M : SheafOfModules.{0} (R.over Y), Σ N : SheafOfModules.{0} (R.over X), ((SheafOfModules.overMap R f).obj M ⟶ N)
noncomputable abbrev JBModuleSliceAdjunctionProperty (x : JBModuleSliceAdjunction) : Prop := by
  rcases x with ⟨C,c,J,R,X,Y,f,⟨u⟩,M,N,x⟩
  exact let e := (SheafOfModules.overMapPushforwardAdj.{0} R f).homEquiv M N; e.symm (e x) = x
end JBModuleSliceAdjunctionsModels
section JBModulePullbackSheafificationsModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another whose module presheaf pushforward has a left adjoint -/
abbrev JBContinuousSheafpullbackIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ f : (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R), PLift (PresheafOfModules.pushforward.{0} f.hom).IsRightAdjoint
noncomputable abbrev JBContinuousSheafpullbackIsoProperty (x : JBContinuousSheafpullbackIso) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,f,⟨a⟩⟩
  exact let e := SheafOfModules.pullbackIso.{0} f; e.hom ≫ e.inv = 𝟙 _
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another whose module presheaf pushforward has a left adjoint -/
abbrev JBContinuousSheafsheafificationCompPullback : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ f : (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R), PLift (PresheafOfModules.pushforward.{0} f.hom).IsRightAdjoint
noncomputable abbrev JBContinuousSheafsheafificationCompPullbackProperty (x : JBContinuousSheafsheafificationCompPullback) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,f,⟨a⟩⟩
  exact let e := SheafOfModules.sheafificationCompPullback.{0} f; e.hom ≫ e.inv = 𝟙 _
end JBModulePullbackSheafificationsModels
section JBModuleSheafCompositePullbacksModels
open CategoryTheory CategoryTheory.Limits
/-- two composable morphisms of ringed sites over continuous endofunctors of a small site whose module sheaf pushforwards have left adjoints -/
abbrev JBModulePullbackComposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ T : Sheaf J RingCat.{0}, Σ G : C ⥤ C, Σ v : PLift (CategoryTheory.Functor.IsContinuous G J J), letI := v.down; Σ f : (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R), Σ g : R ⟶ (G.sheafPushforwardContinuous RingCat J J).obj T, PLift (SheafOfModules.pushforward.{0} f).IsRightAdjoint × PLift (SheafOfModules.pushforward.{0} g).IsRightAdjoint × PLift (CategoryTheory.Functor.IsContinuous (F ⋙ G) J J)
noncomputable abbrev JBModulePullbackCompositeProperty (x : JBModulePullbackComposite) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,T,G,⟨v⟩,f,g,⟨a⟩,⟨b⟩,⟨k⟩⟩
  exact let e := SheafOfModules.pullbackComp.{0} f g; e.hom ≫ e.inv = 𝟙 _
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another with an initial object in the opposite category preserved by the opposite functor -/
abbrev JBModulePushforwardSectionsComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R) × (Σ X : Cᵒᵖ, IsInitial X × IsInitial (F.op.obj X))
noncomputable abbrev JBModulePushforwardSectionsComparisonProperty (x : JBModulePushforwardSectionsComparison) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,f,X,h,k⟩
  exact let e := SheafOfModules.pushforwardCompForgetToSheafModuleCat.{0,0,0,0,0,0} f X h k; e.hom ≫ e.inv = 𝟙 _
end JBModuleSheafCompositePullbacksModels
section JBModuleSheafPushforwardChangesModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another together with an isomorphic continuous functor -/
abbrev JBContinuousSheafpushforwardNatIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ G : C ⥤ C, Σ v : PLift (CategoryTheory.Functor.IsContinuous G J J), letI := v.down; (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R) × (G ≅ F)
noncomputable abbrev JBContinuousSheafpushforwardNatIsoProperty (x : JBContinuousSheafpushforwardNatIso) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,G,⟨v⟩,f,e⟩
  exact let e := SheafOfModules.pushforwardNatIso.{0} f e; e.hom ≫ e.inv = 𝟙 _
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another together with an isomorphic continuous functor -/
abbrev JBContinuousSheafpushforwardCongr₂ : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ G : C ⥤ C, Σ v : PLift (CategoryTheory.Functor.IsContinuous G J J), letI := v.down; (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R) × (G ≅ F)
noncomputable abbrev JBContinuousSheafpushforwardCongr₂Property (x : JBContinuousSheafpushforwardCongr₂) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,G,⟨v⟩,f,e⟩
  exact let e := SheafOfModules.pushforwardCongr₂.{0} f e rfl; e.hom ≫ e.inv = 𝟙 _
end JBModuleSheafPushforwardChangesModels
section JBModuleSheafFreePullbacksModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another with the continuous functor final and module sheaf pushforward admitting a left adjoint -/
abbrev JBModulePullbackFreeFunctor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ f : (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R), PLift F.Final × PLift (SheafOfModules.pushforward.{0} f).IsRightAdjoint
noncomputable abbrev JBModulePullbackFreeFunctorProperty (x : JBModulePullbackFreeFunctor) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,f,⟨h⟩,⟨a⟩⟩
  exact let e := SheafOfModules.freeFunctorCompPullbackIso f; e.hom ≫ e.inv = 𝟙 _
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another with the continuous functor final and a module sheaf -/
abbrev JBModulePushforwardSections : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R) × PLift F.Final × SheafOfModules.{0} R
noncomputable abbrev JBModulePushforwardSectionsProperty (x : JBModulePushforwardSections) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,f,⟨h⟩,M⟩
  exact Function.Bijective (SheafOfModules.pushforwardSections f (M := M))
end JBModuleSheafFreePullbacksModels
section JBModuleSheafSliceUnitsModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site with binary products, an object and a morphism to a pushforward from its slice -/
abbrev JBSheafOverAdjointMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ X : C, Σ u : PLift (HasBinaryProducts C), letI := u.down; Σ M : SheafOfModules.{0} R, Σ N : SheafOfModules.{0} (R.over X), (M ⟶ (SheafOfModules.pushforward (SheafOfModules.pushforwardOver (R := R) X)).obj N)
noncomputable abbrev JBSheafOverAdjointMapProperty (x : JBSheafOverAdjointMap) : Prop := by
  rcases x with ⟨C,c,J,R,X,⟨u⟩,M,N,x⟩
  exact let e := (SheafOfModules.overPushforwardOverAdj (R := R) X).homEquiv M N; e (e.symm x) = x
end JBModuleSheafSliceUnitsModels
section JBRingedSiteEquivalencePushforwardsModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous self equivalence of a small site with continuous inverse and two sheaves of rings with maps compatible with the unit and counit -/
abbrev JBModulePushforwardEquivalence : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ E : C ≌ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous E.functor J J), letI := u.down; Σ v : PLift (CategoryTheory.Functor.IsContinuous E.inverse J J), letI := v.down; Σ f : S ⟶ (E.functor.sheafPushforwardContinuous RingCat J J).obj R, Σ g : R ⟶ (E.inverse.sheafPushforwardContinuous RingCat J J).obj S, PLift (CategoryTheory.Functor.whiskerRight (NatTrans.op E.counit) R.obj = g.hom ≫ E.inverse.op.whiskerLeft f.hom) × PLift (f.hom ≫ E.functor.op.whiskerLeft g.hom ≫ CategoryTheory.Functor.whiskerRight (NatTrans.op E.unit) S.obj = 𝟙 S.obj)
noncomputable abbrev JBModulePushforwardEquivalenceProperty (x : JBModulePushforwardEquivalence) : Prop := by
  rcases x with ⟨C,c,J,R,S,E,⟨u⟩,⟨v⟩,f,g,⟨h⟩,⟨k⟩⟩
  exact let e := (SheafOfModules.pushforwardPushforwardEquivalence.{0} E f g h k).unitIso; e.hom ≫ e.inv = 𝟙 _
/-- a continuous self equivalence of a small site with continuous inverse and two sheaves of rings with maps compatible with the unit and counit and a morphism from a pushed forward module sheaf -/
abbrev JBModulePushforwardAdjunction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ E : C ≌ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous E.functor J J), letI := u.down; Σ v : PLift (CategoryTheory.Functor.IsContinuous E.inverse J J), letI := v.down; Σ f : S ⟶ (E.functor.sheafPushforwardContinuous RingCat J J).obj R, Σ g : R ⟶ (E.inverse.sheafPushforwardContinuous RingCat J J).obj S, PLift (CategoryTheory.Functor.whiskerRight (NatTrans.op E.counit) R.obj = g.hom ≫ E.inverse.op.whiskerLeft f.hom) × PLift (f.hom ≫ E.functor.op.whiskerLeft g.hom ≫ CategoryTheory.Functor.whiskerRight (NatTrans.op E.unit) S.obj = 𝟙 S.obj) × (Σ M : SheafOfModules.{0} R, Σ N : SheafOfModules.{0} S, ((SheafOfModules.pushforward f).obj M ⟶ N))
noncomputable abbrev JBModulePushforwardAdjunctionProperty (x : JBModulePushforwardAdjunction) : Prop := by
  rcases x with ⟨C,c,J,R,S,E,⟨u⟩,⟨v⟩,f,g,⟨h⟩,⟨k⟩,M,N,x⟩
  exact let e := (SheafOfModules.pushforwardPushforwardAdj E.toAdjunction f g h k).homEquiv M N; e.symm (e x) = x
end JBRingedSiteEquivalencePushforwardsModels
section JBConstructedPullbackAdjunctionsModels
open CategoryTheory CategoryTheory.Limits
/-- a continuous endofunctor of a small site and a map from one sheaf of rings to the pushforward of another whose module presheaf pushforward has a left adjoint together with a morphism into a pushed forward sheaf of modules -/
abbrev JBConstructedModuleAdjunction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ S : Sheaf J RingCat.{0}, Σ F : C ⥤ C, Σ u : PLift (CategoryTheory.Functor.IsContinuous F J J), letI := u.down; Σ f : (S ⟶ (F.sheafPushforwardContinuous RingCat J J).obj R), PLift (PresheafOfModules.pushforward.{0} f.hom).IsRightAdjoint × (Σ M : SheafOfModules.{0} S, Σ N : SheafOfModules.{0} R, (M ⟶ (SheafOfModules.pushforward f).obj N))
noncomputable abbrev JBConstructedModuleAdjunctionProperty (x : JBConstructedModuleAdjunction) : Prop := by
  rcases x with ⟨C,c,J,R,S,F,⟨u⟩,f,⟨a⟩,M,N,x⟩
  exact let e := (SheafOfModules.PullbackConstruction.adjunction f).homEquiv M N; e (e.symm x) = x
end JBConstructedPullbackAdjunctionsModels
section JBModuleFamilyScalarActionsModels
open CategoryTheory CategoryTheory.Limits
/-- a presheaf of modules over a presheaf of rings on a small category, two families of scalars and vectors on a presieve and a selected arrow -/
abbrev JBModuleFamilyScalar : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ R : Cᵒᵖ ⥤ RingCat.{0}, Σ M : PresheafOfModules.{0} R, Σ X : C, Σ P : Presieve X, Presieve.FamilyOfElements (R ⋙ forget _) P × Presieve.FamilyOfElements (M.presheaf ⋙ forget _) P × (Σ Y : C, Σ f : Y ⟶ X, PLift (P f))
noncomputable abbrev JBModuleFamilyScalarProperty (x : JBModuleFamilyScalar) : Prop := by
  rcases x with ⟨C,c,R,M,X,P,r,s,Y,f,⟨h⟩⟩
  exact Presieve.FamilyOfElements.smul (M := M) r s f h = HSMul.hSMul (α := R.obj (Opposite.op Y)) (β := M.obj (Opposite.op Y)) (r f h) (s f h)
end JBModuleFamilyScalarActionsModels
section JBFilteredModuleScalarActionsModels
open CategoryTheory CategoryTheory.Limits
/-- a filtered system of rings and compatible modules with an element of the module colimit -/
abbrev JBFilteredModuleScalar : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ u : PLift (IsFiltered C), letI := u.down; Σ R : C ⥤ RingCat.{0}, Σ M : C ⥤ Ab.{0}, Σ a : ∀ i, Module (R.obj i) (M.obj i), letI := a; PLift (∀ {i j} (f : i ⟶ j) (r : R.obj i) (m : M.obj i), M.map f (r • m) = R.map f r • M.map f m) × (AddCommGrpCat.FilteredColimits.colimit M)
noncomputable abbrev JBFilteredModuleScalarProperty (x : JBFilteredModuleScalar) : Prop := by
  rcases x with ⟨C,c,⟨u⟩,R,M,a,⟨h⟩,x⟩
  exact CategoryTheory.Limits.colimit.smul R M h (1 : RingCat.FilteredColimits.colimit R) x = x
end JBFilteredModuleScalarActionsModels
section JBCochainDifferentialRepresentativesModels
open CategoryTheory CategoryTheory.Limits
/-- a cochain complex in a small preadditive category and a degree -/
abbrev JBCochainDifferentialRepresentation0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; CochainComplex C ℤ × ℤ
noncomputable abbrev JBCochainDifferentialRepresentation0Property (x : JBCochainDifferentialRepresentation0) : Prop := by
  rcases x with ⟨C,c,a,K,n⟩
  exact (CochainComplex.HomComplex.Cochain.diff K).v n (n+1) rfl = K.d n (n+1)
/-- a cochain complex in a small preadditive category and a degree -/
abbrev JBCochainDifferentialRepresentation1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; CochainComplex C ℤ × ℤ
noncomputable abbrev JBCochainDifferentialRepresentation1Property (x : JBCochainDifferentialRepresentation1) : Prop := by
  rcases x with ⟨C,c,a,K,n⟩
  exact (CochainComplex.HomComplex.Cocycle.diff K).1.v n (n+1) rfl = K.d n (n+1)
end JBCochainDifferentialRepresentativesModels
section JBIdentityComplexHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- a cochain complex in a small preadditive category and a degree -/
abbrev JBComplexIdentityComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; CochainComplex C ℤ × ℤ
noncomputable abbrev JBComplexIdentityComponentProperty (x : JBComplexIdentityComponent) : Prop := by
  rcases x with ⟨C,c,a,K,n⟩
  exact (HomologicalComplex.id K).f n = 𝟙 _
/-- a cochain homotopy between endomorphisms in a small preadditive category and a degree -/
abbrev JBComplexHomotopySum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ f : K ⟶ K, Σ g : K ⟶ K, Homotopy f g × ℤ
noncomputable abbrev JBComplexHomotopySumProperty (x : JBComplexHomotopySum) : Prop := by
  rcases x with ⟨C,c,a,K,f,g,h,n⟩
  exact (Homotopy.add h (Homotopy.refl (𝟙 K))).hom n (n-1) = h.hom n (n-1)
end JBIdentityComplexHomotopiesModels
section JBInternalTruncationObjectsModels
open CategoryTheory CategoryTheory.Limits
/-- a complex in a small abelian category with a lower truncation and an interior degree -/
abbrev JBInternalTruncationObject0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ j : I, HomologicalComplex C t × PLift e.IsTruncGE × PLift (¬ e.BoundaryGE j)
noncomputable abbrev JBInternalTruncationObject0Property (x : JBInternalTruncationObject0) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,j,K,⟨u⟩,⟨h⟩⟩
  exact let e := HomologicalComplex.truncGE'.XIso K e h; e.hom ≫ e.inv = 𝟙 _
/-- a complex in a small abelian category with a lower truncation and a boundary degree -/
abbrev JBInternalTruncationObject1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ j : I, HomologicalComplex C t × PLift e.IsTruncGE × PLift (e.BoundaryGE j)
noncomputable abbrev JBInternalTruncationObject1Property (x : JBInternalTruncationObject1) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,j,K,⟨u⟩,⟨h⟩⟩
  exact let e := HomologicalComplex.truncGE'.XIsoOpcycles K e h; e.hom ≫ e.inv = 𝟙 _
end JBInternalTruncationObjectsModels
section JBLinearExtensionRestrictionsModels
open CategoryTheory CategoryTheory.Limits
/-- linear functors from a free linear category to the underlying small linear category with isomorphic restrictions -/
abbrev JBLinearFunctorExtComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ v : Linear R C, letI := v; Σ F : CategoryTheory.Free R C ⥤ C, Σ G : CategoryTheory.Free R C ⥤ C, PLift F.Additive × PLift (F.Linear R) × PLift G.Additive × PLift (G.Linear R) × (CategoryTheory.Free.embedding R C ⋙ F ≅ CategoryTheory.Free.embedding R C ⋙ G)
noncomputable abbrev JBLinearFunctorExtComparisonProperty (x : JBLinearFunctorExtComparison) : Prop := by
  rcases x with ⟨R,r,C,c,a,v,F,G,⟨u⟩,⟨b⟩,⟨h⟩,⟨k⟩,e⟩
  exact let e := CategoryTheory.Free.ext R e; e.hom ≫ e.inv = 𝟙 _
/-- a finite module presentation over a ring -/
abbrev JBFiniteModuleModelEmbedding : Type _ := Σ R : Type, Σ r : Ring R, letI := r; FGModuleRepr.{0} R
noncomputable abbrev JBFiniteModuleModelEmbeddingProperty (x : JBFiniteModuleModelEmbedding) : Prop := by
  rcases x with ⟨R,r,M⟩
  exact (FGModuleRepr.embed.{0,0} R).map (𝟙 M) = 𝟙 _
end JBLinearExtensionRestrictionsModels
section JBModulePresentationCoequalizersModels
open CategoryTheory CategoryTheory.Limits
/-- a sheaf of rings on a small site and a module sheaf with a presentation -/
abbrev JBModulePresentationCoequalizer : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : GrothendieckTopology C, Σ R : Sheaf J RingCat.{0}, Σ M : SheafOfModules.{0} R, M.Presentation
noncomputable abbrev JBModulePresentationCoequalizerProperty (x : JBModulePresentationCoequalizer) : Prop := by
  rcases x with ⟨C,c,J,R,M,P⟩
  exact P.generators.π ≫ P.isColimit.desc (CokernelCofork.ofπ (f := (SheafOfModules.freeHomEquiv _).symm P.relations.s ≫ kernel.ι _) P.generators.π (by simp)) = P.generators.π
end JBModulePresentationCoequalizersModels
section
open CategoryTheory
/-- Module over the target of a ring map. -/
noncomputable abbrev RingRestrictionInput : Type 1 :=
  Σ R S : RingCat.{0}, (R ⟶ S) × ModuleCat.{0} S
/-- Restricted module along a ring map. -/
noncomputable abbrev RingRestrictionResult : Type 1 :=
  Σ d : RingRestrictionInput, ModuleCat.{0} d.1
noncomputable abbrev RingRestrictionPseudo (x : RingRestrictionInput) : RingRestrictionResult := ⟨x, (RingCat.moduleCatRestrictScalarsPseudofunctor.{0,0}.map x.2.2.1.op.toLoc).toFunctor.obj x.2.2.2⟩
noncomputable abbrev RingRestrictionDirect (x : RingRestrictionInput) : RingRestrictionResult := ⟨x,(ModuleCat.restrictScalars x.2.2.1.hom).obj x.2.2.2⟩
/-- Module over the target of a commutative ring map. -/
noncomputable abbrev CommRingRestrictionInput : Type 1 :=
  Σ R S : CommRingCat.{0}, (R ⟶ S) × ModuleCat.{0} S
/-- Restricted module along a commutative ring map. -/
noncomputable abbrev CommRingRestrictionResult : Type 1 :=
  Σ d : CommRingRestrictionInput, ModuleCat.{0} d.1
noncomputable abbrev CommRingRestrictionPseudo (x : CommRingRestrictionInput) : CommRingRestrictionResult := ⟨x, (CommRingCat.moduleCatRestrictScalarsPseudofunctor.{0,0}.map x.2.2.1.op.toLoc).toFunctor.obj x.2.2.2⟩
noncomputable abbrev CommRingRestrictionDirect (x : CommRingRestrictionInput) : CommRingRestrictionResult := ⟨x,(ModuleCat.restrictScalars x.2.2.1.hom).obj x.2.2.2⟩
end
section
open CategoryTheory
/-- Module for extension of scalars. -/
noncomputable abbrev ExtensionScalarSource : Type 1 :=
  Σ R S : CommRingCat.{0}, (R ⟶ S) × ModuleCat.{0} R
/-- Module over the extended scalars. -/
noncomputable abbrev ExtensionScalarTarget : Type 1 :=
  Σ d : ExtensionScalarSource, ModuleCat.{0} d.2.1
noncomputable abbrev ExtensionScalarPseudo (x : ExtensionScalarSource) : ExtensionScalarTarget := ⟨x, (CommRingCat.moduleCatExtendScalarsPseudofunctor.{0}.map x.2.2.1.toLoc).toFunctor.obj x.2.2.2⟩
noncomputable abbrev ExtensionScalarDirect (x : ExtensionScalarSource) : ExtensionScalarTarget := ⟨x, (ModuleCat.extendScalars x.2.2.1.hom).obj x.2.2.2⟩
end
section
open CategoryTheory
/-- Two representatives in a filtered diagram of multiplicative monoids. -/
structure MulFilteredPairData where
  J : Type
  [a : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ MonCat.{0}
  p : Σ j, F.obj j
  q : Σ j, F.obj j
/-- Pair of multiplicative colimit representatives. -/
noncomputable abbrev MulFilteredPairInput : Type 1 :=
  MulFilteredPairData
/-- Class in a filtered multiplicative colimit. -/
noncomputable abbrev MulFilteredPairValue : Type 1 :=
  Σ d : MulFilteredPairData, letI := d.a; letI := d.i; (MonCat.FilteredColimits.colimit.{0,0} d.F : Type)
noncomputable abbrev MulFilteredPairStage (x : MulFilteredPairInput) : MulFilteredPairValue := letI := x.a; letI := x.i; ⟨x, MonCat.FilteredColimits.colimitMulAux.{0,0} x.F x.p x.q⟩
noncomputable abbrev MulFilteredPairColimit (x : MulFilteredPairInput) : MulFilteredPairValue := letI := x.a; letI := x.i; let f := MonCat.FilteredColimits.coconeMorphism.{0,0} x.F; ⟨x, (f x.p.1 x.p.2) * (f x.q.1 x.q.2)⟩
/-- Two representatives in a filtered diagram of additive monoids. -/
structure AddFilteredPairData where
  J : Type
  [a : SmallCategory J]
  [i : IsFiltered J]
  F : J ⥤ AddMonCat.{0}
  p : Σ j, F.obj j
  q : Σ j, F.obj j
/-- Pair of additive colimit representatives. -/
noncomputable abbrev AddFilteredPairInput : Type 1 :=
  AddFilteredPairData
/-- Class in a filtered additive colimit. -/
noncomputable abbrev AddFilteredPairValue : Type 1 :=
  Σ d : AddFilteredPairData, letI := d.a; letI := d.i; (AddMonCat.FilteredColimits.colimit.{0,0} d.F : Type)
noncomputable abbrev AddFilteredPairStage (x : AddFilteredPairInput) : AddFilteredPairValue := letI := x.a; letI := x.i; ⟨x, AddMonCat.FilteredColimits.colimitAddAux.{0,0} x.F x.p x.q⟩
noncomputable abbrev AddFilteredPairColimit (x : AddFilteredPairInput) : AddFilteredPairValue := letI := x.a; letI := x.i; let f := AddMonCat.FilteredColimits.coconeMorphism.{0,0} x.F; ⟨x, (f x.p.1 x.p.2) + (f x.q.1 x.q.2)⟩
end
section
open CategoryTheory
open CategoryTheory.Limits
/-- Marked categorical kernel of abelian groups. -/
noncomputable abbrev AbelianKernelPoint : Type 1 :=
  Σ M N : AddCommGrpCat.{0}, Σ f : M ⟶ N, (kernel f : AddCommGrpCat.{0})
/-- Point in the source of a kernel diagram. -/
noncomputable abbrev AbelianKernelValue : Type 1 :=
  Σ d : AbelianKernelPoint, (d.1 : Type)
noncomputable abbrev AbelianKernelElement (x : AbelianKernelPoint) : AbelianKernelValue := ⟨x, ((AddCommGrpCat.kernelIsoKer x.2.2.1).hom x.2.2.2).val⟩
noncomputable abbrev AbelianKernelInclusion (x : AbelianKernelPoint) : AbelianKernelValue := ⟨x, kernel.ι x.2.2.1 x.2.2.2⟩
end
section
open CategoryTheory
/-- Pointed abelian group. -/
noncomputable abbrev AbelianGeneratorPoint : Type 1 :=
  Σ M : AddCommGrpCat.{0}, (M : Type)
/-- Element of a pointed abelian group. -/
noncomputable abbrev AbelianGeneratorValue : Type 1 :=
  Σ d : AbelianGeneratorPoint, (d.1 : Type)
noncomputable abbrev AbelianGeneratorAtOne (x : AbelianGeneratorPoint) : AbelianGeneratorValue := ⟨x,AddCommGrpCat.asHom (G := x.1) x.2 (1 : ℤ)⟩
noncomputable abbrev AbelianGeneratorLift (x : AbelianGeneratorPoint) : AbelianGeneratorValue := ⟨x, AddCommGrpCat.uliftZMultiplesAddEquiv x.1 (AddCommGrpCat.ofHom (uliftZMultiplesHom x.1 x.2))⟩
noncomputable abbrev AbelianGeneratorMarked (x : AbelianGeneratorPoint) : AbelianGeneratorValue := ⟨x,x.2⟩
end
section
open CategoryTheory
/-- Marked commutative group equivalence. -/
noncomputable abbrev CommutativeGroupCategoryPoint : Type 1 :=
  Σ M N : CommGrpCat.{0}, (M ≃* N) × M
/-- Image point of a commutative group equivalence. -/
noncomputable abbrev CommutativeGroupCategoryValue : Type 1 :=
  Σ d : CommutativeGroupCategoryPoint, d.2.1
noncomputable abbrev CommutativeGroupCategoryEvaluation (x : CommutativeGroupCategoryPoint) : CommutativeGroupCategoryValue := let e := x.2.2.1; let y := x.2.2.2; ⟨x,e y⟩
noncomputable abbrev CommutativeGroupCategoryRecovered (x : CommutativeGroupCategoryPoint) : CommutativeGroupCategoryValue := let e := x.2.2.1; let y := x.2.2.2; ⟨x, CategoryTheory.Iso.commGroupIsoToMulEquiv (MulEquiv.toCommGrpIso e) y⟩
end
section
open CategoryTheory
open CategoryTheory.Limits
/-- Pointed product of two multiplicative groups. -/
noncomputable abbrev GrpCatBinaryProjectionInput : Type 1 :=
  Σ M N : GrpCat.{0}, M × N
/-- First coordinate of a product of multiplicative groups. -/
noncomputable abbrev GrpCatBinaryProjectionValue : Type 1 :=
  Σ d : GrpCatBinaryProjectionInput, (d.1 : Type)
noncomputable abbrev GrpCatBinaryProjectionCategorical (x : GrpCatBinaryProjectionInput) : GrpCatBinaryProjectionValue := ⟨x, (GrpCat.binaryProductLimitCone x.1 x.2.1).cone.π.app ⟨WalkingPair.left⟩ x.2.2⟩
noncomputable abbrev GrpCatBinaryProjectionConcrete (x : GrpCatBinaryProjectionInput) : GrpCatBinaryProjectionValue := ⟨x, x.2.2.1⟩
/-- Pointed product of two additive groups. -/
noncomputable abbrev AddGrpCatBinaryProjectionInput : Type 1 :=
  Σ M N : AddGrpCat.{0}, M × N
/-- First coordinate of a product of additive groups. -/
noncomputable abbrev AddGrpCatBinaryProjectionValue : Type 1 :=
  Σ d : AddGrpCatBinaryProjectionInput, (d.1 : Type)
noncomputable abbrev AddGrpCatBinaryProjectionCategorical (x : AddGrpCatBinaryProjectionInput) : AddGrpCatBinaryProjectionValue := ⟨x, (AddGrpCat.binaryProductLimitCone x.1 x.2.1).cone.π.app ⟨WalkingPair.left⟩ x.2.2⟩
noncomputable abbrev AddGrpCatBinaryProjectionConcrete (x : AddGrpCatBinaryProjectionInput) : AddGrpCatBinaryProjectionValue := ⟨x, x.2.2.1⟩
/-- Pointed product of two commutative groups. -/
noncomputable abbrev CommGrpCatBinaryProjectionInput : Type 1 :=
  Σ M N : CommGrpCat.{0}, M × N
/-- First coordinate of a product of commutative groups. -/
noncomputable abbrev CommGrpCatBinaryProjectionValue : Type 1 :=
  Σ d : CommGrpCatBinaryProjectionInput, (d.1 : Type)
noncomputable abbrev CommGrpCatBinaryProjectionCategorical (x : CommGrpCatBinaryProjectionInput) : CommGrpCatBinaryProjectionValue := ⟨x, (CommGrpCat.binaryProductLimitCone x.1 x.2.1).cone.π.app ⟨WalkingPair.left⟩ x.2.2⟩
noncomputable abbrev CommGrpCatBinaryProjectionConcrete (x : CommGrpCatBinaryProjectionInput) : CommGrpCatBinaryProjectionValue := ⟨x, x.2.2.1⟩
end
section
open CategoryTheory
open CategoryTheory.Limits
/-- A cone with a distinguished leg over a diagram of commutative groups. -/
structure CommGrpCatMarkedConeData where
  J : Type
  [a : SmallCategory J]
  F : J ⥤ CommGrpCat.{0}
  t : Cone F
  j : J
/-- Marked cone of commutative groups. -/
noncomputable abbrev CommGrpCatMarkedConeInput : Type 1 :=
  CommGrpCatMarkedConeData
/-- Leg of a cone of commutative groups. -/
noncomputable abbrev CommGrpCatMarkedConeValue : Type 1 :=
  Σ d : CommGrpCatMarkedConeData, letI := d.a; (d.t.pt ⟶ d.F.obj d.j)
noncomputable abbrev CommGrpCatMarkedConeLift (x : CommGrpCatMarkedConeInput) : CommGrpCatMarkedConeValue := letI := x.a; ⟨x, (CommGrpCat.limitConeIsLimit x.F).lift x.t ≫ (CommGrpCat.limitCone x.F).π.app x.j⟩
noncomputable abbrev CommGrpCatMarkedConeLeg (x : CommGrpCatMarkedConeInput) : CommGrpCatMarkedConeValue := letI := x.a; ⟨x, x.t.π.app x.j⟩
/-- A cone with a distinguished leg over a diagram of abelian groups. -/
structure AddCommGrpCatMarkedConeData where
  J : Type
  [a : SmallCategory J]
  F : J ⥤ AddCommGrpCat.{0}
  t : Cone F
  j : J
/-- Marked cone of abelian groups. -/
noncomputable abbrev AddCommGrpCatMarkedConeInput : Type 1 :=
  AddCommGrpCatMarkedConeData
/-- Leg of a cone of abelian groups. -/
noncomputable abbrev AddCommGrpCatMarkedConeValue : Type 1 :=
  Σ d : AddCommGrpCatMarkedConeData, letI := d.a; (d.t.pt ⟶ d.F.obj d.j)
noncomputable abbrev AddCommGrpCatMarkedConeLift (x : AddCommGrpCatMarkedConeInput) : AddCommGrpCatMarkedConeValue := letI := x.a; ⟨x, (AddCommGrpCat.limitConeIsLimit x.F).lift x.t ≫ (AddCommGrpCat.limitCone x.F).π.app x.j⟩
noncomputable abbrev AddCommGrpCatMarkedConeLeg (x : AddCommGrpCatMarkedConeInput) : AddCommGrpCatMarkedConeValue := letI := x.a; ⟨x, x.t.π.app x.j⟩
end
section
open CategoryTheory
open CategoryTheory.Limits
/-- A cone with a distinguished leg over a diagram of rings. -/
structure RingCatMarkedConeData where
  J : Type
  [a : SmallCategory J]
  F : J ⥤ RingCat.{0}
  t : Cone F
  j : J
/-- Marked cone of rings. -/
noncomputable abbrev RingCatMarkedConeInput : Type 1 :=
  RingCatMarkedConeData
/-- Leg of a cone of rings. -/
noncomputable abbrev RingCatMarkedConeValue : Type 1 :=
  Σ d : RingCatMarkedConeData, letI := d.a; (d.t.pt ⟶ d.F.obj d.j)
noncomputable abbrev RingCatMarkedConeLift (x : RingCatMarkedConeInput) : RingCatMarkedConeValue := letI := x.a; ⟨x, (RingCat.limitConeIsLimit x.F).lift x.t ≫ (RingCat.limitCone x.F).π.app x.j⟩
noncomputable abbrev RingCatMarkedConeLeg (x : RingCatMarkedConeInput) : RingCatMarkedConeValue := letI := x.a; ⟨x, x.t.π.app x.j⟩
/-- A cone with a distinguished leg over a diagram of commutative rings. -/
structure CommRingCatMarkedConeData where
  J : Type
  [a : SmallCategory J]
  F : J ⥤ CommRingCat.{0}
  t : Cone F
  j : J
/-- Marked cone of commutative rings. -/
noncomputable abbrev CommRingCatMarkedConeInput : Type 1 :=
  CommRingCatMarkedConeData
/-- Leg of a cone of commutative rings. -/
noncomputable abbrev CommRingCatMarkedConeValue : Type 1 :=
  Σ d : CommRingCatMarkedConeData, letI := d.a; (d.t.pt ⟶ d.F.obj d.j)
noncomputable abbrev CommRingCatMarkedConeLift (x : CommRingCatMarkedConeInput) : CommRingCatMarkedConeValue := letI := x.a; ⟨x, (CommRingCat.limitConeIsLimit x.F).lift x.t ≫ (CommRingCat.limitCone x.F).π.app x.j⟩
noncomputable abbrev CommRingCatMarkedConeLeg (x : CommRingCatMarkedConeInput) : CommRingCatMarkedConeValue := letI := x.a; ⟨x, x.t.π.app x.j⟩
end
section
open CategoryTheory
open CategoryTheory.Limits
/-- A cone over a family of abelian groups with a marked element and index. -/
structure MarkedAbelianFan where
  I : Type
  F : I → AddCommGrpCat.{0}
  s : Fan F
  z : s.pt
  i : I
/-- Marked product cone of abelian groups. -/
noncomputable abbrev AbelianProductInput : Type 1 :=
  MarkedAbelianFan
/-- Entry in a marked abelian product. -/
noncomputable abbrev AbelianProductValue : Type 1 :=
  Σ d : MarkedAbelianFan, d.F d.i
noncomputable abbrev AbelianProductLift (x : AbelianProductInput) : AbelianProductValue := ⟨x, AddCommGrpCat.HasLimit.lift x.F x.s x.z x.i⟩
noncomputable abbrev AbelianProductProjection (x : AbelianProductInput) : AbelianProductValue := ⟨x,x.s.π.app ⟨x.i⟩ x.z⟩
end
section
open CategoryTheory
/-- Marked multiplicative coyoneda map. -/
noncomputable abbrev GroupCoYonedaInput : Type 1 :=
  Σ M N : CommGrpCat.{0}, (M →* N) × M
/-- Target point of a multiplicative coyoneda map. -/
noncomputable abbrev GroupCoYonedaValue : Type 1 :=
  Σ d : GroupCoYonedaInput, d.2.1
noncomputable abbrev GroupCoYonedaTransport (x : GroupCoYonedaInput) : GroupCoYonedaValue := let f : x.1 ⟶ x.2.1 := (CommGrpCat.coyonedaForget.hom.app (Opposite.op x.1)).app x.2.1 x.2.2.1; ⟨x, f.hom x.2.2.2⟩
noncomputable abbrev GroupCoYonedaDirect (x : GroupCoYonedaInput) : GroupCoYonedaValue := ⟨x,x.2.2.1 x.2.2.2⟩
/-- Marked additive coyoneda map. -/
noncomputable abbrev AddGroupCoYonedaInput : Type 1 :=
  Σ M N : AddCommGrpCat.{0}, (M →+ N) × M
/-- Target point of a additive coyoneda map. -/
noncomputable abbrev AddGroupCoYonedaValue : Type 1 :=
  Σ d : AddGroupCoYonedaInput, d.2.1
noncomputable abbrev AddGroupCoYonedaTransport (x : AddGroupCoYonedaInput) : AddGroupCoYonedaValue := let f : x.1 ⟶ x.2.1 := (AddCommGrpCat.coyonedaForget.hom.app (Opposite.op x.1)).app x.2.1 x.2.2.1; ⟨x, f.hom x.2.2.2⟩
noncomputable abbrev AddGroupCoYonedaDirect (x : AddGroupCoYonedaInput) : AddGroupCoYonedaValue := ⟨x,x.2.2.1 x.2.2.2⟩
end
section
open CategoryTheory
/-- Marked Boolean ring equivalence. -/
noncomputable abbrev MarkedBooleanIso : Type 1 :=
  Σ M N : BoolRing.{0}, (M ≃+* N) × M
/-- Value in the target Boolean ring. -/
noncomputable abbrev MarkedBooleanIsoValue : Type 1 :=
  Σ d : MarkedBooleanIso, d.2.1
noncomputable abbrev MarkedBooleanIsoForward (x : MarkedBooleanIso) : MarkedBooleanIsoValue := ⟨x, (BoolRing.Iso.mk x.2.2.1).hom x.2.2.2⟩
noncomputable abbrev MarkedBooleanIsoRing (x : MarkedBooleanIso) : MarkedBooleanIsoValue := ⟨x, (RingEquiv.toRingCatIso x.2.2.1).hom x.2.2.2⟩
noncomputable abbrev MarkedBooleanIsoAlgebra (x : MarkedBooleanIso) : MarkedBooleanIsoValue := ⟨x, boolRingCatEquivBoolAlg.functor.map (BoolRing.Iso.mk x.2.2.1).hom x.2.2.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A colimit element represented at a chosen stage and a scalar. -/
structure ModuleColimitScalarData (X : Type) [Ring X] where
  J : Type
  [a : SmallCategory J]
  F : J ⥤ ModuleCat.{0} X
  j : J
  z : F.obj j
  r : X
/-- Scaled module colimit representative. -/
noncomputable abbrev ModuleColimitScalarInput (X : Type) [Ring X] : Type 1 :=
  ModuleColimitScalarData X
/-- Additive colimit value. -/
noncomputable abbrev ModuleColimitScalarTarget (X : Type) [Ring X] : Type 1 :=
  Σ d : ModuleColimitScalarData X, letI := d.a; (colimit (d.F ⋙ forget₂ _ AddCommGrpCat) : AddCommGrpCat.{0})
noncomputable abbrev ModuleColimitScalarAction {X : Type} [Ring X] (x : ModuleColimitScalarInput X) : ModuleColimitScalarTarget X := letI := x.a; ⟨x,(ModuleCat.HasColimit.coconePointSMul x.F x.r).hom (colimit.ι (x.F ⋙ forget₂ _ AddCommGrpCat) x.j x.z)⟩
noncomputable abbrev ModuleColimitScalarValue {X : Type} [Ring X] (x : ModuleColimitScalarInput X) : ModuleColimitScalarTarget X := letI := x.a; ⟨x,(ModuleCat.HasColimit.colimitCocone x.F).ι.app x.j (x.r • x.z)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Pointed commutative bialgebra. -/
noncomputable abbrev BialgebraRebundleInput (X : Type) [CommRing X] : Type 1 :=
  Σ M : CommBialgCat.{0} X, (M : Type)
noncomputable abbrev BialgebraRebundleEquiv {X : Type} [CommRing X] (x : BialgebraRebundleInput X) : BialgebraRebundleInput X := let e := CommBialgCat.ofIsoSelf x.1; ⟨x.1, CommBialgCat.isoEquivBialgEquiv (R := X) (X := x.1) (Y := x.1) e x.2⟩
end
section
open CategoryTheory
/-- A point of a ring hom space and a change of source. -/
structure TopologicalRingTransport where
  A : CommRingCat.{0}
  B : CommRingCat.{0}
  R : CommRingCat.{0}
  [t : TopologicalSpace R]
  e : A ≅ B
  f : B ⟶ R
/-- Change of source in a ring hom space. -/
noncomputable abbrev TopologicalRingTransportInput : Type 1 :=
  TopologicalRingTransport
/-- Point of the transformed ring hom space. -/
noncomputable abbrev TopologicalRingTransportValue : Type 1 :=
  Σ d : TopologicalRingTransport, (d.A ⟶ d.R)
noncomputable abbrev TopologicalRingTransportImage (x : TopologicalRingTransportInput) : TopologicalRingTransportValue := letI := x.t; ⟨x, CommRingCat.HomTopology.precompHomeomorph (R := x.R) x.e x.f⟩
noncomputable abbrev TopologicalRingTransportComposite (x : TopologicalRingTransportInput) : TopologicalRingTransportValue := ⟨x,x.e.hom ≫ x.f⟩
end
section
open CategoryTheory
/-- Numbered coxeter matrix. -/
noncomputable abbrev NumberedCoxeterMatrix : Type :=
  Σ n : ℕ, CoxeterMatrix (Fin n)
/-- Coxeter parameter. -/
noncomputable abbrev CoxeterParameter : Type :=
  ℕ
noncomputable abbrev NumberedCoxeterRank (x : NumberedCoxeterMatrix) : ℝ := x.1
noncomputable abbrev CoxeterParameterValue (x : CoxeterParameter) : ℝ := x
noncomputable abbrev CoxeterTypeA (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨x, CoxeterMatrix.A x⟩
noncomputable abbrev CoxeterTypeB (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨x, CoxeterMatrix.B x⟩
noncomputable abbrev CoxeterTypeD (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨x, CoxeterMatrix.D x⟩
noncomputable abbrev CoxeterTypeI (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨2, CoxeterMatrix.I x⟩
noncomputable abbrev CoxeterTypeE6 (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨6, CoxeterMatrix.E₆.reindex (finRotate 6 ^ x)⟩
noncomputable abbrev CoxeterTypeE7 (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨7, CoxeterMatrix.E₇.reindex (finRotate 7 ^ x)⟩
noncomputable abbrev CoxeterTypeE8 (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨8, CoxeterMatrix.E₈.reindex (finRotate 8 ^ x)⟩
noncomputable abbrev CoxeterTypeF4 (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨4, CoxeterMatrix.F₄.reindex (finRotate 4 ^ x)⟩
noncomputable abbrev CoxeterTypeG2 (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨2, CoxeterMatrix.G₂.reindex (finRotate 2 ^ x)⟩
noncomputable abbrev CoxeterTypeH3 (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨3, CoxeterMatrix.H₃.reindex (finRotate 3 ^ x)⟩
noncomputable abbrev CoxeterTypeH4 (x : CoxeterParameter) : NumberedCoxeterMatrix := ⟨4, CoxeterMatrix.H₄.reindex (finRotate 4 ^ x)⟩
end
/-- Rotation datum for a product one tuple. -/
noncomputable abbrev ProductOneRotation (G : Type) [Group G] : Type :=
  Σ n : ℕ, Equiv.Perm.vectorsProdEqOne G n × ℕ
noncomputable abbrev ProductOneRotationRotate {G : Type} [Group G] (x : ProductOneRotation G) : ProductOneRotation G := ⟨x.1, Equiv.Perm.VectorsProdEqOne.rotate x.2.1 x.2.2, x.2.2⟩
noncomputable abbrev ProductOneRotationDouble {G : Type} [Group G] (x : ProductOneRotation G) : ProductOneRotation G := ⟨x.1,x.2.1,x.2.2+x.2.2⟩
section
open CategoryTheory
/-- Numbered permutation. -/
noncomputable abbrev OrdinalCyclePermutation : Type :=
  Σ n : ℕ, Equiv.Perm (Fin n)
/-- Cycle partition. -/
noncomputable abbrev CyclePartitionData : Type :=
  Σ n : ℕ, Nat.Partition n
/-- Multiset of cycle lengths. -/
noncomputable abbrev CycleMultisetData : Type :=
  Multiset ℕ
noncomputable abbrev OrdinalCyclePartition (x : OrdinalCyclePermutation) : CyclePartitionData := ⟨_, Equiv.Perm.partition x.2⟩
noncomputable abbrev OrdinalCycleLargeParts (x : CyclePartitionData) : CycleMultisetData := x.2.parts.filter (fun n => 2 ≤ n)
noncomputable abbrev OrdinalCycleType (x : OrdinalCyclePermutation) : CycleMultisetData := x.2.cycleType
end
/-- Pair of normal subgroups of finite index. -/
noncomputable abbrev PairedFiniteIndexNormalSubgroup (G : Type) [Group G] : Type :=
  FiniteIndexNormalSubgroup G × FiniteIndexNormalSubgroup G
noncomputable abbrev PairedFiniteIndexNormalSubgroupIntersection {G : Type} [Group G] (x : PairedFiniteIndexNormalSubgroup G) : FiniteIndexNormalSubgroup G := letI := Subgroup.normal_inf_normal x.1.toSubgroup x.2.toSubgroup; FiniteIndexNormalSubgroup.ofSubgroup (x.1.toSubgroup ⊓ x.2.toSubgroup)
noncomputable abbrev PairedFiniteIndexNormalSubgroupMeet {G : Type} [Group G] (x : PairedFiniteIndexNormalSubgroup G) : FiniteIndexNormalSubgroup G := x.1 ⊓ x.2
/-- Pair of normal additive subgroups of finite index. -/
noncomputable abbrev PairedFiniteIndexNormalAddSubgroup (G : Type) [AddGroup G] : Type :=
  FiniteIndexNormalAddSubgroup G × FiniteIndexNormalAddSubgroup G
noncomputable abbrev PairedFiniteIndexNormalAddSubgroupIntersection {G : Type} [AddGroup G] (x : PairedFiniteIndexNormalAddSubgroup G) : FiniteIndexNormalAddSubgroup G := letI := AddSubgroup.normal_inf_normal x.1.toAddSubgroup x.2.toAddSubgroup; FiniteIndexNormalAddSubgroup.ofAddSubgroup (x.1.toAddSubgroup ⊓ x.2.toAddSubgroup)
noncomputable abbrev PairedFiniteIndexNormalAddSubgroupMeet {G : Type} [AddGroup G] (x : PairedFiniteIndexNormalAddSubgroup G) : FiniteIndexNormalAddSubgroup G := x.1 ⊓ x.2
/-- A configuration indexed by an arbitrary set with a marked index. -/
structure MulMarkedConfigurationData (G : Type) [Group G] where
  X : Type
  [a : MulAction G X]
  I : Type
  f : I ↪ X
  i : I
/-- Marked configuration for a multiplicative action. -/
noncomputable abbrev MulMarkedConfiguration (G : Type) [Group G] : Type 1 :=
  MulMarkedConfigurationData G
/-- Point of a multiplicative configuration. -/
noncomputable abbrev MulMarkedConfigurationPoint (G : Type) [Group G] : Type 1 :=
  Σ d : MulMarkedConfiguration G, d.X
noncomputable abbrev MulMarkedConfigurationRestrict {G : Type} [Group G] (x : MulMarkedConfiguration G) : MulMarkedConfigurationPoint G := letI := x.a; ⟨x, MulActionHom.oneEmbeddingMap (G := G) (one := Unit) (α := x.X) (MulActionHom.embMap G x.X (⟨fun _ : Unit => x.i, Function.injective_of_subsingleton _⟩ : Unit ↪ x.I) x.f)⟩
noncomputable abbrev MulMarkedConfigurationEvaluate {G : Type} [Group G] (x : MulMarkedConfiguration G) : MulMarkedConfigurationPoint G := letI := x.a; ⟨x, Pi.evalMulActionHom (M := G) (X := fun _ : x.I => x.X) x.i x.f⟩
/-- A configuration indexed by an arbitrary set with a marked index. -/
structure AddMarkedConfigurationData (G : Type) [AddGroup G] where
  X : Type
  [a : AddAction G X]
  I : Type
  f : I ↪ X
  i : I
/-- Marked configuration for an additive action. -/
noncomputable abbrev AddMarkedConfiguration (G : Type) [AddGroup G] : Type 1 :=
  AddMarkedConfigurationData G
/-- Point of an additive configuration. -/
noncomputable abbrev AddMarkedConfigurationPoint (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddMarkedConfiguration G, d.X
noncomputable abbrev AddMarkedConfigurationRestrict {G : Type} [AddGroup G] (x : AddMarkedConfiguration G) : AddMarkedConfigurationPoint G := letI := x.a; ⟨x, AddActionHom.zeroEmbeddingMap (G := G) (zero := Unit) (α := x.X) (AddActionHom.embMap G x.X (⟨fun _ : Unit => x.i, Function.injective_of_subsingleton _⟩ : Unit ↪ x.I) x.f)⟩
noncomputable abbrev AddMarkedConfigurationEvaluate {G : Type} [AddGroup G] (x : AddMarkedConfiguration G) : AddMarkedConfigurationPoint G := letI := x.a; ⟨x, Pi.evalAddActionHom (M := G) (X := fun _ : x.I => x.X) x.i x.f⟩
section
open CategoryTheory
/-- Centralizer unit pair. -/
noncomputable abbrev CentralizerUnitPair (M : Type) [Monoid M] : Type :=
  Σ u : Mˣ, (Submonoid.centralizer ({↑u} : Set M))ˣ
/-- Conjugation stabilizer pair. -/
noncomputable abbrev ConjugationUnitPair (M : Type) [Monoid M] : Type :=
  Σ u : Mˣ, MulAction.stabilizer (ConjAct Mˣ) u
noncomputable abbrev CentralizerToStabilizerPair {M : Type} [Monoid M] (x : CentralizerUnitPair M) : ConjugationUnitPair M := ⟨x.1, unitsCentralizerEquiv M x.1 x.2⟩
noncomputable abbrev StabilizerToCentralizerPair {M : Type} [Monoid M] (x : ConjugationUnitPair M) : CentralizerUnitPair M := ⟨x.1, (unitsCentralizerEquiv M x.1).symm x.2⟩
end
section
open CategoryTheory
/-- A localization, a compatible homomorphism and a marked source element. -/
structure ZeroLocalizationTest where
  M : Type
  N : Type
  P : Type
  [m : CommMonoidWithZero M]
  [n : CommMonoidWithZero N]
  [p : CommMonoidWithZero P]
  S : Submonoid M
  f : Submonoid.LocalizationMap S N
  g : M →*₀ P
  hg : ∀ s : S, IsUnit (g s)
  a : M
/-- Marked localization diagram preserving zero. -/
noncomputable abbrev ZeroLocalizationInput : Type 1 :=
  ZeroLocalizationTest
/-- Target point of a localization diagram preserving zero. -/
noncomputable abbrev ZeroLocalizationValue : Type 1 :=
  Σ d : ZeroLocalizationTest, d.P
noncomputable abbrev ZeroLocalizationLiftValue (x : ZeroLocalizationInput) : ZeroLocalizationValue := letI := x.m; letI := x.n; letI := x.p; ⟨x,Submonoid.LocalizationMap.lift₀ x.f x.g x.hg (x.f x.a)⟩
noncomputable abbrev ZeroLocalizationDirectValue (x : ZeroLocalizationInput) : ZeroLocalizationValue := letI := x.m; letI := x.n; letI := x.p; ⟨x,x.g x.a⟩
end
section
open CategoryTheory
/-- A point, an acting element and commuting actions. -/
structure MulCommutingActionData where
  X : Type
  M : Type
  N : Type
  [a : AddMonoid X]
  [m : Monoid M]
  [f : DistribSMul N X]
  [g : DistribMulAction M X]
  [c : SMulCommClass N M X]
  n : N
  x : X
/-- Marked pair of commuting scalar actions. -/
noncomputable abbrev MulCommutingActionInput : Type 1 :=
  MulCommutingActionData
/-- Point of a commuting scalar diagram. -/
noncomputable abbrev MulCommutingActionPoint : Type 1 :=
  Σ d : MulCommutingActionData, d.X
noncomputable abbrev MulCommutingActionEquivariant (x : MulCommutingActionInput) : MulCommutingActionPoint := letI := x.a; letI := x.m; letI := x.f; letI := x.g; letI := x.c; ⟨x, SMulCommClass.toMulActionHom x.M x.X x.n x.x⟩
noncomputable abbrev MulCommutingActionDirect (x : MulCommutingActionInput) : MulCommutingActionPoint := letI := x.a; letI := x.m; letI := x.f; letI := x.g; letI := x.c; ⟨x, x.n • x.x⟩
noncomputable abbrev MulCommutingActionAdditive (x : MulCommutingActionInput) : MulCommutingActionPoint := letI := x.a; letI := x.m; letI := x.f; letI := x.g; letI := x.c; ⟨x, SMulCommClass.toDistribMulActionHom x.M x.X x.n x.x⟩
/-- A point, an acting element and commuting actions. -/
structure AddCommutingActionData where
  X : Type
  M : Type
  N : Type
  [f : VAdd N X]
  [g : VAdd M X]
  [c : VAddCommClass N M X]
  n : N
  x : X
/-- Marked pair of commuting translation actions. -/
noncomputable abbrev AddCommutingActionInput : Type 1 :=
  AddCommutingActionData
/-- Point of a commuting translation diagram. -/
noncomputable abbrev AddCommutingActionPoint : Type 1 :=
  Σ d : AddCommutingActionData, d.X
noncomputable abbrev AddCommutingActionEquivariant (x : AddCommutingActionInput) : AddCommutingActionPoint := letI := x.f; letI := x.g; letI := x.c; ⟨x, VAddCommClass.toAddActionHom x.M x.X x.n x.x⟩
noncomputable abbrev AddCommutingActionDirect (x : AddCommutingActionInput) : AddCommutingActionPoint := letI := x.f; letI := x.g; letI := x.c; ⟨x, x.n +ᵥ x.x⟩
end
section
open CategoryTheory
/-- A generating system with surjective changes of group and index set. -/
structure GroupGeneratorTransportData where
  G : Type
  H : Type
  [g : Group G]
  [h : Group H]
  I : Type
  J : Type
  e : J → I
  he : Function.Surjective e
  f : G →* H
  hf : Function.Surjective f
  P : Group.Generators G I
/-- Transport diagram for group generators. -/
noncomputable abbrev GeneratorTransportInput : Type 1 :=
  GroupGeneratorTransportData
/-- Transported generating system. -/
noncomputable abbrev GeneratorTransportTarget : Type 1 :=
  Σ d : GroupGeneratorTransportData, letI := d.h; Group.Generators d.H d.J
noncomputable abbrev GeneratorTransportMapReindex (x : GeneratorTransportInput) : GeneratorTransportTarget := letI := x.g; letI := x.h; ⟨x,Group.Generators.reindex (Group.Generators.map x.P x.f x.hf) x.he⟩
noncomputable abbrev GeneratorTransportReindexMap (x : GeneratorTransportInput) : GeneratorTransportTarget := letI := x.g; letI := x.h; ⟨x,Group.Generators.map (Group.Generators.reindex x.P x.he) x.f x.hf⟩
end
/-- A point outside a set given by insertion at a marked point. -/
structure MulPuncturedFixingData (G : Type) [Group G] where
  X : Type
  [a : MulAction G X]
  i : X
  s : Set (SubMulAction.ofStabilizer G i)
  y : SubMulAction.ofFixingSubgroup G (insert i (Subtype.val '' s))
/-- Point outside a marked set for a multiplicative action. -/
noncomputable abbrev MulPuncturedFixing (G : Type) [Group G] : Type 1 :=
  MulPuncturedFixingData G
/-- Point in the ambient multiplicative action. -/
noncomputable abbrev MulPuncturedFixingPoint (G : Type) [Group G] : Type 1 :=
  Σ d : MulPuncturedFixing G, d.X
noncomputable abbrev MulPuncturedFixingInsert {G : Type} [Group G] (x : MulPuncturedFixing G) : MulPuncturedFixingPoint G := letI := x.a; ⟨x, (SubMulAction.ofFixingSubgroup_insert_map x.i x.s x.y).val.val⟩
noncomputable abbrev MulPuncturedFixingInclude {G : Type} [Group G] (x : MulPuncturedFixing G) : MulPuncturedFixingPoint G := letI := x.a; ⟨x, (SubMulAction.ofFixingSubgroup_of_inclusion G (Set.subset_insert x.i (Subtype.val '' x.s)) x.y).val⟩
/-- A point outside a set given by insertion at a marked point. -/
structure AddPuncturedFixingData (G : Type) [AddGroup G] where
  X : Type
  [a : AddAction G X]
  i : X
  s : Set (SubAddAction.ofStabilizer G i)
  y : SubAddAction.ofFixingAddSubgroup G (insert i (Subtype.val '' s))
/-- Point outside a marked set for an additive action. -/
noncomputable abbrev AddPuncturedFixing (G : Type) [AddGroup G] : Type 1 :=
  AddPuncturedFixingData G
/-- Point in the ambient additive action. -/
noncomputable abbrev AddPuncturedFixingPoint (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddPuncturedFixing G, d.X
noncomputable abbrev AddPuncturedFixingInsert {G : Type} [AddGroup G] (x : AddPuncturedFixing G) : AddPuncturedFixingPoint G := letI := x.a; ⟨x, (SubAddAction.ofFixingAddSubgroup_insert_map x.i x.s x.y).val.val⟩
noncomputable abbrev AddPuncturedFixingInclude {G : Type} [AddGroup G] (x : AddPuncturedFixing G) : AddPuncturedFixingPoint G := letI := x.a; ⟨x, (SubAddAction.ofFixingAddSubgroup_of_inclusion G (Set.subset_insert x.i (Subtype.val '' x.s)) x.y).val⟩
/-- Representative of a multiplicative left coset. -/
noncomputable abbrev MulMarkedCoset (G : Type) [Group G] : Type :=
  Subgroup G × G
/-- Subgroup orbit for the multiplicative regular action. -/
noncomputable abbrev MulMarkedCosetOrbit (G : Type) [Group G] : Type :=
  Σ H : Subgroup G, MulAction.orbitRel.Quotient H G
noncomputable abbrev MulMarkedCosetViaCoset {G : Type} [Group G] (x : MulMarkedCoset G) : MulMarkedCosetOrbit G := ⟨x.1, (MulAction.equivSubgroupOrbitsQuotientGroup (1 : G) x.1).symm (MulActionHom.toQuotient x.1 x.2)⟩
noncomputable abbrev MulMarkedCosetDirect {G : Type} [Group G] (x : MulMarkedCoset G) : MulMarkedCosetOrbit G := ⟨x.1, Quotient.mk (MulAction.orbitRel x.1 G) (x.2⁻¹)⟩
/-- Representative of an additive left coset. -/
noncomputable abbrev AddMarkedCoset (G : Type) [AddGroup G] : Type :=
  AddSubgroup G × G
/-- Subgroup orbit for the additive regular action. -/
noncomputable abbrev AddMarkedCosetOrbit (G : Type) [AddGroup G] : Type :=
  Σ H : AddSubgroup G, AddAction.orbitRel.Quotient H G
noncomputable abbrev AddMarkedCosetViaCoset {G : Type} [AddGroup G] (x : AddMarkedCoset G) : AddMarkedCosetOrbit G := ⟨x.1, (AddAction.equivAddSubgroupOrbitsQuotientAddGroup (0 : G) x.1).symm (x.2 : G ⧸ x.1)⟩
noncomputable abbrev AddMarkedCosetDirect {G : Type} [AddGroup G] (x : AddMarkedCoset G) : AddMarkedCosetOrbit G := ⟨x.1, Quotient.mk (AddAction.orbitRel x.1 G) (-x.2)⟩
section
open AddAction
/-- A subgroup acting on a set by restriction. -/
structure AdditiveRefinementBase where
  G : Type
  X : Type
  [g : AddGroup G]
  [a : AddAction G X]
  H : AddSubgroup G
/-- Orbit of a restricted additive action. -/
noncomputable abbrev AdditiveRefinementOrbit : Type 1 :=
  Σ d : AdditiveRefinementBase, letI := d.g; letI := d.a; orbitRel.Quotient d.H d.X
/-- Nested additive orbit. -/
noncomputable abbrev AdditiveRefinementNested : Type 1 :=
  Σ d : AdditiveRefinementBase, letI := d.g; letI := d.a; Σ ω : orbitRel.Quotient d.G d.X, orbitRel.Quotient d.H (orbitRel.Quotient.orbit ω)
/-- Additive orbit fiber class. -/
noncomputable abbrev AdditiveRefinementFiber : Type 1 :=
  Σ d : AdditiveRefinementBase, letI := d.g; letI := d.a; Σ ω : orbitRel.Quotient d.G d.X, Quotient ((orbitRel d.H d.X).comap (Subtype.val : Quotient.mk (orbitRel d.G d.X) ⁻¹' {ω} → d.X))
noncomputable abbrev AdditiveRefinementNest (x : AdditiveRefinementOrbit) : AdditiveRefinementNested := letI := x.1.g; letI := x.1.a; ⟨x.1, AddAction.equivAddSubgroupOrbits x.1.X x.1.H x.2⟩
noncomputable abbrev AdditiveRefinementFlatten (x : AdditiveRefinementNested) : AdditiveRefinementOrbit := letI := x.1.g; letI := x.1.a; ⟨x.1, (AddAction.equivAddSubgroupOrbits x.1.X x.1.H).symm x.2⟩
noncomputable abbrev AdditiveRefinementClass (x : AdditiveRefinementNested) : AdditiveRefinementFiber := letI := x.1.g; letI := x.1.a; ⟨x.1,x.2.1,AddAction.equivAddSubgroupOrbitsSetoidComap x.1.H x.2.1 x.2.2⟩
noncomputable abbrev AdditiveRefinementRecover (x : AdditiveRefinementFiber) : AdditiveRefinementNested := letI := x.1.g; letI := x.1.a; ⟨x.1,x.2.1,(AddAction.equivAddSubgroupOrbitsSetoidComap x.1.H x.2.1).symm x.2.2⟩
end
section
open CategoryTheory
/-- A map whose fibers are permuted independently. -/
structure FiberwisePermutationBase where
  X : Type
  Y : Type
  f : X → Y
/-- Permutation preserving a map. -/
noncomputable abbrev FiberwisePermutationInput : Type 1 :=
  Σ d : FiberwisePermutationBase, (MulAction.stabilizer (DomMulAct (Equiv.Perm d.X)) d.f)ᵐᵒᵖ
/-- System of fiber permutations. -/
noncomputable abbrev FiberwisePermutationOutput : Type 1 :=
  Σ d : FiberwisePermutationBase, ∀ y, Equiv.Perm {x // d.f x = y}
noncomputable abbrev FiberwisePermutationRestrict (x : FiberwisePermutationInput) : FiberwisePermutationOutput := ⟨x.1, DomMulAct.stabilizerMulEquiv x.1.f x.2⟩
noncomputable abbrev FiberwisePermutationAssemble (x : FiberwisePermutationOutput) : FiberwisePermutationInput := ⟨x.1, (DomMulAct.stabilizerMulEquiv x.1.f).symm x.2⟩
end
section
open MulAction
/-- A subgroup acting on a set by restriction. -/
structure MultiplicativeRefinementBase where
  G : Type
  X : Type
  [g : Group G]
  [a : MulAction G X]
  H : Subgroup G
/-- Orbit of a restricted multiplicative action. -/
noncomputable abbrev MultiplicativeRefinementOrbit : Type 1 :=
  Σ d : MultiplicativeRefinementBase, letI := d.g; letI := d.a; orbitRel.Quotient d.H d.X
/-- Nested multiplicative orbit. -/
noncomputable abbrev MultiplicativeRefinementNested : Type 1 :=
  Σ d : MultiplicativeRefinementBase, letI := d.g; letI := d.a; Σ ω : orbitRel.Quotient d.G d.X, orbitRel.Quotient d.H (orbitRel.Quotient.orbit ω)
/-- Multiplicative orbit fiber class. -/
noncomputable abbrev MultiplicativeRefinementFiber : Type 1 :=
  Σ d : MultiplicativeRefinementBase, letI := d.g; letI := d.a; Σ ω : orbitRel.Quotient d.G d.X, Quotient ((orbitRel d.H d.X).comap (Subtype.val : Quotient.mk (orbitRel d.G d.X) ⁻¹' {ω} → d.X))
noncomputable abbrev MultiplicativeRefinementNest (x : MultiplicativeRefinementOrbit) : MultiplicativeRefinementNested := letI := x.1.g; letI := x.1.a; ⟨x.1, MulAction.equivSubgroupOrbits x.1.X x.1.H x.2⟩
noncomputable abbrev MultiplicativeRefinementFlatten (x : MultiplicativeRefinementNested) : MultiplicativeRefinementOrbit := letI := x.1.g; letI := x.1.a; ⟨x.1, (MulAction.equivSubgroupOrbits x.1.X x.1.H).symm x.2⟩
noncomputable abbrev MultiplicativeRefinementClass (x : MultiplicativeRefinementNested) : MultiplicativeRefinementFiber := letI := x.1.g; letI := x.1.a; ⟨x.1,x.2.1,MulAction.equivSubgroupOrbitsSetoidComap x.1.H x.2.1 x.2.2⟩
noncomputable abbrev MultiplicativeRefinementRecover (x : MultiplicativeRefinementFiber) : MultiplicativeRefinementNested := letI := x.1.g; letI := x.1.a; ⟨x.1,x.2.1,(MulAction.equivSubgroupOrbitsSetoidComap x.1.H x.2.1).symm x.2.2⟩
end
/-- Product one tuple. -/
noncomputable abbrev ProductOneIndexedTuple (G : Type) [Group G] : Type :=
  Σ n : ℕ, Equiv.Perm.vectorsProdEqOne G n
/-- Prefix for a product one tuple. -/
noncomputable abbrev ProductOneIndexedTuplePrefix (G : Type) [Group G] : Type :=
  Σ n : ℕ, List.Vector G (n - 1)
noncomputable abbrev ProductOneIndexedTupleDrop {G : Type} [Group G] (x : ProductOneIndexedTuple G) : ProductOneIndexedTuplePrefix G := ⟨x.1,Equiv.Perm.VectorsProdEqOne.equivVector G x.1 x.2⟩
noncomputable abbrev ProductOneIndexedTupleRecover {G : Type} [Group G] (x : ProductOneIndexedTuplePrefix G) : ProductOneIndexedTuple G := ⟨x.1,(Equiv.Perm.VectorsProdEqOne.equivVector G x.1).symm x.2⟩
section
open scoped Pointwise
/-- A subset of prescribed cardinality in a group action. -/
structure MulUniformSubsetData (G : Type) [Group G] where
  X : Type
  [a : MulAction G X]
  n : ℕ
  s : Set.powersetCard X n
/-- Finite subset for a multiplicative action. -/
noncomputable abbrev MulUniformSubset (G : Type) [Group G] : Type 1 :=
  MulUniformSubsetData G
/-- Ambient finite subset for a multiplicative action. -/
noncomputable abbrev MulUniformSubsetOutput (G : Type) [Group G] : Type 1 :=
  Σ d : MulUniformSubset G, Finset d.X
noncomputable abbrev MulUniformSubsetEmbed {G : Type} [Group G] (x : MulUniformSubset G) : MulUniformSubsetOutput G := letI := x.a; letI := Classical.decEq x.X; ⟨x,SubMulAction.SMulMemClass.subtype (R := G) (Set.powersetCard.subMulAction G x.X x.n) x.s⟩
noncomputable abbrev MulUniformSubsetUnderlying {G : Type} [Group G] (x : MulUniformSubset G) : MulUniformSubsetOutput G := ⟨x,x.s.val⟩
/-- A subset of prescribed cardinality in a group action. -/
structure AddUniformSubsetData (G : Type) [AddGroup G] where
  X : Type
  [a : AddAction G X]
  n : ℕ
  s : Set.powersetCard X n
/-- Finite subset for an additive action. -/
noncomputable abbrev AddUniformSubset (G : Type) [AddGroup G] : Type 1 :=
  AddUniformSubsetData G
/-- Ambient finite subset for an additive action. -/
noncomputable abbrev AddUniformSubsetOutput (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddUniformSubset G, Finset d.X
noncomputable abbrev AddUniformSubsetEmbed {G : Type} [AddGroup G] (x : AddUniformSubset G) : AddUniformSubsetOutput G := letI := x.a; letI := Classical.decEq x.X; ⟨x,SubAddAction.SMulMemClass.subtype (R := G) (Set.powersetCard.subAddAction G x.X x.n) x.s⟩
noncomputable abbrev AddUniformSubsetUnderlying {G : Type} [AddGroup G] (x : AddUniformSubset G) : AddUniformSubsetOutput G := ⟨x,x.s.val⟩
end
section
open CategoryTheory
/-- A finite generating set and a specified description of its closure. -/
structure MulFiniteGenerationData where
  X : Type
  R : Type
  [a : SMul R X]
  s : Finset X
  C : Set X
  h : C = ↑(SubMulAction.closure R (s : Set X))
/-- Finite presentation of a stable set under scalar action. -/
noncomputable abbrev MulFiniteGenerationInput : Type 1 :=
  MulFiniteGenerationData
/-- Finitely generated scalar subaction. -/
noncomputable abbrev MulFiniteGenerationOutput : Type 1 :=
  Σ d : MulFiniteGenerationData, letI := d.a; {P : SubMulAction d.R d.X // SubMulAction.FG P}
noncomputable abbrev MulFiniteGenerationTransport (x : MulFiniteGenerationInput) : MulFiniteGenerationOutput := letI := x.a; let P := SubMulAction.closure x.R (x.s : Set x.X); ⟨x, SubMulAction.copy P x.C x.h, ⟨x.s, x.s.finite_toSet, SubMulAction.copy_eq P x.C x.h⟩⟩
noncomputable abbrev MulFiniteGenerationClosure (x : MulFiniteGenerationInput) : MulFiniteGenerationOutput := letI := x.a; let P := SubMulAction.closure x.R (x.s : Set x.X); ⟨x, P, ⟨x.s, x.s.finite_toSet, rfl⟩⟩
/-- A finite generating set and a specified description of its closure. -/
structure AddFiniteGenerationData where
  X : Type
  R : Type
  [a : VAdd R X]
  s : Finset X
  C : Set X
  h : C = ↑(SubAddAction.closure R (s : Set X))
/-- Finite presentation of a stable set under translation action. -/
noncomputable abbrev AddFiniteGenerationInput : Type 1 :=
  AddFiniteGenerationData
/-- Finitely generated translation subaction. -/
noncomputable abbrev AddFiniteGenerationOutput : Type 1 :=
  Σ d : AddFiniteGenerationData, letI := d.a; {P : SubAddAction d.R d.X // SubAddAction.FG P}
noncomputable abbrev AddFiniteGenerationTransport (x : AddFiniteGenerationInput) : AddFiniteGenerationOutput := letI := x.a; let P := SubAddAction.closure x.R (x.s : Set x.X); ⟨x, SubAddAction.copy P x.C x.h, ⟨x.s, x.s.finite_toSet, SubAddAction.copy_eq P x.C x.h⟩⟩
noncomputable abbrev AddFiniteGenerationClosure (x : AddFiniteGenerationInput) : AddFiniteGenerationOutput := letI := x.a; let P := SubAddAction.closure x.R (x.s : Set x.X); ⟨x, P, ⟨x.s, x.s.finite_toSet, rfl⟩⟩
end
/-- Sylow parameter datum. -/
noncomputable abbrev PositiveSylowData (G : Type) [Group G] : Type :=
  Σ p : {n : ℕ // n ≠ 0}, Sylow p.1 G
/-- Sylow datum at the radical. -/
noncomputable abbrev PositiveSylowDataRadical (G : Type) [Group G] : Type :=
  Σ p : {n : ℕ // n ≠ 0}, Sylow (p.1.primeFactors.prod id) G
noncomputable abbrev PositiveSylowDataReduce {G : Type} [Group G] (x : PositiveSylowData G) : PositiveSylowDataRadical G := ⟨x.1,Sylow.equivProdPrimeFactors x.1.2 x.2⟩
noncomputable abbrev PositiveSylowDataRestore {G : Type} [Group G] (x : PositiveSylowDataRadical G) : PositiveSylowData G := ⟨x.1,(Sylow.equivProdPrimeFactors x.1.2).symm x.2⟩
/-- Pair of sylow subgroups at a common prime. -/
noncomputable abbrev SylowNormalizerPair (G : Type) [Group G] [Finite G] : Type :=
  Σ p : Nat.Primes, Sylow p.1 G × Sylow p.1 G
/-- Based sylow normalizer coset. -/
noncomputable abbrev SylowNormalizerPairCoset (G : Type) [Group G] [Finite G] : Type :=
  Σ p : Nat.Primes, Σ P : Sylow p.1 G, G ⧸ Subgroup.normalizer (P : Set G)
noncomputable abbrev SylowNormalizerPairReduce {G : Type} [Group G] [Finite G] (x : SylowNormalizerPair G) : SylowNormalizerPairCoset G := letI : Fact x.1.1.Prime := ⟨x.1.2⟩; ⟨x.1,x.2.1,Sylow.equivQuotientNormalizer x.2.1 x.2.2⟩
noncomputable abbrev SylowNormalizerPairRestore {G : Type} [Group G] [Finite G] (x : SylowNormalizerPairCoset G) : SylowNormalizerPair G := letI : Fact x.1.1.Prime := ⟨x.1.2⟩; ⟨x.1,x.2.1,(Sylow.equivQuotientNormalizer x.2.1).symm x.2.2⟩
/-- Normal sylow product element. -/
noncomputable abbrev NormalSylowElement (G : Type) [Group G] [Finite G] : Type :=
  {_x : G // ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p G), P.Normal}
/-- Normal sylow coordinate system. -/
noncomputable abbrev NormalSylowElementCoordinates (G : Type) [Group G] [Finite G] : Type :=
  {_x : (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p G, P) // ∀ {p : ℕ} [Fact p.Prime] (P : Sylow p G), P.Normal}
noncomputable abbrev NormalSylowElementDecompose {G : Type} [Group G] [Finite G] (x : NormalSylowElement G) : NormalSylowElementCoordinates G := ⟨(Sylow.directProductOfNormal x.2).symm x.1,x.2⟩
noncomputable abbrev NormalSylowElementCompose {G : Type} [Group G] [Finite G] (x : NormalSylowElementCoordinates G) : NormalSylowElement G := ⟨Sylow.directProductOfNormal x.2 x.1,x.2⟩
/-- Source point for sylow transport. -/
noncomputable abbrev MarkedSylowTransport (G : Type) [Group G] [Finite G] : Type :=
  Σ p : Nat.Primes, Σ d : Sylow p.1 G × Sylow p.1 G, d.1
/-- Target point for sylow transport. -/
noncomputable abbrev MarkedSylowTransportTarget (G : Type) [Group G] [Finite G] : Type :=
  Σ p : Nat.Primes, Σ d : Sylow p.1 G × Sylow p.1 G, d.2
noncomputable abbrev MarkedSylowTransportForward {G : Type} [Group G] [Finite G] (x : MarkedSylowTransport G) : MarkedSylowTransportTarget G := letI : Fact x.1.1.Prime := ⟨x.1.2⟩; ⟨x.1,x.2.1,Sylow.equiv x.2.1.1 x.2.1.2 x.2.2⟩
noncomputable abbrev MarkedSylowTransportBackward {G : Type} [Group G] [Finite G] (x : MarkedSylowTransportTarget G) : MarkedSylowTransport G := letI : Fact x.1.1.Prime := ⟨x.1.2⟩; ⟨x.1,x.2.1,(Sylow.equiv x.2.1.1 x.2.1.2).symm x.2.2⟩
section
open CategoryTheory
/-- Word in a free group. -/
noncomputable abbrev FreeGroupAlphabetWord : Type 1 :=
  Σ I : Type, FreeGroup I
/-- Word in a free product of infinite cyclic groups. -/
noncomputable abbrev FreeRankOneProduct : Type 1 :=
  Σ I : Type, Monoid.CoprodI (fun _ : I => FreeGroup Unit)
noncomputable abbrev FreeRankOneSplit (x : FreeGroupAlphabetWord) : FreeRankOneProduct := ⟨x.1,freeGroupEquivCoprodI x.2⟩
noncomputable abbrev FreeRankOneJoin (x : FreeRankOneProduct) : FreeGroupAlphabetWord := ⟨x.1,freeGroupEquivCoprodI.symm x.2⟩
end
section
open CategoryTheory
/-- A defining relation for a coproduct of monoids. -/
structure MonoidCoproductRelationData where
  I : Type
  M : I → Type
  [m : ∀ i, Monoid (M i)]
  u : FreeMonoid (Σ i, M i)
  v : FreeMonoid (Σ i, M i)
  h : Monoid.CoprodI.Rel M u v
/-- Defining relation for a monoid coproduct. -/
noncomputable abbrev MonoidCoproductRelation : Type 1 :=
  MonoidCoproductRelationData
/-- Class of a side of a coproduct relation. -/
noncomputable abbrev MonoidCoproductRelationClass : Type 1 :=
  Σ d : MonoidCoproductRelationData, letI := d.m; Monoid.CoprodI d.M
noncomputable abbrev MonoidCoproductRelationLeft (x : MonoidCoproductRelation) : MonoidCoproductRelationClass := letI := x.m; ⟨x, Con.mk' (conGen (Monoid.CoprodI.Rel x.M)) x.u⟩
noncomputable abbrev MonoidCoproductRelationRight (x : MonoidCoproductRelation) : MonoidCoproductRelationClass := letI := x.m; ⟨x, Con.mk' (conGen (Monoid.CoprodI.Rel x.M)) x.v⟩
end
section
open CategoryTheory
/-- A family of groups each with its own specified free basis. -/
structure BasedGroupDiagram where
  I : Type
  G : I → Type
  X : I → Type
  [g : ∀ i, Group (G i)]
  B : ∀ i, FreeGroupBasis (X i) (G i)
/-- Based free product word. -/
noncomputable abbrev BasedGroupCoprodInput : Type 1 :=
  Σ d : BasedGroupDiagram, letI := d.g; Monoid.CoprodI d.G
/-- Word on the disjoint union of the bases. -/
noncomputable abbrev BasedGroupCoprodOutput : Type 1 :=
  Σ d : BasedGroupDiagram, FreeGroup (Σ i, d.X i)
noncomputable abbrev BasedGroupCoprodRepr (x : BasedGroupCoprodInput) : BasedGroupCoprodOutput := letI := x.1.g; let B := Monoid.CoprodI.FreeGroupBasis.coprodI x.1.B; ⟨x.1,B.repr x.2⟩
noncomputable abbrev BasedGroupCoprodEval (x : BasedGroupCoprodOutput) : BasedGroupCoprodInput := letI := x.1.g; let B := Monoid.CoprodI.FreeGroupBasis.coprodI x.1.B; ⟨x.1,B.repr.symm x.2⟩
end
section
open CategoryTheory
/-- A group equipped with a presentation. -/
structure GroupPresentationCarrier where
  G : Type
  [g : Group G]
  I : Type
  P : Group.Presentation G I
/-- Point of a presented group. -/
noncomputable abbrev GroupPresentationPoint : Type 1 :=
  Σ d : GroupPresentationCarrier, d.G
/-- Class for the given presentation. -/
noncomputable abbrev GroupPresentationClass : Type 1 :=
  Σ d : GroupPresentationCarrier, letI := d.g; PresentedGroup d.P.rel
noncomputable abbrev GroupPresentationEncode (x : GroupPresentationPoint) : GroupPresentationClass := letI := x.1.g; ⟨x.1,(Group.Presentation.presentedGroupEquiv x.1.P).symm x.2⟩
noncomputable abbrev GroupPresentationDecode (x : GroupPresentationClass) : GroupPresentationPoint := letI := x.1.g; ⟨x.1,Group.Presentation.presentedGroupEquiv x.1.P x.2⟩
end
section
open CategoryTheory
/-- A word and a homomorphism carrying the source relators into the target relators. -/
structure RelatorPreservingInput where
  I : Type
  J : Type
  S : Set (FreeGroup I)
  T : Set (FreeGroup J)
  f : FreeGroup I →* FreeGroup J
  h : S.MapsTo f T
  w : FreeGroup I
/-- Word for a relator preserving homomorphism. -/
noncomputable abbrev RelatorPreservingWord : Type 1 :=
  RelatorPreservingInput
/-- Target class for a relator preserving homomorphism. -/
noncomputable abbrev RelatorPreservingClass : Type 1 :=
  Σ d : RelatorPreservingInput, PresentedGroup d.T
noncomputable abbrev RelatorPreservingInduced (x : RelatorPreservingWord) : RelatorPreservingClass := ⟨x,PresentedGroup.map x.f x.h (PresentedGroup.mk x.S x.w)⟩
noncomputable abbrev RelatorPreservingDirect (x : RelatorPreservingWord) : RelatorPreservingClass := ⟨x,PresentedGroup.mk x.T (x.f x.w)⟩
end
section
open CategoryTheory
/-- Two sets of relators, each with its own generator type. -/
structure FreePresentationPair where
  I : Type
  J : Type
  S : Set (FreeGroup I)
  T : Set (FreeGroup J)
/-- Class in a combined group presentation. -/
noncomputable abbrev FreePresentationUnion : Type 1 :=
  Σ d : FreePresentationPair, PresentedGroup (FreeGroup.map Sum.inl '' d.S ∪ FreeGroup.map Sum.inr '' d.T)
/-- Word in the free product of two presented groups. -/
noncomputable abbrev FreePresentationProduct : Type 1 :=
  Σ d : FreePresentationPair, Monoid.Coprod (PresentedGroup d.S) (PresentedGroup d.T)
noncomputable abbrev FreePresentationSplit (x : FreePresentationUnion) : FreePresentationProduct := ⟨x.1,PresentedGroup.coprodPresentations x.1.S x.1.T x.2⟩
noncomputable abbrev FreePresentationJoin (x : FreePresentationProduct) : FreePresentationUnion := ⟨x.1,(PresentedGroup.coprodPresentations x.1.S x.1.T).symm x.2⟩
end
section
open CategoryTheory
/-- A function of fractions compatible with equality in the divisible hull. -/
structure HullFractionEvaluation where
  M : Type
  X : Type
  [a : AddCommMonoid M]
  f : M → ℕ+ → X
  h : ∀ (m n : M) (s t : ℕ+), DivisibleHull.mk m s = DivisibleHull.mk n t → f m s = f n t
  m : M
  s : ℕ+
/-- Compatible fraction rule for a divisible hull. -/
noncomputable abbrev HullFractionInput : Type 1 :=
  HullFractionEvaluation
/-- Value of a compatible fraction rule. -/
noncomputable abbrev HullFractionValue : Type 1 :=
  Σ d : HullFractionEvaluation, d.X
noncomputable abbrev HullFractionLift (x : HullFractionInput) : HullFractionValue := letI := x.a; ⟨x,DivisibleHull.liftOn (DivisibleHull.mk x.m x.s) x.f x.h⟩
noncomputable abbrev HullFractionDirect (x : HullFractionInput) : HullFractionValue := ⟨x,x.f x.m x.s⟩
end
/-- Additive archimedean value. -/
noncomputable abbrev ArchimedeanValue (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] : Type :=
  ArchimedeanClass G
noncomputable abbrev ArchimedeanValueOut {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (x : ArchimedeanValue G) : G := ArchimedeanClass.out x
noncomputable abbrev ArchimedeanValueClass {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (x : G) : ArchimedeanValue G := ArchimedeanClass.mk x
/-- Divisible hull archimedean value. -/
noncomputable abbrev ArchimedeanValueHull (G : Type) [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] : Type :=
  ArchimedeanClass (DivisibleHull G)
noncomputable abbrev ArchimedeanValueLift {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (x : ArchimedeanValue G) : ArchimedeanValueHull G := DivisibleHull.archimedeanClassOrderIso G x
noncomputable abbrev ArchimedeanValueDrop {G : Type} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G] (x : ArchimedeanValueHull G) : ArchimedeanValue G := (DivisibleHull.archimedeanClassOrderIso G).symm x
/-- Multiplicative archimedean value. -/
noncomputable abbrev MulArchimedeanValue (G : Type) [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] : Type :=
  MulArchimedeanClass G
noncomputable abbrev MulArchimedeanValueOut {G : Type} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] (x : MulArchimedeanValue G) : G := MulArchimedeanClass.out x
noncomputable abbrev MulArchimedeanValueClass {G : Type} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] (x : G) : MulArchimedeanValue G := MulArchimedeanClass.mk x
section
open CategoryTheory
/-- A function monotone along Archimedean classes and a marked point. -/
structure MulOrderedClassRuleData where
  M : Type
  Y : Type
  [g : CommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedMonoid M]
  [p : PartialOrder Y]
  f : M → Y
  h : ∀ a b, MulArchimedeanClass.mk a ≤ MulArchimedeanClass.mk b → f a ≤ f b
  x : M
/-- Marked order rule for multiplicative archimedean classes. -/
noncomputable abbrev MulOrderedClassRuleInput : Type 1 :=
  MulOrderedClassRuleData
/-- Value of a multiplicative archimedean order rule. -/
noncomputable abbrev MulOrderedClassRuleValue : Type 1 :=
  Σ d : MulOrderedClassRuleData, d.Y
noncomputable abbrev MulOrderedClassRuleLift (x : MulOrderedClassRuleInput) : MulOrderedClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, MulArchimedeanClass.liftOrderHom x.f x.h (MulArchimedeanClass.mk x.x)⟩
noncomputable abbrev MulOrderedClassRulePlain (x : MulOrderedClassRuleInput) : MulOrderedClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, MulArchimedeanClass.lift x.f (fun a b heq => le_antisymm (x.h a b heq.le) (x.h b a heq.ge)) (MulArchimedeanClass.mk x.x)⟩
noncomputable abbrev MulOrderedClassRuleDirect (x : MulOrderedClassRuleInput) : MulOrderedClassRuleValue := ⟨x,x.f x.x⟩
/-- A function monotone along Archimedean classes and a marked point. -/
structure AddOrderedClassRuleData where
  M : Type
  Y : Type
  [g : AddCommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedAddMonoid M]
  [p : PartialOrder Y]
  f : M → Y
  h : ∀ a b, ArchimedeanClass.mk a ≤ ArchimedeanClass.mk b → f a ≤ f b
  x : M
/-- Marked order rule for additive archimedean classes. -/
noncomputable abbrev AddOrderedClassRuleInput : Type 1 :=
  AddOrderedClassRuleData
/-- Value of an additive archimedean order rule. -/
noncomputable abbrev AddOrderedClassRuleValue : Type 1 :=
  Σ d : AddOrderedClassRuleData, d.Y
noncomputable abbrev AddOrderedClassRuleLift (x : AddOrderedClassRuleInput) : AddOrderedClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, ArchimedeanClass.liftOrderHom x.f x.h (ArchimedeanClass.mk x.x)⟩
noncomputable abbrev AddOrderedClassRulePlain (x : AddOrderedClassRuleInput) : AddOrderedClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, ArchimedeanClass.lift x.f (fun a b heq => le_antisymm (x.h a b heq.le) (x.h b a heq.ge)) (ArchimedeanClass.mk x.x)⟩
noncomputable abbrev AddOrderedClassRuleDirect (x : AddOrderedClassRuleInput) : AddOrderedClassRuleValue := ⟨x,x.f x.x⟩
end
section
open CategoryTheory
/-- A function monotone along Archimedean classes and a marked point. -/
structure MulFiniteClassRuleData where
  M : Type
  Y : Type
  [g : CommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedMonoid M]
  [p : PartialOrder Y]
  f : {x : M // x ≠ 1} → Y
  h : ∀ (a b : {x : M // x ≠ 1}), FiniteMulArchimedeanClass.mk a.1 a.2 ≤ FiniteMulArchimedeanClass.mk b.1 b.2 → f a ≤ f b
  x : {x : M // x ≠ 1}
/-- Marked order rule for multiplicative finite archimedean classes. -/
noncomputable abbrev MulFiniteClassRuleInput : Type 1 :=
  MulFiniteClassRuleData
/-- Value of a multiplicative finite archimedean order rule. -/
noncomputable abbrev MulFiniteClassRuleValue : Type 1 :=
  Σ d : MulFiniteClassRuleData, d.Y
noncomputable abbrev MulFiniteClassRuleLift (x : MulFiniteClassRuleInput) : MulFiniteClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, FiniteMulArchimedeanClass.liftOrderHom x.f x.h (FiniteMulArchimedeanClass.mk x.x.1 x.x.2)⟩
noncomputable abbrev MulFiniteClassRulePlain (x : MulFiniteClassRuleInput) : MulFiniteClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, FiniteMulArchimedeanClass.lift x.f (fun a b heq => le_antisymm (x.h a b heq.le) (x.h b a heq.ge)) (FiniteMulArchimedeanClass.mk x.x.1 x.x.2)⟩
noncomputable abbrev MulFiniteClassRuleDirect (x : MulFiniteClassRuleInput) : MulFiniteClassRuleValue := ⟨x,x.f x.x⟩
/-- A function monotone along Archimedean classes and a marked point. -/
structure AddFiniteClassRuleData where
  M : Type
  Y : Type
  [g : AddCommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedAddMonoid M]
  [p : PartialOrder Y]
  f : {x : M // x ≠ 0} → Y
  h : ∀ (a b : {x : M // x ≠ 0}), FiniteArchimedeanClass.mk a.1 a.2 ≤ FiniteArchimedeanClass.mk b.1 b.2 → f a ≤ f b
  x : {x : M // x ≠ 0}
/-- Marked order rule for additive finite archimedean classes. -/
noncomputable abbrev AddFiniteClassRuleInput : Type 1 :=
  AddFiniteClassRuleData
/-- Value of an additive finite archimedean order rule. -/
noncomputable abbrev AddFiniteClassRuleValue : Type 1 :=
  Σ d : AddFiniteClassRuleData, d.Y
noncomputable abbrev AddFiniteClassRuleLift (x : AddFiniteClassRuleInput) : AddFiniteClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, FiniteArchimedeanClass.liftOrderHom x.f x.h (FiniteArchimedeanClass.mk x.x.1 x.x.2)⟩
noncomputable abbrev AddFiniteClassRulePlain (x : AddFiniteClassRuleInput) : AddFiniteClassRuleValue := letI := x.g; letI := x.o; letI := x.m; letI := x.p; ⟨x, FiniteArchimedeanClass.lift x.f (fun a b heq => le_antisymm (x.h a b heq.le) (x.h b a heq.ge)) (FiniteArchimedeanClass.mk x.x.1 x.x.2)⟩
noncomputable abbrev AddFiniteClassRuleDirect (x : AddFiniteClassRuleInput) : AddFiniteClassRuleValue := ⟨x,x.f x.x⟩
end
section
open CategoryTheory
/-- A binary function constant on each pair of Archimedean classes. -/
structure MulBinaryClassRuleData where
  M : Type
  Y : Type
  [g : CommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedMonoid M]
  f : M → M → Y
  h : ∀ a b c d, MulArchimedeanClass.mk a = MulArchimedeanClass.mk b → MulArchimedeanClass.mk c = MulArchimedeanClass.mk d → f a c = f b d
  x : M
  y : M
/-- Marked binary rule for multiplicative archimedean classes. -/
noncomputable abbrev MulBinaryClassRuleInput : Type 1 :=
  MulBinaryClassRuleData
/-- Value of a binary multiplicative archimedean rule. -/
noncomputable abbrev MulBinaryClassRuleValue : Type 1 :=
  Σ d : MulBinaryClassRuleData, d.Y
noncomputable abbrev MulBinaryClassRuleLift (x : MulBinaryClassRuleInput) : MulBinaryClassRuleValue := letI := x.g; letI := x.o; letI := x.m; ⟨x, MulArchimedeanClass.lift₂ x.f x.h (MulArchimedeanClass.mk x.x) (MulArchimedeanClass.mk x.y)⟩
noncomputable abbrev MulBinaryClassRuleDirect (x : MulBinaryClassRuleInput) : MulBinaryClassRuleValue := ⟨x,x.f x.x x.y⟩
/-- A binary function constant on each pair of Archimedean classes. -/
structure AddBinaryClassRuleData where
  M : Type
  Y : Type
  [g : AddCommGroup M]
  [o : LinearOrder M]
  [m : IsOrderedAddMonoid M]
  f : M → M → Y
  h : ∀ a b c d, ArchimedeanClass.mk a = ArchimedeanClass.mk b → ArchimedeanClass.mk c = ArchimedeanClass.mk d → f a c = f b d
  x : M
  y : M
/-- Marked binary rule for additive archimedean classes. -/
noncomputable abbrev AddBinaryClassRuleInput : Type 1 :=
  AddBinaryClassRuleData
/-- Value of a binary additive archimedean rule. -/
noncomputable abbrev AddBinaryClassRuleValue : Type 1 :=
  Σ d : AddBinaryClassRuleData, d.Y
noncomputable abbrev AddBinaryClassRuleLift (x : AddBinaryClassRuleInput) : AddBinaryClassRuleValue := letI := x.g; letI := x.o; letI := x.m; ⟨x, ArchimedeanClass.lift₂ x.f x.h (ArchimedeanClass.mk x.x) (ArchimedeanClass.mk x.y)⟩
noncomputable abbrev AddBinaryClassRuleDirect (x : AddBinaryClassRuleInput) : AddBinaryClassRuleValue := ⟨x,x.f x.x x.y⟩
end
section JBBimoduleAssociatorDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Bimod.AssociatorBimod
/-- three composable bimodules in a monoidal category with coequalizers and tensor functors preserving small colimits -/
abbrev JBBimodAssocDescent0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : PLift (HasCoequalizers C), letI := h.down; Σ l : PLift (∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)), letI := l.down; Σ r : PLift (∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)), letI := r.down; Σ R : Mon C, Σ S : Mon C, Σ T : Mon C, Σ U : Mon C, Bimod R S × Bimod S T × Bimod T U
noncomputable abbrev JBBimodAssocDescent0Property (x : JBBimodAssocDescent0) : Prop := by
  rcases x with ⟨C,c,m,⟨h⟩,⟨l⟩,⟨r⟩,R,S,T,U,P,Q,L⟩
  exact coequalizer.π _ _ ≫ hom P Q L = homAux P Q L
/-- three composable bimodules in a monoidal category with coequalizers and tensor functors preserving small colimits -/
abbrev JBBimodAssocDescent1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : PLift (HasCoequalizers C), letI := h.down; Σ l : PLift (∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)), letI := l.down; Σ r : PLift (∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)), letI := r.down; Σ R : Mon C, Σ S : Mon C, Σ T : Mon C, Σ U : Mon C, Bimod R S × Bimod S T × Bimod T U
noncomputable abbrev JBBimodAssocDescent1Property (x : JBBimodAssocDescent1) : Prop := by
  rcases x with ⟨C,c,m,⟨h⟩,⟨l⟩,⟨r⟩,R,S,T,U,P,Q,L⟩
  exact coequalizer.π _ _ ≫ Bimod.AssociatorBimod.inv P Q L = invAux P Q L
end JBBimoduleAssociatorDescentsModels
section JBInternalHomCurryingModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a morphism from a tensor product to an object in a closed monoidal category -/
abbrev JBInternalHomAdjunctionRecovery : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : MonoidalClosed C, letI := h; Σ X : C, Σ Y : C, Σ Z : C, (X ⊗ Y ⟶ Z)
noncomputable abbrev JBInternalHomAdjunctionRecoveryProperty (x : JBInternalHomAdjunctionRecovery) : Prop := by
  rcases x with ⟨C,c,m,h,X,Y,Z,x⟩
  exact let e := ((MonoidalClosed.internalHomAdjunction₂ (C := C)).adj X).homEquiv Y Z; e.symm (e x) = x
end JBInternalHomCurryingModels
section JBInternalGroupForgetfulLimitsModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram of internal groups in a cartesian category with limits of the given shape -/
abbrev JBGroupLimitMonoid : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ J : Type, Σ v : SmallCategory J, letI := v; PLift (HasLimitsOfShape J C) × (J ⥤ Grp C)
noncomputable abbrev JBGroupLimitMonoidProperty (x : JBGroupLimitMonoid) : Prop := by
  rcases x with ⟨C,c,m,J,v,⟨h⟩,F⟩
  exact (Grp.limitAux F).toMon = limit (F ⋙ Grp.forget₂Mon C)
/-- an internal commutative group in a braided cartesian category -/
abbrev JBCommGroupMonoidComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; CommGrp C
noncomputable abbrev JBCommGroupMonoidComparisonProperty (x : JBCommGroupMonoidComparison) : Prop := by
  rcases x with ⟨C,c,m,h,G⟩
  exact G.toMon = G.toGrp.toMon
end JBInternalGroupForgetfulLimitsModels
section JBCoreMonoidalComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a monoidal endofunctor and two objects -/
abbrev JBCoreMonoidalComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ F : C ⥤ C, F.Monoidal × C × C
noncomputable abbrev JBCoreMonoidalComparison0Property (x : JBCoreMonoidalComparison0) : Prop := by
  rcases x with ⟨C,c,m,F,h,X,Y⟩
  exact let e := (CategoryTheory.Functor.CoreMonoidal.ofLaxMonoidal F).μIso X Y; e.hom ≫ e.inv = 𝟙 _
/-- a monoidal endofunctor and two objects -/
abbrev JBCoreMonoidalComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ F : C ⥤ C, F.Monoidal × C × C
noncomputable abbrev JBCoreMonoidalComparison1Property (x : JBCoreMonoidalComparison1) : Prop := by
  rcases x with ⟨C,c,m,F,h,X,Y⟩
  exact let e := (CategoryTheory.Functor.CoreMonoidal.ofOplaxMonoidal F).μIso X Y; e.inv ≫ e.hom = 𝟙 _
end JBCoreMonoidalComparisonsModels
section JBCoreMonoidalIdentityComparisonModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- two objects of a monoidal category -/
abbrev JBCoreMonoidalIdentityComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; C × C
noncomputable abbrev JBCoreMonoidalIdentityComparisonProperty (x : JBCoreMonoidalIdentityComparison) : Prop := by
  rcases x with ⟨C,c,m,X,Y⟩
  exact let e := (CategoryTheory.Functor.CoreMonoidal.mk' (F := 𝟭 C) (Iso.refl _) (fun _ _ => Iso.refl _)).μIso X Y; e.hom ≫ e.inv = 𝟙 _
end JBCoreMonoidalIdentityComparisonModels
section JBEmptyTypeInitialComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an initial object in the category of small types -/
abbrev JBPEmptyInitialComparison : Type _ := Σ X : Type, IsInitial X
noncomputable abbrev JBPEmptyInitialComparisonProperty (x : JBPEmptyInitialComparison) : Prop := by
  rcases x with ⟨X,h⟩
  exact let e := IsInitial.uniqueUpToIso h Limits.Types.isInitialPEmpty; e.hom ≫ e.inv = 𝟙 _
end JBEmptyTypeInitialComparisonsModels
section JBFormalCoproductPullbackLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a cospan of formal coproducts with a chosen pullback cone for each compatible pair of indices -/
abbrev JBFormalCoproductPullbackLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : FormalCoproduct.{0} C, Σ Y : FormalCoproduct.{0} C, Σ Z : FormalCoproduct.{0} C, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, Σ pb : (∀ i : Function.Pullback f.f g.f, PullbackCone (f.φ i.1.1 ≫ eqToHom (by rw [i.2])) (g.φ i.1.2)), (∀ i, IsLimit (pb i))
noncomputable abbrev JBFormalCoproductPullbackLiftProperty (x : JBFormalCoproductPullbackLift) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,pb,h⟩
  exact (FormalCoproduct.isLimitPullbackCone f g pb h).lift (FormalCoproduct.pullbackCone f g pb) = 𝟙 _
end JBFormalCoproductPullbackLiftsModels
section JBCurriedMonoidalActionComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalOpposite
attribute [local instance] CategoryTheory.endofunctorMonoidalCategory
/-- a monoidal functor to the monoidal opposite of the endofunctor category -/
abbrev JBMonoidalLeftActionCurry : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ F : C ⥤ (C ⥤ C)ᴹᵒᵖ, F.Monoidal
noncomputable abbrev JBMonoidalLeftActionCurryProperty (x : JBMonoidalLeftActionCurry) : Prop := by
  rcases x with ⟨C,c,m,F,h⟩
  exact let e := MonoidalLeftAction.curriedActionActionOfMonoidalFunctorToEndofunctorMopIso F; e.hom ≫ e.inv = 𝟙 _
end JBCurriedMonoidalActionComparisonsModels
section JBInducedMonoidalUnitsModels
open CategoryTheory CategoryTheory.Limits
/-- a faithful functor with data inducing a monoidal structure on its source -/
abbrev JBInducedMonoidalUnit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ D : Type, Σ v : SmallCategory D, letI := v; Σ s : MonoidalCategoryStruct D, letI := s; Σ F : D ⥤ C, PLift F.Faithful × Monoidal.InducingFunctorData F
noncomputable abbrev JBInducedMonoidalUnitProperty (x : JBInducedMonoidalUnit) : Prop := by
  rcases x with ⟨C,c,m,D,v,s,F,⟨h⟩,t⟩
  exact letI := Monoidal.induced F t; let e := (Monoidal.fromInducedCoreMonoidal F t).εIso; e.hom ≫ e.inv = 𝟙 _
end JBInducedMonoidalUnitsModels
section JBBifunctorTensorComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.Functor CategoryTheory.Functor.LaxMonoidal.ofBifunctor
/-- an endofunctor with a coherent unit and tensor isomorphism of bifunctors and a pair of objects -/
abbrev JBBifunctorTensorRecovery : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ F : C ⥤ C, Σ e : 𝟙_ C ≅ F.obj (𝟙_ C), Σ t : curriedTensorPre F ≅ curriedTensorPost F, PLift (firstMap t.hom = secondMap t.hom) × PLift (leftMapₗ F = topMapₗ e.hom ≫ t.hom.app (𝟙_ C) ≫ bottomMapₗ F) × PLift (leftMapᵣ F = topMapᵣ e.hom ≫ ((flipFunctor _ _ _).map t.hom).app (𝟙_ C) ≫ bottomMapᵣ F) × C × C
noncomputable abbrev JBBifunctorTensorRecoveryProperty (x : JBBifunctorTensorRecovery) : Prop := by
  rcases x with ⟨C,c,m,F,e,t,⟨a⟩,⟨l⟩,⟨r⟩,X,Y⟩
  exact let e := (CategoryTheory.Functor.CoreMonoidal.ofBifunctor e t a l r).μIso X Y; e.hom ≫ e.inv = 𝟙 _
end JBBifunctorTensorComparisonsModels
section JBDayTensorDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped MonoidalCategory ExternalProduct
/-- two Day functors with cocomplete target whose tensor preserves colimits separately -/
abbrev JBDayTensorKanComparison : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ _l : PLift (Limits.HasColimitsOfSize.{0,0} V), Σ _p : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft a)), Σ _q : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorRight a)), DayFunctor C V × DayFunctor C V
noncomputable abbrev JBDayTensorKanComparisonProperty (x : JBDayTensorKanComparison) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G⟩
  exact let e := DayFunctor.isoPointwiseLeftKanExtension F G; e.hom ≫ e.inv = 𝟙 _
/-- three Day functors and a natural transformation out of the external product with the required colimits and preservation -/
abbrev JBDayTensorTransformation : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ _l : PLift (Limits.HasColimitsOfSize.{0,0} V), Σ _p : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft a)), Σ _q : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorRight a)), Σ F : DayFunctor C V, Σ G : DayFunctor C V, Σ H : DayFunctor C V, (F.functor ⊠ G.functor ⟶ tensor C ⋙ H.functor)
noncomputable abbrev JBDayTensorTransformationProperty (x : JBDayTensorTransformation) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G,H,t⟩
  exact DayFunctor.η F G ≫ CategoryTheory.Functor.whiskerLeft _ (DayFunctor.tensorDesc (F := F) (G := G) (H := H) t).natTrans = t
end JBDayTensorDescentsModels
section JBLeftExternalProductDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.ExternalProduct
open scoped ExternalProduct
/-- an external product with a pointwise left Kan extension and the required tensor preservation at the marked pair -/
abbrev JBExternalProductKanLeft0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ V : Type, Σ v : SmallCategory V, letI := v; Σ w : MonoidalCategory V, letI := w; Σ L : C ⥤ C, Σ H : C ⥤ V, Σ G : C ⥤ V, Σ K : C ⥤ V, Σ t : H ⟶ L ⋙ G, Σ _d : C, Σ _e : C, PLift (∀ d e : C, PreservesColimitsOfShape (CostructuredArrow L d) (tensorRight (K.obj e))) × (CategoryTheory.Functor.LeftExtension.mk G t).IsPointwiseLeftKanExtension
noncomputable abbrev JBExternalProductKanLeft0Property (x : JBExternalProductKanLeft0) : Prop := by
  rcases x with ⟨C,c,V,v,w,L,H,G,K,t,d,e,⟨h⟩,P⟩
  exact let l := isPointwiseLeftKanExtensionExtensionUnitLeft G t K P (d,e); l.desc ((CategoryTheory.Functor.LeftExtension.mk (G ⊠ K) (extensionUnitLeft G t K)).coconeAt (d,e)) = 𝟙 _
/-- an external product with a local pointwise left Kan extension and the required tensor preservation at the marked pair -/
abbrev JBExternalProductKanLeft1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ V : Type, Σ v : SmallCategory V, letI := v; Σ w : MonoidalCategory V, letI := w; Σ L : C ⥤ C, Σ H : C ⥤ V, Σ G : C ⥤ V, Σ K : C ⥤ V, Σ t : H ⟶ L ⋙ G, Σ d : C, Σ e : C, PLift (PreservesColimitsOfShape (CostructuredArrow L d) (tensorRight (K.obj e))) × (CategoryTheory.Functor.LeftExtension.mk G t).IsPointwiseLeftKanExtensionAt d
noncomputable abbrev JBExternalProductKanLeft1Property (x : JBExternalProductKanLeft1) : Prop := by
  rcases x with ⟨C,c,V,v,w,L,H,G,K,t,d,e,⟨h⟩,P⟩
  exact let l := isPointwiseLeftKanExtensionAtExtensionUnitLeft G t K d P e; l.desc ((CategoryTheory.Functor.LeftExtension.mk (G ⊠ K) (extensionUnitLeft G t K)).coconeAt (d,e)) = 𝟙 _
end JBLeftExternalProductDescentsModels
section JBRightExternalProductDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory CategoryTheory.MonoidalCategory.ExternalProduct
open scoped ExternalProduct
/-- an external product with a pointwise left Kan extension and the required tensor preservation at the marked pair -/
abbrev JBExternalProductKanRight0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ V : Type, Σ v : SmallCategory V, letI := v; Σ w : MonoidalCategory V, letI := w; Σ L : C ⥤ C, Σ H : C ⥤ V, Σ G : C ⥤ V, Σ K : C ⥤ V, Σ t : H ⟶ L ⋙ G, Σ _d : C, Σ _e : C, PLift (∀ d e : C, PreservesColimitsOfShape (CostructuredArrow L d) (tensorLeft (K.obj e))) × (CategoryTheory.Functor.LeftExtension.mk G t).IsPointwiseLeftKanExtension
noncomputable abbrev JBExternalProductKanRight0Property (x : JBExternalProductKanRight0) : Prop := by
  rcases x with ⟨C,c,V,v,w,L,H,G,K,t,d,e,⟨h⟩,P⟩
  exact let l := isPointwiseLeftKanExtensionExtensionUnitRight G t K P (e,d); l.desc ((CategoryTheory.Functor.LeftExtension.mk (K ⊠ G) (extensionUnitRight G t K)).coconeAt (e,d)) = 𝟙 _
/-- an external product with a local pointwise left Kan extension and the required tensor preservation at the marked pair -/
abbrev JBExternalProductKanRight1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ V : Type, Σ v : SmallCategory V, letI := v; Σ w : MonoidalCategory V, letI := w; Σ L : C ⥤ C, Σ H : C ⥤ V, Σ G : C ⥤ V, Σ K : C ⥤ V, Σ t : H ⟶ L ⋙ G, Σ d : C, Σ e : C, PLift (PreservesColimitsOfShape (CostructuredArrow L d) (tensorLeft (K.obj e))) × (CategoryTheory.Functor.LeftExtension.mk G t).IsPointwiseLeftKanExtensionAt d
noncomputable abbrev JBExternalProductKanRight1Property (x : JBExternalProductKanRight1) : Prop := by
  rcases x with ⟨C,c,V,v,w,L,H,G,K,t,d,e,⟨h⟩,P⟩
  exact let l := isPointwiseLeftKanExtensionAtExtensionUnitRight G t K d P e; l.desc ((CategoryTheory.Functor.LeftExtension.mk (K ⊠ G) (extensionUnitRight G t K)).coconeAt (e,d)) = 𝟙 _
end JBRightExternalProductDescentsModels
section JBDayExtensionCoconesModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- two functors with a chosen Day convolution and a marked object -/
abbrev JBDayConvolutionCocone : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ F : C ⥤ V, Σ G : C ⥤ V, DayConvolution F G × C
noncomputable abbrev JBDayConvolutionCoconeProperty (x : JBDayConvolutionCocone) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,F,G,h,X⟩
  exact (fun {J : Type} [Category.{0} J] {K : J ⥤ V} {a : Cocone K} (l : IsColimit a) => l.desc a = 𝟙 a.pt) (DayConvolution.isPointwiseLeftKanExtensionUnit F G X)
/-- a Day convolution unit with a marked object -/
abbrev JBDayUnitCocone : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ U : C ⥤ V, DayConvolutionUnit U × C
noncomputable abbrev JBDayUnitCoconeProperty (x : JBDayUnitCocone) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,U,h,X⟩
  exact (fun {J : Type} [Category.{0} J] {K : J ⥤ V} {a : Cocone K} (l : IsColimit a) => l.desc a = 𝟙 a.pt) (DayConvolutionUnit.isPointwiseLeftKanExtensionCan (F := U) X)
end JBDayExtensionCoconesModels
section JBDayFunctorCoconesModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a pair of Day functors with cocomplete target whose tensor preserves colimits separately and a marked object -/
abbrev JBDayFunctorTensorCocone : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ _l : PLift (Limits.HasColimitsOfSize.{0,0} V), Σ _p : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft a)), Σ _q : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorRight a)), DayFunctor C V × DayFunctor C V × C
noncomputable abbrev JBDayFunctorTensorCoconeProperty (x : JBDayFunctorTensorCocone) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G,X⟩
  exact (fun {J : Type} [Category.{0} J] {K : J ⥤ V} {a : Cocone K} (l : IsColimit a) => l.desc a = 𝟙 a.pt) (LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionConvolutionExtensionUnit (C := C) (V := V) F G X)
/-- a marked source object for Day functors into a cocomplete category whose tensor preserves colimits separately -/
abbrev JBDayFunctorUnitCocone : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ _l : PLift (Limits.HasColimitsOfSize.{0,0} V), Σ _p : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft a)), Σ _q : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorRight a)), C
noncomputable abbrev JBDayFunctorUnitCoconeProperty (x : JBDayFunctorUnitCocone) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,X⟩
  exact (fun {J : Type} [Category.{0} J] {K : J ⥤ V} {a : Cocone K} (l : IsColimit a) => l.desc a = 𝟙 a.pt) (LawfulDayConvolutionMonoidalCategoryStruct.isPointwiseLeftKanExtensionUnitUnit C V (DayFunctor C V) X)
end JBDayFunctorCoconesModels
section JBReversedCochainHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- a homotopy between morphisms of integer indexed cochain complexes -/
abbrev JBOppositeCochainHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : CochainComplex C ℤ, Σ Y : CochainComplex C ℤ, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Homotopy f g
noncomputable abbrev JBOppositeCochainHomotopyProperty (x : JBOppositeCochainHomotopy) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,g,h⟩
  exact CochainComplex.homotopyUnop (CochainComplex.homotopyOp h) = h
/-- a homotopy between morphisms of integer indexed cochain complexes -/
abbrev JBCochainOppositeEquivalence : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : CochainComplex C ℤ, Σ Y : CochainComplex C ℤ, Σ f : X ⟶ Y, Σ g : X ⟶ Y, Homotopy f g
noncomputable abbrev JBCochainOppositeEquivalenceProperty (x : JBCochainOppositeEquivalence) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,g,x⟩
  exact let e := CochainComplex.homotopyOpEquiv (f := f) (g := g); e.symm (e x) = x
end JBReversedCochainHomotopiesModels
section JBReversedComplexDegreesModels
open CategoryTheory CategoryTheory.Limits
/-- an integer degree -/
abbrev JBReversedComplexDegree : Type _ := ℤ
noncomputable abbrev JBReversedComplexDegreeProperty (x : JBReversedComplexDegree) : Prop := by
  let n := x
  exact ComplexShape.embeddingDownIntUpInt.f (ComplexShape.embeddingUpIntDownInt.f n) = n
end JBReversedComplexDegreesModels
section JBAlternatingComplexHomologyModels
open CategoryTheory CategoryTheory.Limits
/-- an object and a positive even degree in a category with zero morphisms and a zero object -/
abbrev JBAlternatingComplexEvenNEZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : HasZeroMorphisms C, letI := h; Σ z : PLift (HasZeroObject C), letI := z.down; Σ n : ℕ, C × PLift (Even n) × PLift (n ≠ 0)
noncomputable abbrev JBAlternatingComplexEvenNEZeroProperty (x : JBAlternatingComplexEvenNEZero) : Prop := by
  rcases x with ⟨C,c,h,⟨z⟩,n,X,⟨d⟩,⟨w⟩⟩
  exact IsZero (ChainComplex.alternatingConstHomologyDataEvenNEZero X n d w).left.H
/-- an object and a positive odd degree in a category with zero morphisms and a zero object -/
abbrev JBAlternatingComplexOdd : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : HasZeroMorphisms C, letI := h; Σ z : PLift (HasZeroObject C), letI := z.down; Σ n : ℕ, C × PLift (Odd n)
noncomputable abbrev JBAlternatingComplexOddProperty (x : JBAlternatingComplexOdd) : Prop := by
  rcases x with ⟨C,c,h,⟨z⟩,n,X,⟨d⟩⟩
  exact IsZero (ChainComplex.alternatingConstHomologyDataOdd X n d).left.H
/-- an object in a category with zero morphisms and a zero object -/
abbrev JBAlternatingHomologyZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : HasZeroMorphisms C, letI := h; Σ z : PLift (HasZeroObject C), letI := z.down; C
noncomputable abbrev JBAlternatingHomologyZeroProperty (x : JBAlternatingHomologyZero) : Prop := by
  rcases x with ⟨C,c,h,⟨z⟩,X⟩
  exact let e := (ChainComplex.alternatingConstHomologyDataZero X 0 rfl).left.homologyIso; e.hom ≫ e.inv = 𝟙 _
end JBAlternatingComplexHomologyModels
section JBLinearCochainShiftsModels
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
/-- a cochain between complexes in a linear category and an integer shift -/
abbrev JBLinearCochainShift0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ R : Type, Σ r : Ring R, letI := r; Σ l : CategoryTheory.Linear R C, letI := l; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, ℤ × Cochain K L n
noncomputable abbrev JBLinearCochainShift0Property (x : JBLinearCochainShift0) : Prop := by
  rcases x with ⟨C,c,a,R,r,l,K,L,n,d,x⟩
  exact let e := Cochain.leftShiftLinearEquiv R K L n d (n+d) rfl; e.symm (e x) = x
/-- a cochain between complexes in a linear category and an integer shift -/
abbrev JBLinearCochainShift1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ R : Type, Σ r : Ring R, letI := r; Σ l : CategoryTheory.Linear R C, letI := l; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, ℤ × Cochain K L n
noncomputable abbrev JBLinearCochainShift1Property (x : JBLinearCochainShift1) : Prop := by
  rcases x with ⟨C,c,a,R,r,l,K,L,n,d,x⟩
  exact let e := Cochain.rightShiftLinearEquiv R K L n d (n-d) (sub_add_cancel n d); e.symm (e x) = x
end JBLinearCochainShiftsModels
section JBCocycleShiftCoordinatesModels
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
/-- a morphism from a shifted cochain complex -/
abbrev JBShiftCocycleCoordinate : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, ((K⟦n⟧) ⟶ L)
noncomputable abbrev JBShiftCocycleCoordinateProperty (x : JBShiftCocycleCoordinate) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,x⟩
  exact let e := Cocycle.equivHomShift' (K := K) (L := L) n (-n) (neg_add_cancel n); e.symm (e x) = x
end JBCocycleShiftCoordinatesModels
section JBCochainClassHomomorphismsModels
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
/-- two cocycles of the same degree -/
abbrev JBCochainClassSum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, Cocycle K L n × Cocycle K L n
noncomputable abbrev JBCochainClassSumProperty (x : JBCochainClassSum) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,x,y⟩
  exact let f := CohomologyClass.mkAddMonoidHom K L n; f (x+y) = f x + f y
/-- an additive map killing coboundaries and a cocycle -/
abbrev JBCochainClassDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, Σ G : Type, Σ g : AddCommGroup G, letI := g; Σ f : Cocycle K L n →+ G, PLift (coboundaries K L n ≤ f.ker) × Cocycle K L n
noncomputable abbrev JBCochainClassDescentProperty (x : JBCochainClassDescent) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,G,g,f,⟨h⟩,x⟩
  exact CohomologyClass.descAddMonoidHom f h (CohomologyClass.mk x) = f x
end JBCochainClassHomomorphismsModels
section JBCochainAgreementRestrictionsModels
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
/-- two cochains agreeing through a given degree and a smaller or equal cutoff -/
abbrev JBCochainAgreementRestriction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, Σ x : Cochain K L n, Σ y : Cochain K L n, Σ i : ℤ, Σ j : ℤ, PLift (i ≤ j) × PLift (x.EqUpTo y j)
noncomputable abbrev JBCochainAgreementRestrictionProperty (x : JBCochainAgreementRestriction) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,x,y,i,j,⟨w⟩,⟨h⟩⟩
  exact x.EqUpTo y i
end JBCochainAgreementRestrictionsModels
section JBSimultaneousCochainShiftsModels
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
/-- two cochains in a linear category with a common shift -/
abbrev JBCochainDoubleShift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ R : Type, Σ r : Ring R, letI := r; Σ l : CategoryTheory.Linear R C, letI := l; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, ℤ × Cochain K L n × Cochain K L n
noncomputable abbrev JBCochainDoubleShiftProperty (x : JBCochainDoubleShift) : Prop := by
  rcases x with ⟨C,c,a,R,r,l,K,L,n,d,x,y⟩
  exact let f := Cochain.shiftLinearMap R K L n d; f (x+y) = f x + f y
/-- two cocycles with a common shift -/
abbrev JBCocycleDoubleShift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, ℤ × Cocycle K L n × Cocycle K L n
noncomputable abbrev JBCocycleDoubleShiftProperty (x : JBCocycleDoubleShift) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,d,x,y⟩
  exact (x+y).shift d = x.shift d + y.shift d
end JBSimultaneousCochainShiftsModels
section JBCohomologyClassCoordinatesModels
open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex
/-- a cohomology class of the complex of morphisms -/
abbrev JBHomotopyClassCoordinate : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, CohomologyClass K L n
noncomputable abbrev JBHomotopyClassCoordinateProperty (x : JBHomotopyClassCoordinate) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,x⟩
  exact let e := CohomologyClass.homAddEquiv (K := K) (L := L) (n := n); e.symm (e x) = x
end JBCohomologyClassCoordinatesModels
section JBHomotopyEquivalenceComparisonsModels
open CategoryTheory CategoryTheory.Limits HomotopyCategory
/-- a homotopy equivalence between cochain complexes -/
abbrev JBHomotopyEquivIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, HomotopyEquiv K L
noncomputable abbrev JBHomotopyEquivIsoProperty (x : JBHomotopyEquivIso) : Prop := by
  rcases x with ⟨C,c,a,K,L,h⟩
  exact let e := isoOfHomotopyEquiv h; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of cochain complexes in the homotopy category -/
abbrev JBHomotopyIsoEquiv : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, ((quotient C _).obj K ≅ (quotient C _).obj L)
noncomputable abbrev JBHomotopyIsoEquivProperty (x : JBHomotopyIsoEquiv) : Prop := by
  rcases x with ⟨C,c,a,K,L,h⟩
  exact let e := isoOfHomotopyEquiv (homotopyEquivOfIso (C := K) (D := L) h); e.inv ≫ e.hom = 𝟙 _
end JBHomotopyEquivalenceComparisonsModels
section JBAcyclicNullHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- a map from a K-projective complex to an acyclic complex at a chosen degree -/
abbrev JBChosenKProjectiveHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, PLift (K.IsKProjective) × PLift (L.Acyclic) × (K ⟶ L) × ℤ
noncomputable abbrev JBChosenKProjectiveHomotopyProperty (x : JBChosenKProjectiveHomotopy) : Prop := by
  rcases x with ⟨C,c,a,K,L,⟨w⟩,⟨h⟩,f,n⟩
  exact let t := CochainComplex.IsKProjective.homotopyZero f h; f.f n = dNext (C := K) (D := L) n t.hom + prevD (C := K) (D := L) n t.hom + (0 : K ⟶ L).f n
/-- a map from an acyclic complex to a K-injective complex at a chosen degree -/
abbrev JBChosenKInjectiveHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, PLift (L.IsKInjective) × PLift (K.Acyclic) × (K ⟶ L) × ℤ
noncomputable abbrev JBChosenKInjectiveHomotopyProperty (x : JBChosenKInjectiveHomotopy) : Prop := by
  rcases x with ⟨C,c,a,K,L,⟨w⟩,⟨h⟩,f,n⟩
  exact let t := CochainComplex.IsKInjective.homotopyZero f h; f.f n = dNext (C := K) (D := L) n t.hom + prevD (C := K) (D := L) n t.hom + (0 : K ⟶ L).f n
end JBAcyclicNullHomotopiesModels
section JBHomotopySubtractionModels
open CategoryTheory CategoryTheory.Limits
/-- a homotopy between morphisms of cochain complexes -/
abbrev JBHomotopySubtraction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, Homotopy f g
noncomputable abbrev JBHomotopySubtractionProperty (x : JBHomotopySubtraction) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,x⟩
  exact let e := Homotopy.equivSubZero (f := f) (g := g); e.symm (e x) = x
end JBHomotopySubtractionModels
section JBQuotientHomotopyRepresentativesModels
open CategoryTheory CategoryTheory.Limits HomotopyCategory
/-- a cochain map and a chosen degree -/
abbrev JBQuotientMapOutHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, (K ⟶ L) × ℤ
noncomputable abbrev JBQuotientMapOutHomotopyProperty (x : JBQuotientMapOutHomotopy) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,n⟩
  exact let h := homotopyOutMap f; (((quotient C _).map f).out).f n = dNext (C := K) (D := L) n h.hom + prevD (C := K) (D := L) n h.hom + f.f n
/-- two cochain maps equal in the quotient and a chosen degree -/
abbrev JBQuotientMapEqHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, PLift ((quotient C _).map f = (quotient C _).map g) × ℤ
noncomputable abbrev JBQuotientMapEqHomotopyProperty (x : JBQuotientMapEqHomotopy) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,⟨w⟩,n⟩
  exact let h := (homotopyOfEq f g w).symm; (g).f n = dNext (C := K) (D := L) n h.hom + prevD (C := K) (D := L) n h.hom + f.f n
end JBQuotientHomotopyRepresentativesModels
section JBPreimageCochainHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- a homotopy of the images of two cochain maps under a fully faithful additive endofunctor at a marked degree -/
abbrev JBPreimageCochainHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, Σ F : C ⥤ C, Σ q : PLift F.Additive, letI := q.down; PLift F.Full × PLift F.Faithful × Homotopy ((F.mapHomologicalComplex _).map f) ((F.mapHomologicalComplex _).map g) × ℤ
noncomputable abbrev JBPreimageCochainHomotopyProperty (x : JBPreimageCochainHomotopy) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,F,⟨q⟩,⟨u⟩,⟨v⟩,h,n⟩
  exact let h := F.preimageHomotopy (f₁ := f) (f₂ := g) h; (f).f n = dNext (C := K) (D := L) n h.hom + prevD (C := K) (D := L) n h.hom + g.f n
end JBPreimageCochainHomotopiesModels
section JBHomotopyInducedHomologyModels
open CategoryTheory CategoryTheory.Limits
/-- a homotopy equivalence of complexes with homology at a marked degree -/
abbrev JBHomotopyInducedHomology : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, PLift (K.HasHomology n) × PLift (L.HasHomology n) × HomotopyEquiv K L
noncomputable abbrev JBHomotopyInducedHomologyProperty (x : JBHomotopyInducedHomology) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,⟨s⟩,⟨t⟩,e⟩
  exact let e := e.toHomologyIso n; e.hom ≫ e.inv = 𝟙 _
end JBHomotopyInducedHomologyModels
section JBCochainHomotopyShiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a homotopy of cochain maps, an integer shift and a degree -/
abbrev JBShiftedCochainHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ L, Σ g : K ⟶ L, Homotopy f g × ℤ × ℤ
noncomputable abbrev JBShiftedCochainHomotopyProperty (x : JBShiftedCochainHomotopy) : Prop := by
  rcases x with ⟨C,c,a,K,L,f,g,h,d,n⟩
  exact let h := h.shift d; (f⟦d⟧').f n = dNext (C := (K⟦d⟧)) (D := (L⟦d⟧)) n h.hom + prevD (C := (K⟦d⟧)) (D := (L⟦d⟧)) n h.hom + (g⟦d⟧').f n
end JBCochainHomotopyShiftsModels
section JBInductiveNullHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- a cochain map with the first two homotopy equations, a rule extending each consecutive pair and a chosen degree -/
abbrev JBInductiveNullHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ P : CochainComplex C ℕ, Σ Q : CochainComplex C ℕ, Σ e : P ⟶ Q, Σ z : P.X 1 ⟶ Q.X 0, Σ o : P.X 2 ⟶ Q.X 1, PLift (e.f 0 = P.d 0 1 ≫ z) × PLift (e.f 1 = z ≫ Q.d 0 1 + P.d 1 2 ≫ o) × (∀ n : ℕ, ∀ b : (Σ' (f : P.X (n+1) ⟶ Q.X n) (g : P.X (n+2) ⟶ Q.X (n+1)), e.f (n+1) = f ≫ Q.d n (n+1) + P.d (n+1) (n+2) ≫ g), Σ' j : P.X (n+3) ⟶ Q.X (n+2), e.f (n+2) = b.2.1 ≫ Q.d (n+1) (n+2) + P.d (n+2) (n+3) ≫ j) × ℕ
noncomputable abbrev JBInductiveNullHomotopyProperty (x : JBInductiveNullHomotopy) : Prop := by
  rcases x with ⟨C,c,a,P,Q,e,z,o,⟨h⟩,⟨w⟩,s,n⟩
  exact let t := Homotopy.mkCoinductive e z h o w s; e.f n = dNext (C := P) (D := Q) n t.hom + prevD (C := P) (D := Q) n t.hom + (0 : P ⟶ Q).f n
end JBInductiveNullHomotopiesModels
section JBMappingConeCocyclesModels
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
/-- a cochain and cocycle satisfying the descent compatibility equation for a mapping cone -/
abbrev JBMappingConeCocycle0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ f : K ⟶ L, Σ h : PLift (HomologicalComplex.HasHomotopyCofiber f), letI := h.down; Σ m : ℤ, Σ x : Cochain K M m, Σ y : Cocycle L M (m+1), PLift (δ m (m+1) x = (m+1).negOnePow • (Cochain.ofHom f).comp y.1 (zero_add (m+1)))
noncomputable abbrev JBMappingConeCocycle0Property (x : JBMappingConeCocycle0) : Prop := by
  rcases x with ⟨C,c,a,K,L,M,f,⟨h⟩,m,x,y,⟨w⟩⟩
  exact δ (m+1) ((m+1)+1) (mappingCone.descCocycle f x y rfl w).1 = 0
/-- a cochain and cocycle satisfying the lift compatibility equation for a mapping cone -/
abbrev JBMappingConeCocycle1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ f : K ⟶ L, Σ h : PLift (HomologicalComplex.HasHomotopyCofiber f), letI := h.down; Σ m : ℤ, Σ x : Cocycle M K (m+1), Σ y : Cochain M L m, PLift (δ m (m+1) y + x.1.comp (Cochain.ofHom f) (add_zero (m+1)) = 0)
noncomputable abbrev JBMappingConeCocycle1Property (x : JBMappingConeCocycle1) : Prop := by
  rcases x with ⟨C,c,a,K,L,M,f,⟨h⟩,m,x,y,⟨w⟩⟩
  exact δ m (m+1) (mappingCone.liftCocycle f x y rfl w).1 = 0
end JBMappingConeCocyclesModels
section JBMappingCoconeCocyclesModels
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex
/-- a cochain and cocycle satisfying the descent compatibility equation for a mapping cocone -/
abbrev JBMappingCoconeCocycle0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ f : K ⟶ L, Σ h : PLift (HomologicalComplex.HasHomotopyCofiber f), letI := h.down; Σ m : ℤ, Σ x : Cochain K M m, Σ y : Cocycle L M (m+1), PLift (δ m (m+1) x + m.negOnePow • (Cochain.ofHom f).comp y.1 (zero_add (m+1)) = 0)
noncomputable abbrev JBMappingCoconeCocycle0Property (x : JBMappingCoconeCocycle0) : Prop := by
  rcases x with ⟨C,c,a,K,L,M,f,⟨h⟩,m,x,y,⟨w⟩⟩
  exact δ m (m+1) (mappingCocone.descCocycle f x y rfl w).1 = 0
/-- a cochain and cocycle satisfying the lift compatibility equation for a mapping cocone -/
abbrev JBMappingCoconeCocycle1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ f : K ⟶ L, Σ h : PLift (HomologicalComplex.HasHomotopyCofiber f), letI := h.down; Σ m : ℤ, Σ x : Cocycle M K (m+1), Σ y : Cochain M L m, PLift (δ m (m+1) y + x.1.comp (Cochain.ofHom f) (add_zero (m+1)) = 0)
noncomputable abbrev JBMappingCoconeCocycle1Property (x : JBMappingCoconeCocycle1) : Prop := by
  rcases x with ⟨C,c,a,K,L,M,f,⟨h⟩,m,x,y,⟨w⟩⟩
  exact δ (m+1) ((m+1)+1) (mappingCocone.liftCocycle f x y rfl w).1 = 0
end JBMappingCoconeCocyclesModels
section JBMappingConeHomotopyDescentModels
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone
/-- two maps from a mapping cone with cochains witnessing both component equations and a marked degree -/
abbrev JBMappingConeHomotopyDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ f : K ⟶ L, Σ h : PLift (HomologicalComplex.HasHomotopyCofiber f), letI := h.down; Σ x : (mappingCone f) ⟶ M, Σ y : (mappingCone f) ⟶ M, Σ l : Cochain K M (-2), Σ r : Cochain L M (-1), PLift ((mappingCone.inl f).comp (Cochain.ofHom x) (add_zero (-1)) = δ (-2) (-1) l + (Cochain.ofHom f).comp r (zero_add (-1)) + (mappingCone.inl f).comp (Cochain.ofHom y) (add_zero (-1))) × PLift (Cochain.ofHom (mappingCone.inr f ≫ x) = δ (-1) 0 r + Cochain.ofHom (mappingCone.inr f ≫ y)) × ℤ
noncomputable abbrev JBMappingConeHomotopyDescentProperty (x : JBMappingConeHomotopyDescent) : Prop := by
  rcases x with ⟨C,c,a,K,L,M,f,⟨h⟩,x,y,l,r,⟨w⟩,⟨z⟩,n⟩
  exact let h := mappingCone.descHomotopy f x y l r w z; (x).f n = dNext (C := (mappingCone f)) (D := M) n h.hom + prevD (C := (mappingCone f)) (D := M) n h.hom + y.f n
end JBMappingConeHomotopyDescentModels
section JBMappingConeHomotopyLiftModels
open CategoryTheory CategoryTheory.Limits CochainComplex CochainComplex.HomComplex CochainComplex.mappingCone
/-- two maps into a mapping cone with cochains witnessing both component equations and a marked degree -/
abbrev JBMappingConeHomotopyLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ f : K ⟶ L, Σ h : PLift (HomologicalComplex.HasHomotopyCofiber f), letI := h.down; Σ x : M ⟶ (mappingCone f), Σ y : M ⟶ (mappingCone f), Σ l : Cochain M K 0, Σ r : Cochain M L (-1), PLift ((Cochain.ofHom x).comp (mappingCone.fst f).1 (zero_add 1) = -δ 0 1 l + (Cochain.ofHom y).comp (mappingCone.fst f).1 (zero_add 1)) × PLift ((Cochain.ofHom x).comp (mappingCone.snd f) (zero_add 0) = δ (-1) 0 r + l.comp (Cochain.ofHom f) (zero_add 0) + (Cochain.ofHom y).comp (mappingCone.snd f) (zero_add 0)) × ℤ
noncomputable abbrev JBMappingConeHomotopyLiftProperty (x : JBMappingConeHomotopyLift) : Prop := by
  rcases x with ⟨C,c,a,K,L,M,f,⟨h⟩,x,y,l,r,⟨w⟩,⟨z⟩,n⟩
  exact let h := mappingCone.liftHomotopy f x y l r w z; (x).f n = dNext (C := M) (D := (mappingCone f)) n h.hom + prevD (C := M) (D := (mappingCone f)) n h.hom + y.f n
end JBMappingConeHomotopyLiftModels
section JBMappingCoconeRotationModels
open CategoryTheory CategoryTheory.Limits CochainComplex
/-- a cochain map in a category with binary biproducts -/
abbrev JBMappingCoconeRotation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, (K ⟶ L)
noncomputable abbrev JBMappingCoconeRotationProperty (x : JBMappingCoconeRotation) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact let e := mappingCocone.rotateTriangleIso f; e.hom ≫ e.inv = 𝟙 _
end JBMappingCoconeRotationModels
section JBMappingConeHomotopyEquationsModels
open CategoryTheory CategoryTheory.Limits CochainComplex
/-- a cochain complex in a category with binary biproducts -/
abbrev JBMappingConeContractible : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; CochainComplex C ℤ
noncomputable abbrev JBMappingConeContractibleProperty (x : JBMappingConeContractible) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K⟩
  exact let t := mappingCone.homotopyToZeroOfId K; ∀ i j : ℤ, ¬ (ComplexShape.up ℤ).Rel j i → t.hom i j = 0
/-- a cochain map in a category with binary biproducts -/
abbrev JBMappingConeRotationWitness : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, (K ⟶ L)
noncomputable abbrev JBMappingConeRotationWitnessProperty (x : JBMappingConeRotationWitness) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact let t := mappingCone.rotateHomotopyEquivComm₂Homotopy f; ∀ i j : ℤ, ¬ (ComplexShape.up ℤ).Rel j i → t.hom i j = 0
end JBMappingConeHomotopyEquationsModels
section JBDegreewiseSplitRotationsModels
open CategoryTheory CategoryTheory.Limits CochainComplex
/-- a short complex of cochain complexes with a splitting in every degree -/
abbrev JBDoubleRotationSplit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ S : ShortComplex (CochainComplex C ℤ), (∀ n, (S.map (HomologicalComplex.eval C _ n)).Splitting)
noncomputable abbrev JBDoubleRotationSplitProperty (x : JBDoubleRotationSplit) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,S,s⟩
  exact let e := triangleOfDegreewiseSplitRotateRotateIso S s; e.hom ≫ e.inv = 𝟙 _
/-- a cochain map and its degreewise split cone sequence -/
abbrev JBSplitConeRotation0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, (K ⟶ L)
noncomputable abbrev JBSplitConeRotation0Property (x : JBSplitConeRotation0) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact let e := mappingCone.triangleRotateIsoTriangleOfDegreewiseSplit f; e.hom ≫ e.inv = 𝟙 _
/-- a cochain map and its degreewise split cone sequence -/
abbrev JBSplitConeRotation1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, (K ⟶ L)
noncomputable abbrev JBSplitConeRotation1Property (x : JBSplitConeRotation1) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,L,f⟩
  exact let e := mappingCone.trianglehRotateIsoTrianglehOfDegreewiseSplit f; e.hom ≫ e.inv = 𝟙 _
end JBDegreewiseSplitRotationsModels
section JBCompositeConeHomotopiesModels
open CategoryTheory CategoryTheory.Limits CochainComplex
/-- a composable pair of cochain maps in a category with binary biproducts -/
abbrev JBCompositeConeHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, (K ⟶ L) × (L ⟶ M)
noncomputable abbrev JBCompositeConeHomotopyProperty (x : JBCompositeConeHomotopy) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,L,M,f,g⟩
  exact let t := MappingConeCompHomotopyEquiv.homotopyInvHomId f g; ∀ i j : ℤ, ¬ (ComplexShape.up ℤ).Rel j i → t.hom i j = 0
end JBCompositeConeHomotopiesModels
section JBBoundedCochainEndpointsModels
open CategoryTheory CategoryTheory.Limits
/-- a bounded below cochain complex in a category with binary biproducts -/
abbrev JBCochainEndpoint0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; CochainComplex.Plus C
noncomputable abbrev JBCochainEndpoint0Property (x : JBCochainEndpoint0) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K⟩
  exact let p := CochainComplex.Plus.precylinder K; p.i₀ ≫ p.π = 𝟙 K
/-- a bounded below cochain complex in a category with binary biproducts -/
abbrev JBCochainEndpoint1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; CochainComplex.Plus C
noncomputable abbrev JBCochainEndpoint1Property (x : JBCochainEndpoint1) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K⟩
  exact let p := CochainComplex.Plus.prepathObject K; p.ι ≫ p.p₀ = 𝟙 K
end JBBoundedCochainEndpointsModels
section JBSingleComplexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism in a preadditive category with a zero object and binary biproducts -/
abbrev JBSinglePostcompQuotient : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ X : C, Σ Y : C, (X ≅ Y)
noncomputable abbrev JBSinglePostcompQuotientProperty (x : JBSinglePostcompQuotient) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,⟨z⟩,X,Y,f⟩
  exact let e := (((HomotopyCategory.singleFunctors C).functor 0).mapIso f); e.hom ≫ e.inv = 𝟙 _
/-- a preadditive category with a zero object and binary biproducts -/
abbrev JBSinglePostcompQuotientIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; PLift (HasZeroObject C)
noncomputable abbrev JBSinglePostcompQuotientIsoProperty (x : JBSinglePostcompQuotientIso) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,⟨z⟩⟩
  exact let e := HomotopyCategory.singleFunctorsPostcompQuotientIso C; e.hom ≫ e.inv = 𝟙 _
end JBSingleComplexComparisonsModels
section JBBoundedSingleComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an integer degree and an isomorphism in a preadditive category with a zero object and binary biproducts -/
abbrev JBBoundedSingleMapIso0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ X : C, Σ Y : C, ℤ × (X ≅ Y)
noncomputable abbrev JBBoundedSingleMapIso0Property (x : JBBoundedSingleMapIso0) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,⟨z⟩,X,Y,n,f⟩
  exact let e := (HomotopyCategory.Plus.singleFunctor C n).mapIso f; e.hom ≫ e.inv = 𝟙 _
/-- an integer degree and an isomorphism in a preadditive category with a zero object and binary biproducts -/
abbrev JBBoundedSingleMapIso1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ X : C, Σ Y : C, ℤ × (X ≅ Y)
noncomputable abbrev JBBoundedSingleMapIso1Property (x : JBBoundedSingleMapIso1) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,⟨z⟩,X,Y,n,f⟩
  exact let e := (HomotopyCategory.Plus.fullyFaithfulι C).preimageIso ((HomotopyCategory.Plus.ι C).mapIso (((HomotopyCategory.Plus.singleFunctors C).functor n).mapIso f)); e.hom ≫ e.inv = 𝟙 _
end JBBoundedSingleComparisonsModels
section JBCochainCylinderHomotopiesModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex.cylinder
/-- a cochain complex with a cylinder in a category with binary biproducts -/
abbrev JBCylinderDegreeSupport0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, PLift K.HasCylinder
noncomputable abbrev JBCylinderDegreeSupport0Property (x : JBCylinderDegreeSupport0) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,⟨w⟩⟩
  exact let t := HomologicalComplex.cylinder.πCompι₀Homotopy K (fun j => ⟨j-1, by simp⟩); ∀ i j : ℤ, ¬ (ComplexShape.up ℤ).Rel j i → t.hom i j = 0
/-- a cochain complex with a cylinder in a category with binary biproducts -/
abbrev JBCylinderDegreeSupport1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, PLift K.HasCylinder
noncomputable abbrev JBCylinderDegreeSupport1Property (x : JBCylinderDegreeSupport1) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,⟨w⟩⟩
  exact let t := HomologicalComplex.cylinder.homotopy₀₁ K (fun j => ⟨j-1, by simp⟩); ∀ i j : ℤ, ¬ (ComplexShape.up ℤ).Rel j i → t.hom i j = 0
/-- a cochain complex with a cylinder in a category with binary biproducts -/
abbrev JBCylinderDegreeSupport2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ K : CochainComplex C ℤ, PLift K.HasCylinder
noncomputable abbrev JBCylinderDegreeSupport2Property (x : JBCylinderDegreeSupport2) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,K,⟨w⟩⟩
  exact let t := HomologicalComplex.cylinder.πCompι₀Homotopy.nullHomotopy K; ∀ i j : ℤ, ¬ (ComplexShape.up ℤ).Rel j i → t.hom i j = 0
end JBCochainCylinderHomotopiesModels
section JBNullHomotopicComponentsModels
open CategoryTheory CategoryTheory.Limits
/-- a degree minus one family of arrows and a marked degree -/
abbrev JBNullCochainComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ t : (∀ i j, K.X i ⟶ L.X j), PLift (∀ i j, ¬ (ComplexShape.up ℤ).Rel j i → t i j = 0) × ℤ
noncomputable abbrev JBNullCochainComponentProperty (x : JBNullCochainComponent) : Prop := by
  rcases x with ⟨C,c,a,K,L,t,⟨w⟩,n⟩
  exact let h := Homotopy.nullHomotopy (C := K) (D := L) t w; (Homotopy.nullHomotopicMap (C := K) (D := L) t).f n = dNext (C := K) (D := L) n h.hom + prevD (C := K) (D := L) n h.hom + (0 : K ⟶ L).f n
end JBNullHomotopicComponentsModels
section JBDerivedSingleComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an abelian category with a chosen derived category -/
abbrev JBDerivedSingleComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; HasDerivedCategory.{0} C
noncomputable abbrev JBDerivedSingleComparison0Property (x : JBDerivedSingleComparison0) : Prop := by
  rcases x with ⟨C,c,a,d⟩
  exact let e := DerivedCategory.singleFunctorsPostcompQIso C; e.hom ≫ e.inv = 𝟙 _
/-- an abelian category with a chosen derived category -/
abbrev JBDerivedSingleComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; HasDerivedCategory.{0} C
noncomputable abbrev JBDerivedSingleComparison1Property (x : JBDerivedSingleComparison1) : Prop := by
  rcases x with ⟨C,c,a,d⟩
  exact let e := DerivedCategory.singleFunctorsPostcompQhIso C; e.inv ≫ e.hom = 𝟙 _
/-- an abelian category with a chosen derived category and an integer degree -/
abbrev JBDerivedSingleComparison2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : HasDerivedCategory.{0} C, letI := d; ℤ
noncomputable abbrev JBDerivedSingleComparison2Property (x : JBDerivedSingleComparison2) : Prop := by
  rcases x with ⟨C,c,a,d,n⟩
  exact let e := DerivedCategory.singleFunctorIsoCompQh C n; e.hom ≫ e.inv = 𝟙 _
end JBDerivedSingleComparisonsModels
section JBDerivedTriangleReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a short exact sequence of complexes over an abelian category with a chosen derived category -/
abbrev JBDerivedTriangleSES : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : HasDerivedCategory.{0} C, letI := d; Σ S : ShortComplex (CochainComplex C ℤ), PLift S.ShortExact
noncomputable abbrev JBDerivedTriangleSESProperty (x : JBDerivedTriangleSES) : Prop := by
  rcases x with ⟨C,c,a,d,S,⟨h⟩⟩
  exact let e := DerivedCategory.triangleOfSESIso h; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism and a chosen degree over an abelian category with a derived category -/
abbrev JBDerivedBoundedSingleComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : HasDerivedCategory.{0} C, letI := d; Σ X : C, Σ Y : C, ℤ × (X ≅ Y)
noncomputable abbrev JBDerivedBoundedSingleComparisonProperty (x : JBDerivedBoundedSingleComparison) : Prop := by
  rcases x with ⟨C,c,a,d,X,Y,n,f⟩
  exact let e := ((DerivedCategory.Plus.singleFunctors C).functor n).mapIso f; e.hom ≫ e.inv = 𝟙 _
end JBDerivedTriangleReconstructionsModels
section JBBoundedAcyclicMembershipModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism in the bounded below homotopy category of an abelian category -/
abbrev JBBoundedAcyclicRestriction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : HomotopyCategory.Plus C, Σ Y : HomotopyCategory.Plus C, (X ⟶ Y)
noncomputable abbrev JBBoundedAcyclicRestrictionProperty (x : JBBoundedAcyclicRestriction) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact (HomotopyCategory.Plus.subcategoryAcyclic C).trW f ↔ HomotopyCategory.Plus.quasiIso C f
end JBBoundedAcyclicMembershipModels
section JBExtensionExactSequencesModels
open CategoryTheory CategoryTheory.Limits
/-- a short exact sequence in an abelian category with small extension groups, an object and a starting degree -/
abbrev JBExtensionExact0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ h : PLift (HasExt.{0} C), letI := h.down; Σ S : ShortComplex C, PLift S.ShortExact × C × ℕ
noncomputable abbrev JBExtensionExact0Property (x : JBExtensionExact0) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,S,⟨s⟩,X,n⟩
  exact (Abelian.Ext.covariantSequence X s n (n+1) rfl).Exact
/-- a short exact sequence in an abelian category with small extension groups, an object and a starting degree -/
abbrev JBExtensionExact1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ h : PLift (HasExt.{0} C), letI := h.down; Σ S : ShortComplex C, PLift S.ShortExact × C × ℕ
noncomputable abbrev JBExtensionExact1Property (x : JBExtensionExact1) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,S,⟨s⟩,X,n⟩
  exact (Abelian.Ext.contravariantSequence s X n (1+n) rfl).Exact
end JBExtensionExactSequencesModels
section JBStandardDerivedExtensionCoordinatesModels
open CategoryTheory CategoryTheory.Limits
/-- an extension class represented in the constructed derived category -/
abbrev JBConstructedDerivedExtension : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ h : PLift (HasExt.{0} C), letI := h.down; Σ X : C, Σ Y : C, Σ n : ℕ, Abelian.Ext.{0} X Y n
noncomputable abbrev JBConstructedDerivedExtensionProperty (x : JBConstructedDerivedExtension) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X,Y,n,x⟩
  exact letI := HasDerivedCategory.standard C; (Abelian.Ext.homEquiv (X := X) (Y := Y) (n := n)).symm x.hom' = x
end JBStandardDerivedExtensionCoordinatesModels
section JBInjectiveComplexComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism in the bounded below homotopy category of injective objects -/
abbrev JBInjectiveLocalizerComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : HomotopyCategory.Plus (InjectiveObject C), Σ Y : HomotopyCategory.Plus (InjectiveObject C), (X ≅ Y)
noncomputable abbrev JBInjectiveLocalizerComparisonProperty (x : JBInjectiveLocalizerComparison) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f⟩
  exact let e := (HomotopyCategory.Plus.localizerMorphism C).functor.mapIso f; e.hom ≫ e.inv = 𝟙 _
/-- a bounded below complex of injectives over an abelian category with enough injectives -/
abbrev JBInjectiveFibrantComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; PLift (EnoughInjectives C) × CochainComplex.Plus (InjectiveObject C)
noncomputable abbrev JBInjectiveFibrantComparisonProperty (x : JBInjectiveFibrantComparison) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X⟩
  exact let e := (CochainComplex.Plus.fibrantObjectEquivalence C).unitIso.app X; e.hom ≫ e.inv = 𝟙 _
end JBInjectiveComplexComparisonsModels
section JBConnectedComplexRestrictionsModels
open CategoryTheory CategoryTheory.Limits
/-- a chain complex and a cochain complex joined along a connecting arrow -/
abbrev JBConnectedRestrictionGE : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : HasZeroMorphisms C, letI := h; Σ K : ChainComplex C ℕ, Σ L : CochainComplex C ℕ, CochainComplex.ConnectData K L
noncomputable abbrev JBConnectedRestrictionGEProperty (x : JBConnectedRestrictionGE) : Prop := by
  rcases x with ⟨C,c,h,K,L,t⟩
  exact let e := t.restrictionGEIso; e.hom ≫ e.inv = 𝟙 _
/-- a chain complex and a cochain complex joined along a connecting arrow -/
abbrev JBConnectedRestrictionLE : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : HasZeroMorphisms C, letI := h; Σ K : ChainComplex C ℕ, Σ L : CochainComplex C ℕ, CochainComplex.ConnectData K L
noncomputable abbrev JBConnectedRestrictionLEProperty (x : JBConnectedRestrictionLE) : Prop := by
  rcases x with ⟨C,c,h,K,L,t⟩
  exact let e := t.restrictionLEIso; e.inv ≫ e.hom = 𝟙 _
end JBConnectedComplexRestrictionsModels
section JBConnectedComplexHomologyModels
open CategoryTheory CategoryTheory.Limits
/-- a joined complex with homology at corresponding degrees away from the connecting arrow -/
abbrev JBConnectedHomologyPos : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : HasZeroMorphisms C, letI := h; Σ K : ChainComplex C ℕ, Σ L : CochainComplex C ℕ, Σ t : CochainComplex.ConnectData K L, Σ n : ℕ, PLift (NeZero n) × PLift (t.cochainComplex.HasHomology (n : ℤ)) × PLift (L.HasHomology n)
noncomputable abbrev JBConnectedHomologyPosProperty (x : JBConnectedHomologyPos) : Prop := by
  rcases x with ⟨C,c,h,K,L,t,n,⟨w⟩,⟨r⟩,⟨s⟩⟩
  exact let e := t.homologyIsoPos n (n : ℤ) rfl; e.hom ≫ e.inv = 𝟙 _
/-- a joined complex with homology at corresponding degrees away from the connecting arrow -/
abbrev JBConnectedHomologyNeg : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : HasZeroMorphisms C, letI := h; Σ K : ChainComplex C ℕ, Σ L : CochainComplex C ℕ, Σ t : CochainComplex.ConnectData K L, Σ n : ℕ, PLift (NeZero n) × PLift (t.cochainComplex.HasHomology (-((n+1 : ℕ) : ℤ))) × PLift (K.HasHomology n)
noncomputable abbrev JBConnectedHomologyNegProperty (x : JBConnectedHomologyNeg) : Prop := by
  rcases x with ⟨C,c,h,K,L,t,n,⟨w⟩,⟨r⟩,⟨s⟩⟩
  exact let e := t.homologyIsoNeg n (-((n+1 : ℕ) : ℤ)) rfl; e.inv ≫ e.hom = 𝟙 _
end JBConnectedComplexHomologyModels
section JBLETruncationComponentsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a complex with a shape embedding defining upper truncation and a marked interior degree -/
abbrev JBLETruncationComponent0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ _K : HomologicalComplex C t, Σ i : I, PLift e.IsTruncLE × PLift (¬ e.BoundaryLE i)
noncomputable abbrev JBLETruncationComponent0Property (x : JBLETruncationComponent0) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact let e := K.truncLEXIso e (i := i) rfl w; e.hom ≫ e.inv = 𝟙 _
/-- a complex with a shape embedding defining upper truncation and a marked boundary degree -/
abbrev JBLETruncationComponent1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ _K : HomologicalComplex C t, Σ i : I, PLift e.IsTruncLE × PLift (e.BoundaryLE i)
noncomputable abbrev JBLETruncationComponent1Property (x : JBLETruncationComponent1) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact let e := K.truncLEXIsoCycles e (i := i) rfl w; e.hom ≫ e.inv = 𝟙 _
/-- a complex with a shape embedding defining upper truncation and a marked boundary degree -/
abbrev JBLETruncationComponent2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ _K : HomologicalComplex C t, Σ i : I, PLift e.IsTruncLE × PLift (e.BoundaryLE i)
noncomputable abbrev JBLETruncationComponent2Property (x : JBLETruncationComponent2) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact let e := K.truncLE'XIsoCycles e (i := i) rfl w; e.hom ≫ e.inv = 𝟙 _
end JBLETruncationComponentsModels
section JBGETruncationComponentsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a complex with a shape embedding defining lower truncation and a marked interior degree -/
abbrev JBGETruncationComponent0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ _K : HomologicalComplex C t, Σ i : I, PLift e.IsTruncGE × PLift (¬ e.BoundaryGE i)
noncomputable abbrev JBGETruncationComponent0Property (x : JBGETruncationComponent0) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact let e := K.truncGEXIso e (i := i) rfl w; e.hom ≫ e.inv = 𝟙 _
/-- a complex with a shape embedding defining lower truncation and a marked boundary degree -/
abbrev JBGETruncationComponent1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ _K : HomologicalComplex C t, Σ i : I, PLift e.IsTruncGE × PLift (e.BoundaryGE i)
noncomputable abbrev JBGETruncationComponent1Property (x : JBGETruncationComponent1) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact let e := K.truncGEXIsoOpcycles e (i := i) rfl w; e.hom ≫ e.inv = 𝟙 _
/-- a complex with a shape embedding defining lower truncation and a marked boundary degree -/
abbrev JBGETruncationComponent2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ _K : HomologicalComplex C t, Σ i : I, PLift e.IsTruncGE × PLift (e.BoundaryGE i)
noncomputable abbrev JBGETruncationComponent2Property (x : JBGETruncationComponent2) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,i,⟨h⟩,⟨w⟩⟩
  exact let e := K.truncGE'XIsoOpcycles e (i := i) rfl w; e.hom ≫ e.inv = 𝟙 _
end JBGETruncationComponentsModels
section JBTruncationNaturalitySquaresModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a morphism of complexes and an embedding defining a truncation -/
abbrev JBTruncationNaturality0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ K : HomologicalComplex C t, Σ L : HomologicalComplex C t, PLift e.IsTruncGE × (K ⟶ L)
noncomputable abbrev JBTruncationNaturality0Property (x : JBTruncationNaturality0) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,L,⟨h⟩,f⟩
  exact let u := e.πTruncGENatTrans C; (fun {F G : HomologicalComplex C t ⥤ _} (v : F ⟶ G) => F.map f ≫ v.app L = v.app K ≫ G.map f) u
/-- a morphism of complexes and an embedding defining a truncation -/
abbrev JBTruncationNaturality1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ K : HomologicalComplex C t, Σ L : HomologicalComplex C t, PLift e.IsTruncLE × (K ⟶ L)
noncomputable abbrev JBTruncationNaturality1Property (x : JBTruncationNaturality1) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,L,⟨h⟩,f⟩
  exact let u := e.ιTruncLENatTrans C; (fun {F G : HomologicalComplex C t ⥤ _} (v : F ⟶ G) => F.map f ≫ v.app L = v.app K ≫ G.map f) u
/-- a morphism of complexes and an embedding defining a truncation -/
abbrev JBTruncationNaturality2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ K : HomologicalComplex C t, Σ L : HomologicalComplex C t, PLift e.IsTruncGE × (K ⟶ L)
noncomputable abbrev JBTruncationNaturality2Property (x : JBTruncationNaturality2) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,L,⟨h⟩,f⟩
  exact let u := e.restrictionToTruncGE'NatTrans C; (fun {F G : HomologicalComplex C t ⥤ _} (v : F ⟶ G) => F.map f ≫ v.app L = v.app K ≫ G.map f) u
end JBTruncationNaturalitySquaresModels
section JBUpperTruncationExtensionsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a complex and an embedding defining upper truncation -/
abbrev JBUpperTruncationExtension : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, PLift e.IsTruncLE × HomologicalComplex C t
noncomputable abbrev JBUpperTruncationExtensionProperty (x : JBUpperTruncationExtension) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,⟨h⟩,K⟩
  exact let e := K.truncLEIso e; e.hom ≫ e.inv = 𝟙 _
end JBUpperTruncationExtensionsModels
section JBExtendedComplexComparisonMapsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a complex and an embedding of shapes -/
abbrev JBExtendedComplexOpposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ _e : s.Embedding t, HomologicalComplex C s
noncomputable abbrev JBExtendedComplexOppositeProperty (x : JBExtendedComplexOpposite) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K⟩
  exact let e := K.extendOpIso e; e.hom ≫ e.inv = 𝟙 _
/-- an embedding of complex shapes and a source degree -/
abbrev JBExtendedEvaluationIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ _e : s.Embedding t, I
noncomputable abbrev JBExtendedEvaluationIsoProperty (x : JBExtendedEvaluationIso) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,i⟩
  exact let e := e.extendFunctorCompEvalIso C (i := i) rfl; e.hom ≫ e.inv = 𝟙 _
/-- a complex and an optional degree representing the zero object when absent -/
abbrev JBExtendedComponentOpposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ s : ComplexShape I, HomologicalComplex C s × Option I
noncomputable abbrev JBExtendedComponentOppositeProperty (x : JBExtendedComponentOpposite) : Prop := by
  rcases x with ⟨C,c,a,I,s,K,i⟩
  exact let e := HomologicalComplex.extend.XOpIso K i; e.hom ≫ e.inv = 𝟙 _
end JBExtendedComplexComparisonMapsModels
section JBExtensionComponentValuesModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a map of complexes and a marked degree -/
abbrev JBExtendedMapComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ s : ComplexShape I, Σ K : HomologicalComplex C s, Σ L : HomologicalComplex C s, (K ⟶ L) × I
noncomputable abbrev JBExtendedMapComponentProperty (x : JBExtendedMapComponent) : Prop := by
  rcases x with ⟨C,c,a,I,s,K,L,f,i⟩
  exact HomologicalComplex.extend.mapX f (some i) = f.f i
/-- a family of homotopy components and two marked indices -/
abbrev JBExtendedHomotopyComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ s : ComplexShape I, Σ K : HomologicalComplex C s, Σ L : HomologicalComplex C s, (∀ i j, K.X i ⟶ L.X j) × I × I
noncomputable abbrev JBExtendedHomotopyComponentProperty (x : JBExtendedHomotopyComponent) : Prop := by
  rcases x with ⟨C,c,a,I,s,K,L,f,i,j⟩
  exact Homotopy.extend.homAux (K := K) (L := L) f (some i) (some j) = f i j
end JBExtensionComponentValuesModels
section JBExtendedMorphismComparisonsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a morphism into a complex extended along an embedding reflecting the shape relation -/
abbrev JBExtendedMapLiftEquivalence : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ q : PLift e.IsRelIff, letI := q.down; Σ K : HomologicalComplex C t, Σ L : HomologicalComplex C s, (K ⟶ L.extend e)
noncomputable abbrev JBExtendedMapLiftEquivalenceProperty (x : JBExtendedMapLiftEquivalence) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,⟨q⟩,K,L,x⟩
  exact let e := e.homEquiv K L; e.symm (e x) = x
/-- a liftable morphism from the complex restricted along a relation reflecting embedding and a source degree -/
abbrev JBExtendedMapArrowComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ q : PLift e.IsRelIff, letI := q.down; Σ K : HomologicalComplex C t, Σ L : HomologicalComplex C s, Σ f : K.restriction e ⟶ L, PLift (e.HasLift f) × I
noncomputable abbrev JBExtendedMapArrowComparisonProperty (x : JBExtendedMapArrowComparison) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,⟨q⟩,K,L,f,⟨h⟩,i⟩
  exact let e := e.liftExtendfArrowIso f h (i := i) rfl; e.hom ≫ e.inv = 𝟙 _
end JBExtendedMorphismComparisonsModels
section JBExtendedHomotopyComparisonsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- an embedding reflecting the shape relation and a homotopy of maps of complexes -/
abbrev JBExtendedHomotopyEquivalence : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ K : HomologicalComplex C s, Σ L : HomologicalComplex C s, Σ f : K ⟶ L, Σ g : K ⟶ L, PLift e.IsRelIff × Homotopy f g
noncomputable abbrev JBExtendedHomotopyEquivalenceProperty (x : JBExtendedHomotopyEquivalence) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,L,f,g,⟨h⟩,x⟩
  exact let e := Homotopy.extendEquiv (f := f) (g := g) e; e.symm (e x) = x
end JBExtendedHomotopyComparisonsModels
section JBComplexShapeReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- an injective function preserving and reflecting the relation of two complex shapes -/
abbrev JBShapeEmbeddingRecovery : Type _ := Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ f : I → J, PLift (Function.Injective f) × PLift (∀ i j, s.Rel i j ↔ t.Rel (f i) (f j))
noncomputable abbrev JBShapeEmbeddingRecoveryProperty (x : JBShapeEmbeddingRecovery) : Prop := by
  rcases x with ⟨I,J,s,t,f,h,w⟩
  exact Function.Injective (ComplexShape.Embedding.mk' s t f h.down w.down).f
/-- two complementary embeddings of complex shapes -/
abbrev JBComplementaryShapeMap : Type _ := Σ I : Type, Σ J : Type, Σ K : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ u : ComplexShape K, Σ e : s.Embedding u, Σ f : t.Embedding u, PLift (ComplexShape.Embedding.AreComplementary e f)
noncomputable abbrev JBComplementaryShapeMapProperty (x : JBComplementaryShapeMap) : Prop := by
  rcases x with ⟨I,J,K,s,t,u,e,f,⟨h⟩⟩
  exact Function.Bijective (ComplexShape.Embedding.AreComplementary.fromSum e f)
end JBComplexShapeReconstructionsModels
section JBExtendedComplexSplittingsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a degreewise split short complex, a shape embedding and a target degree -/
abbrev JBExtendedSplitting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ _e : s.Embedding t, Σ S : ShortComplex (HomologicalComplex C s), (∀ i, (S.map (HomologicalComplex.eval _ _ i)).Splitting) × J
noncomputable abbrev JBExtendedSplittingProperty (x : JBExtendedSplitting) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,S,q,j⟩
  exact let v := e.splittingExtend q j; let T := (S.map (e.extendFunctor C)).map (HomologicalComplex.eval _ _ j); T.f ≫ v.r = 𝟙 _
end JBExtendedComplexSplittingsModels
section JBBoundaryHomologyComparisonModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a complex and a boundary degree for lower truncation -/
abbrev JBTruncationBoundaryHomology : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ I : Type, Σ J : Type, Σ s : ComplexShape I, Σ t : ComplexShape J, Σ e : s.Embedding t, Σ _K : HomologicalComplex C t, Σ j : I, PLift e.IsTruncGE × PLift (e.BoundaryGE j)
noncomputable abbrev JBTruncationBoundaryHomologyProperty (x : JBTruncationBoundaryHomology) : Prop := by
  rcases x with ⟨C,c,a,I,J,s,t,e,K,j,⟨h⟩,⟨w⟩⟩
  exact IsIso (truncGE.rightHomologyMapData K e (j := j) rfl rfl rfl w).φH
end JBBoundaryHomologyComparisonModels
section JBSnakeOppositeComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- a snake diagram in an abelian category -/
abbrev JBSnakeOppositeComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeOppositeComparison0Property (x : JBSnakeOppositeComparison0) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact let e := S.PIsoUnopOpP'; e.hom ≫ e.inv = 𝟙 _
/-- a snake diagram in an abelian category -/
abbrev JBSnakeOppositeComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeOppositeComparison1Property (x : JBSnakeOppositeComparison1) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact let e := S.P'IsoUnopOpP; e.inv ≫ e.hom = 𝟙 _
/-- a snake diagram in an abelian category -/
abbrev JBSnakeOppositeComparison2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeOppositeComparison2Property (x : JBSnakeOppositeComparison2) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact let e := S.L₂'OpIso; e.hom ≫ e.inv = 𝟙 _
end JBSnakeOppositeComparisonsModels
section JBSnakeColumnKernelMapsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- a snake diagram in an abelian category -/
abbrev JBSnakeColumnKernel0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeColumnKernel0Property (x : JBSnakeColumnKernel0) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.h₀τ₁.lift (KernelFork.ofι S.v₀₁.τ₁ S.w₀₂_τ₁) = 𝟙 _
/-- a snake diagram in an abelian category -/
abbrev JBSnakeColumnKernel1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeColumnKernel1Property (x : JBSnakeColumnKernel1) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.h₀τ₂.lift (KernelFork.ofι S.v₀₁.τ₂ S.w₀₂_τ₂) = 𝟙 _
/-- a snake diagram in an abelian category -/
abbrev JBSnakeColumnKernel2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeColumnKernel2Property (x : JBSnakeColumnKernel2) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.h₀τ₃.lift (KernelFork.ofι S.v₀₁.τ₃ S.w₀₂_τ₃) = 𝟙 _
end JBSnakeColumnKernelMapsModels
section JBSnakeColumnCokernelMapsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- a snake diagram in an abelian category -/
abbrev JBSnakeColumnCokernel0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeColumnCokernel0Property (x : JBSnakeColumnCokernel0) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.h₃τ₁.desc (CokernelCofork.ofπ S.v₂₃.τ₁ S.w₁₃_τ₁) = 𝟙 _
/-- a snake diagram in an abelian category -/
abbrev JBSnakeColumnCokernel1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeColumnCokernel1Property (x : JBSnakeColumnCokernel1) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.h₃τ₂.desc (CokernelCofork.ofπ S.v₂₃.τ₂ S.w₁₃_τ₂) = 𝟙 _
/-- a snake diagram in an abelian category -/
abbrev JBSnakeColumnCokernel2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex.SnakeInput C
noncomputable abbrev JBSnakeColumnCokernel2Property (x : JBSnakeColumnCokernel2) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact S.h₃τ₃.desc (CokernelCofork.ofπ S.v₂₃.τ₃ S.w₁₃_τ₃) = 𝟙 _
end JBSnakeColumnCokernelMapsModels
section JBSplitComplexUniversalMapsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- a short complex with a splitting -/
abbrev JBSplitKernelLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, S.Splitting
noncomputable abbrev JBSplitKernelLiftProperty (x : JBSplitKernelLift) : Prop := by
  rcases x with ⟨C,c,a,S,t⟩
  exact t.fIsKernel.lift (KernelFork.ofι S.f S.zero) = 𝟙 _
/-- a short complex with a splitting -/
abbrev JBSplitCokernelDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, S.Splitting
noncomputable abbrev JBSplitCokernelDescentProperty (x : JBSplitCokernelDescent) : Prop := by
  rcases x with ⟨C,c,a,S,t⟩
  exact t.gIsCokernel.desc (CokernelCofork.ofπ S.g S.zero) = 𝟙 _
end JBSplitComplexUniversalMapsModels
section JBExactComplexSplittingsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- an exact complex with a section of the second arrow and a monic first arrow -/
abbrev JBExactSectionRetraction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, Σ s : S.X₃ ⟶ S.X₂, PLift S.Exact × PLift (s ≫ S.g = 𝟙 _) × PLift (Mono S.f)
noncomputable abbrev JBExactSectionRetractionProperty (x : JBExactSectionRetraction) : Prop := by
  rcases x with ⟨C,c,a,S,s,⟨h⟩,⟨w⟩,⟨u⟩⟩
  exact S.f ≫ (Splitting.ofExactOfSection S h s w u).r = 𝟙 _
/-- an exact complex with a retraction of the first arrow and an epic second arrow -/
abbrev JBExactRetractionSection : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, Σ r : S.X₂ ⟶ S.X₁, PLift S.Exact × PLift (S.f ≫ r = 𝟙 _) × PLift (Epi S.g)
noncomputable abbrev JBExactRetractionSectionProperty (x : JBExactRetractionSection) : Prop := by
  rcases x with ⟨C,c,a,S,r,⟨h⟩,⟨w⟩,⟨u⟩⟩
  exact (Splitting.ofExactOfRetraction S h r w u).s ≫ S.g = 𝟙 _
end JBExactComplexSplittingsModels
section JBInjectiveProjectiveSplittingsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- a short exact sequence with injective first object -/
abbrev JBInjectiveExactSplitting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift S.ShortExact × PLift (Injective S.X₁)
noncomputable abbrev JBInjectiveExactSplittingProperty (x : JBInjectiveExactSplitting) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩,⟨w⟩⟩
  exact S.f ≫ (h.splittingOfInjective).r = 𝟙 _
/-- a short exact sequence with projective last object -/
abbrev JBProjectiveExactSplitting : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift S.ShortExact × PLift (Projective S.X₃)
noncomputable abbrev JBProjectiveExactSplittingProperty (x : JBProjectiveExactSplitting) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩,⟨w⟩⟩
  exact (h.splittingOfProjective).s ≫ S.g = 𝟙 _
end JBInjectiveProjectiveSplittingsModels
section JBZeroEndpointSplittingsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- a short complex with zero first object and invertible second map -/
abbrev JBZeroLeftSplit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (IsZero S.X₁) × PLift (IsIso S.g)
noncomputable abbrev JBZeroLeftSplitProperty (x : JBZeroLeftSplit) : Prop := by
  rcases x with ⟨C,c,a,S,⟨x⟩,⟨y⟩⟩
  exact (Splitting.ofIsZeroOfIsIso S x y).s ≫ S.g = 𝟙 _
/-- a short complex with invertible first map and zero last object -/
abbrev JBZeroRightSplit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (IsIso S.f) × PLift (IsZero S.X₃)
noncomputable abbrev JBZeroRightSplitProperty (x : JBZeroRightSplit) : Prop := by
  rcases x with ⟨C,c,a,S,⟨x⟩,⟨y⟩⟩
  exact S.f ≫ (Splitting.ofIsIsoOfIsZero S x y).r = 𝟙 _
/-- a short complex of three zero objects -/
abbrev JBAllZeroSplit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, PLift (IsZero S.X₁) × PLift (IsZero S.X₂) × PLift (IsZero S.X₃)
noncomputable abbrev JBAllZeroSplitProperty (x : JBAllZeroSplit) : Prop := by
  rcases x with ⟨C,c,a,S,⟨x⟩,⟨y⟩,⟨z⟩⟩
  exact S.f ≫ (Splitting.ofIsZero S x y z).r = 𝟙 _
end JBZeroEndpointSplittingsModels
section JBBiproductComplexRetractionsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- two objects in an abelian category -/
abbrev JBBiproductShortRetraction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; C × C
noncomputable abbrev JBBiproductShortRetractionProperty (x : JBBiproductShortRetraction) : Prop := by
  rcases x with ⟨C,c,a,X,Y⟩
  exact biprod.inl ≫ (Splitting.ofHasBinaryBiproduct X Y).r = 𝟙 X
end JBBiproductComplexRetractionsModels
section JBGradedShortHomologyModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex in a small abelian category -/
abbrev JBShortAbelianImage : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; ShortComplex C
noncomputable abbrev JBShortAbelianImageProperty (x : JBShortAbelianImage) : Prop := by
  rcases x with ⟨C,c,a,S⟩
  exact let e := (ShortComplex.HomologyData.ofAbelian S).iso; e.hom ≫ e.inv = 𝟙 _
/-- an integer cochain complex in a small abelian category -/
abbrev JBGradedCochainFunctor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; CochainComplex C ℤ
noncomputable abbrev JBGradedCochainFunctorProperty (x : JBGradedCochainFunctor) : Prop := by
  rcases x with ⟨C,c,a,K⟩
  exact (HomologicalComplex.gradedHomologyFunctor C (ComplexShape.up ℤ)).map (𝟙 K) = 𝟙 _
end JBGradedShortHomologyModels
section JBLeftBoundaryVanishingModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex with left homology data in a small abelian category -/
abbrev JBLeftCycleBoundary : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, S.LeftHomologyData
noncomputable abbrev JBLeftCycleBoundaryProperty (x : JBLeftCycleBoundary) : Prop := by
  rcases x with ⟨C,c,a,S,h⟩
  exact h.liftH S.f S.zero = 0
/-- a short complex with left homology data in a small abelian category -/
abbrev JBLeftUniversalHomology : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, S.LeftHomologyData
noncomputable abbrev JBLeftUniversalHomologyProperty (x : JBLeftUniversalHomology) : Prop := by
  rcases x with ⟨C,c,a,S,h⟩
  exact h.π ≫ h.hπ'.desc (CokernelCofork.ofπ h.π h.f'_π) = h.π
end JBLeftBoundaryVanishingModels
section JBRightBoundaryVanishingModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex with right homology data in a small abelian category -/
abbrev JBRightCycleBoundary : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, S.RightHomologyData
noncomputable abbrev JBRightCycleBoundaryProperty (x : JBRightCycleBoundary) : Prop := by
  rcases x with ⟨C,c,a,S,h⟩
  exact h.descH S.g S.zero = 0
/-- a short complex with right homology data in a small abelian category -/
abbrev JBRightUniversalHomology : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, S.RightHomologyData
noncomputable abbrev JBRightUniversalHomologyProperty (x : JBRightUniversalHomology) : Prop := by
  rcases x with ⟨C,c,a,S,h⟩
  exact h.hι'.lift (KernelFork.ofι h.ι h.ι_g') ≫ h.ι = h.ι
end JBRightBoundaryVanishingModels
section JBLeftInducedHomologySquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism between short complexes with left homology data in a small abelian category -/
abbrev JBLeftHomologySquare : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, Σ T : ShortComplex C, S.LeftHomologyData × T.LeftHomologyData × (S ⟶ T)
noncomputable abbrev JBLeftHomologySquareProperty (x : JBLeftHomologySquare) : Prop := by
  rcases x with ⟨C,c,a,S,T,h,k,f⟩
  exact let m := ShortComplex.leftHomologyMapData f h k; h.π ≫ m.φH = m.φK ≫ k.π
/-- two short complexes with left homology data and two homotopy components in a small abelian category -/
abbrev JBLeftHomologyNull : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, Σ T : ShortComplex C, S.LeftHomologyData × T.LeftHomologyData × (S.X₂ ⟶ T.X₁) × (S.X₃ ⟶ T.X₂)
noncomputable abbrev JBLeftHomologyNullProperty (x : JBLeftHomologyNull) : Prop := by
  rcases x with ⟨C,c,a,S,T,h,k,u,v⟩
  exact (ShortComplex.LeftHomologyMapData.ofNullHomotopic h k 0 (by simp) u v 0 (by simp)).φH = 0
end JBLeftInducedHomologySquaresModels
section JBRightInducedHomologySquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism between short complexes with right homology data in a small abelian category -/
abbrev JBRightHomologySquare : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, Σ T : ShortComplex C, S.RightHomologyData × T.RightHomologyData × (S ⟶ T)
noncomputable abbrev JBRightHomologySquareProperty (x : JBRightHomologySquare) : Prop := by
  rcases x with ⟨C,c,a,S,T,h,k,f⟩
  exact let m := ShortComplex.rightHomologyMapData f h k; m.φH ≫ k.ι = h.ι ≫ m.φQ
/-- two short complexes with right homology data and two homotopy components in a small abelian category -/
abbrev JBRightHomologyNull : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex C, Σ T : ShortComplex C, S.RightHomologyData × T.RightHomologyData × (S.X₂ ⟶ T.X₁) × (S.X₃ ⟶ T.X₂)
noncomputable abbrev JBRightHomologyNullProperty (x : JBRightHomologyNull) : Prop := by
  rcases x with ⟨C,c,a,S,T,h,k,u,v⟩
  exact (ShortComplex.RightHomologyMapData.ofNullHomotopic h k 0 (by simp) u v 0 (by simp)).φH = 0
end JBRightInducedHomologySquaresModels
section JBIdealRadicalDiagramsModels
open CategoryTheory CategoryTheory.Limits
/-- an ideal in a commutative ring and a natural exponent -/
abbrev JBPowerRadicalDiagram : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Ideal R × ℕ
noncomputable abbrev JBPowerRadicalDiagramProperty (x : JBPowerRadicalDiagram) : Prop := by
  rcases x with ⟨R,r,J,n⟩
  exact (localCohomology.selfLERadicalDiagram J).obj ((localCohomology.idealPowersToSelfLERadical J).obj (Opposite.op n)) = J ^ n
/-- two ideals of a commutative ring with equal radicals and an ideal whose radical contains the first -/
abbrev JBCastRadicalDiagram : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ J : Ideal R, Σ K : Ideal R, PLift (J.radical = K.radical) × localCohomology.SelfLERadical J
noncomputable abbrev JBCastRadicalDiagramProperty (x : JBCastRadicalDiagram) : Prop := by
  rcases x with ⟨R,r,J,K,⟨h⟩,A⟩
  exact (localCohomology.selfLERadicalDiagram K).obj ((localCohomology.SelfLERadical.cast h).obj A) = (localCohomology.selfLERadicalDiagram J).obj A
/-- two ideals of a commutative ring with equal radicals and an ideal whose radical contains the first -/
abbrev JBRadicalDiagramUnit : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ J : Ideal R, Σ K : Ideal R, PLift (J.radical = K.radical) × localCohomology.SelfLERadical J
noncomputable abbrev JBRadicalDiagramUnitProperty (x : JBRadicalDiagramUnit) : Prop := by
  rcases x with ⟨R,r,J,K,⟨h⟩,A⟩
  exact let e := (localCohomology.SelfLERadical.castEquivalence h).unitIso.app A; e.hom ≫ e.inv = 𝟙 _
end JBIdealRadicalDiagramsModels
section JBConcreteCycleRepresentativesModels
open CategoryTheory CategoryTheory.Limits
/-- a short complex of integer modules with a cycle -/
abbrev JBAbCycleLift : Type _ := Σ S : ShortComplex (ModuleCat.{0} ℤ), {x : (forget₂ (ModuleCat.{0} ℤ) Ab).obj S.X₂ // ((forget₂ (ModuleCat.{0} ℤ) Ab).map S.g) x = 0}
noncomputable abbrev JBAbCycleLiftProperty (x : JBAbCycleLift) : Prop := by
  rcases x with ⟨S,⟨x,h⟩⟩
  exact ((forget₂ (ModuleCat.{0} ℤ) Ab).map S.iCycles) (S.cyclesMk x h) = x
/-- a cochain complex of integer modules with a cycle in a specified degree -/
abbrev JBAbCochainLift : Type _ := Σ K : CochainComplex (ModuleCat.{0} ℤ) ℤ, Σ i : ℤ, {x : (forget₂ (ModuleCat.{0} ℤ) Ab).obj (K.X i) // ((forget₂ (ModuleCat.{0} ℤ) Ab).map (K.d i (i+1))) x = 0}
noncomputable abbrev JBAbCochainLiftProperty (x : JBAbCochainLift) : Prop := by
  rcases x with ⟨K,i,⟨x,h⟩⟩
  exact ((forget₂ (ModuleCat.{0} ℤ) Ab).map (K.iCycles i)) (K.cyclesMk x (i+1) ((ComplexShape.up ℤ).next_eq' (show (ComplexShape.up ℤ).Rel i (i+1) from rfl)) h) = x
end JBConcreteCycleRepresentativesModels
section JBFirstPageComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an integer indexed spectral sequence in a small abelian category with a chosen position on its first page -/
abbrev JBFirstPageHomologyIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : ℤ → ComplexShape ℤ, Σ r : ℤ, SpectralSequence C d r × ℤ
noncomputable abbrev JBFirstPageHomologyIsoProperty (x : JBFirstPageHomologyIso) : Prop := by
  rcases x with ⟨C,c,a,d,r,E,i⟩
  exact let e := (SpectralSequence.pageHomologyNatIso C d r r (r+1) i rfl le_rfl).app E; e.hom ≫ e.inv = 𝟙 _
/-- an integer indexed spectral sequence in a small abelian category with a chosen position on its first page and an equal page index -/
abbrev JBFirstPageIndexIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ d : ℤ → ComplexShape ℤ, Σ r : ℤ, SpectralSequence C d r × ℤ × {s : ℤ // r = s}
noncomputable abbrev JBFirstPageIndexIsoProperty (x : JBFirstPageIndexIso) : Prop := by
  rcases x with ⟨C,c,a,d,r,E,i,⟨s,h⟩⟩
  exact let e := E.pageXIsoOfEq i r s h le_rfl; e.hom ≫ e.inv = 𝟙 _
end JBFirstPageComparisonsModels
section JBShortHomologySequenceSegmentsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex.HomologySequence
/-- a short exact sequence of cochain complexes in a small abelian category and an integer degree -/
abbrev JBExactSequenceSegmentTwo : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex (CochainComplex C ℤ), PLift S.ShortExact × ℤ
noncomputable abbrev JBExactSequenceSegmentTwoProperty (x : JBExactSequenceSegmentTwo) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩,i⟩
  exact (composableArrows₂ S i).Exact
/-- a short exact sequence of cochain complexes in a small abelian category and an integer degree -/
abbrev JBExactSequenceSegmentFive : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex (CochainComplex C ℤ), PLift S.ShortExact × ℤ
noncomputable abbrev JBExactSequenceSegmentFiveProperty (x : JBExactSequenceSegmentFive) : Prop := by
  rcases x with ⟨C,c,a,S,⟨h⟩,i⟩
  exact (composableArrows₅ h i (i+1) rfl).Exact
end JBShortHomologySequenceSegmentsModels
section JBHomologySegmentMorphismsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex.HomologySequence
/-- a morphism of short complexes of cochain complexes in a small abelian category and an integer degree -/
abbrev JBHomologySegmentMapTwo : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex (CochainComplex C ℤ), Σ T : ShortComplex (CochainComplex C ℤ), (S ⟶ T) × ℤ
noncomputable abbrev JBHomologySegmentMapTwoProperty (x : JBHomologySegmentMapTwo) : Prop := by
  rcases x with ⟨C,c,a,S,T,f,i⟩
  exact let m := mapComposableArrows₂ f i; _root_.CategoryTheory.ComposableArrows.map' (composableArrows₂ S i) 0 1 ≫ CategoryTheory.ComposableArrows.app' m 1 = CategoryTheory.ComposableArrows.app' m 0 ≫ CategoryTheory.ComposableArrows.map' (composableArrows₂ T i) 0 1
/-- a morphism of short exact sequences of cochain complexes in a small abelian category and an integer degree -/
abbrev JBHomologySegmentMapFive : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ S : ShortComplex (CochainComplex C ℤ), Σ T : ShortComplex (CochainComplex C ℤ), (S ⟶ T) × PLift S.ShortExact × PLift T.ShortExact × ℤ
noncomputable abbrev JBHomologySegmentMapFiveProperty (x : JBHomologySegmentMapFive) : Prop := by
  rcases x with ⟨C,c,a,S,T,f,⟨h⟩,⟨k⟩,i⟩
  exact let m := mapComposableArrows₅ f h k i (i+1) rfl; _root_.CategoryTheory.ComposableArrows.map' (composableArrows₅ h i (i+1) rfl) 0 1 ≫ CategoryTheory.ComposableArrows.app' m 1 = CategoryTheory.ComposableArrows.app' m 0 ≫ CategoryTheory.ComposableArrows.map' (composableArrows₅ k i (i+1) rfl) 0 1
end JBHomologySegmentMorphismsModels
section JBComplexDiagramFunctorsModels
open CategoryTheory CategoryTheory.Limits
/-- a cochain complex in a small abelian category and a degree -/
abbrev JBThreeArrowHomologyFunctor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; CochainComplex C ℤ × ℤ
noncomputable abbrev JBThreeArrowHomologyFunctorProperty (x : JBThreeArrowHomologyFunctor) : Prop := by
  rcases x with ⟨C,c,a,K,i⟩
  exact (HomologicalComplex.HomologySequence.composableArrows₃Functor (c := ComplexShape.up ℤ) C i (i+1)).map (𝟙 K) = 𝟙 _
/-- an endodiagram of cochain complexes with each term satisfying a given property and a chosen object -/
abbrev JBLiftedComplexPropertyFunctor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ P : ObjectProperty C, Σ F : C ⥤ CochainComplex C ℤ, PLift (∀ (X : C) (i : ℤ), P ((F.obj X).X i)) × C
noncomputable abbrev JBLiftedComplexPropertyFunctorProperty (x : JBLiftedComplexPropertyFunctor) : Prop := by
  rcases x with ⟨C,c,a,P,F,⟨h⟩,X⟩
  exact (HomologicalComplex.liftFunctorObjectProperty P F h).map (𝟙 X) = 𝟙 _
end JBComplexDiagramFunctorsModels
section JBDegreewiseLiftObstructionsModels
open CategoryTheory CategoryTheory.Limits CochainComplex.Lifting
/-- a commutative square of cochain complexes in a small abelian category with degreewise lifts and a chosen degree -/
abbrev JBCochainLiftCochain : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ A : CochainComplex C ℤ, Σ B : CochainComplex C ℤ, Σ X : CochainComplex C ℤ, Σ Y : CochainComplex C ℤ, Σ t : A ⟶ X, Σ i : A ⟶ B, Σ p : X ⟶ Y, Σ b : B ⟶ Y, Σ sq : PLift (CommSq t i p b), (∀ n, (sq.down.map (HomologicalComplex.eval _ _ n)).LiftStruct) × ℤ
noncomputable abbrev JBCochainLiftCochainProperty (x : JBCochainLiftCochain) : Prop := by
  rcases x with ⟨C,c,a,A,B,X,Y,t,i,p,b,⟨sq⟩,s,n⟩
  exact (cokernel.π i).f n ≫ (cochain₁ sq s (hπ := cokernel.condition i) (hι := kernel.condition p) (cokernelIsCokernel i) (kernelIsKernel p)).v n (n+1) rfl ≫ (kernel.ι p).f (n+1) = (cocycle₁' sq s).1.v n (n+1) rfl
/-- a commutative square of cochain complexes in a small abelian category with degreewise lifts and a chosen degree -/
abbrev JBCochainLiftCocycle : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ A : CochainComplex C ℤ, Σ B : CochainComplex C ℤ, Σ X : CochainComplex C ℤ, Σ Y : CochainComplex C ℤ, Σ t : A ⟶ X, Σ i : A ⟶ B, Σ p : X ⟶ Y, Σ b : B ⟶ Y, Σ sq : PLift (CommSq t i p b), (∀ n, (sq.down.map (HomologicalComplex.eval _ _ n)).LiftStruct) × ℤ
noncomputable abbrev JBCochainLiftCocycleProperty (x : JBCochainLiftCocycle) : Prop := by
  rcases x with ⟨C,c,a,A,B,X,Y,t,i,p,b,⟨sq⟩,s,n⟩
  exact (cokernel.π i).f n ≫ (cocycle₁ sq s (hπ := cokernel.condition i) (hι := kernel.condition p) (cokernelIsCokernel i) (kernelIsKernel p)).1.v n (n+1) rfl ≫ (kernel.ι p).f (n+1) = (cocycle₁' sq s).1.v n (n+1) rfl
end JBDegreewiseLiftObstructionsModels
section JBInjectiveConeProjectionsModels
open CategoryTheory CategoryTheory.Limits
/-- two cochain complexes in a small abelian category with enough injectives -/
abbrev JBInjectiveCofactorProjection : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; PLift (EnoughInjectives C) × CochainComplex C ℤ × CochainComplex C ℤ
noncomputable abbrev JBInjectiveCofactorProjectionProperty (x : JBInjectiveCofactorProjection) : Prop := by
  rcases x with ⟨C,c,a,⟨e⟩,K,L⟩
  exact QuasiIso (CochainComplex.cm5b.homotopyEquiv K L).hom
end JBInjectiveConeProjectionsModels
section JBFirstBifunctorHomotopyComponentsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a biadditive endobifunctor of a small preadditive category and two cochain complexes admitting a total complex with a homotopy between endomorphisms in the first variable and a degree -/
abbrev JBBifunctorHomotopyLeftComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ K, Σ g : K ⟶ K, Homotopy f g × PLift (HasMapBifunctor K L F (.up ℤ)) × ℤ
noncomputable abbrev JBBifunctorHomotopyLeftComponentProperty (x : JBBifunctorHomotopyLeftComponent) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,f,g,h,⟨t⟩,n⟩
  exact mapBifunctorMapHomotopy.hom₁ h (𝟙 L) F (.up ℤ) n n = 0
/-- a biadditive endobifunctor of a small preadditive category and two cochain complexes admitting a total complex with a homotopy between endomorphisms in the first variable and a degree -/
abbrev JBBifunctorHomotopyLeftMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : K ⟶ K, Σ g : K ⟶ K, Homotopy f g × PLift (HasMapBifunctor K L F (.up ℤ)) × ℤ
noncomputable abbrev JBBifunctorHomotopyLeftMapProperty (x : JBBifunctorHomotopyLeftMap) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,f,g,h,⟨t⟩,n⟩
  exact (mapBifunctorMapHomotopy₁ h (𝟙 L) F (.up ℤ)).hom n n = 0
end JBFirstBifunctorHomotopyComponentsModels
section JBSecondBifunctorHomotopyComponentsModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a biadditive endobifunctor of a small preadditive category and two cochain complexes admitting a total complex with a homotopy between endomorphisms in the second variable and a degree -/
abbrev JBBifunctorHomotopyRightComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : L ⟶ L, Σ g : L ⟶ L, Homotopy f g × PLift (HasMapBifunctor K L F (.up ℤ)) × ℤ
noncomputable abbrev JBBifunctorHomotopyRightComponentProperty (x : JBBifunctorHomotopyRightComponent) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,f,g,h,⟨t⟩,n⟩
  exact mapBifunctorMapHomotopy.hom₂ (𝟙 K) h F (.up ℤ) n n = 0
/-- a biadditive endobifunctor of a small preadditive category and two cochain complexes admitting a total complex with a homotopy between endomorphisms in the second variable and a degree -/
abbrev JBBifunctorHomotopyRightMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ f : L ⟶ L, Σ g : L ⟶ L, Homotopy f g × PLift (HasMapBifunctor K L F (.up ℤ)) × ℤ
noncomputable abbrev JBBifunctorHomotopyRightMapProperty (x : JBBifunctorHomotopyRightMap) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,f,g,h,⟨t⟩,n⟩
  exact (mapBifunctorMapHomotopy₂ (𝟙 K) h F (.up ℤ)).hom n n = 0
end JBSecondBifunctorHomotopyComponentsModels
section JBShiftedBifunctorDiagramsModels
open CategoryTheory CategoryTheory.Limits
/-- a biadditive endobifunctor of a small preadditive category, two cochain complexes and an integer shift -/
abbrev JBBifunctorShiftLeft : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; CochainComplex C ℤ × CochainComplex C ℤ × ℤ
noncomputable abbrev JBBifunctorShiftLeftProperty (x : JBBifunctorShiftLeft) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,n⟩
  exact let e := CochainComplex.mapBifunctorHomologicalComplexShift₁Iso K L F n; e.hom ≫ e.inv = 𝟙 _
/-- a biadditive endobifunctor of a small preadditive category, two cochain complexes and an integer shift -/
abbrev JBBifunctorShiftRight : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; CochainComplex C ℤ × CochainComplex C ℤ × ℤ
noncomputable abbrev JBBifunctorShiftRightProperty (x : JBBifunctorShiftRight) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,n⟩
  exact let e := CochainComplex.mapBifunctorHomologicalComplexShift₂Iso K L F n; e.hom ≫ e.inv = 𝟙 _
end JBShiftedBifunctorDiagramsModels
section JBDoubleComplexComponentDescentModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a double complex in a small preadditive category with a total complex, maps from a diagonal to a common target and a chosen summand -/
abbrev JBTotalCoproductDesc : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : HomologicalComplex₂ C (.up ℤ) (.up ℤ), Σ t : PLift (K.HasTotal (.up ℤ)), letI := t.down; Σ A : C, Σ n : ℤ, (∀ a b : ℤ, ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (a,b) = n → ((K.X a).X b ⟶ A)) × {p : ℤ × ℤ // ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) p = n}
noncomputable abbrev JBTotalCoproductDescProperty (x : JBTotalCoproductDesc) : Prop := by
  rcases x with ⟨C,c,a,K,⟨t⟩,A,n,f,⟨⟨j,k⟩,h⟩⟩
  exact K.ιTotal (.up ℤ) j k n h ≫ K.totalDesc f = f j k h
end JBDoubleComplexComponentDescentModels
section JBBifunctorComponentDescentModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a biadditive endobifunctor and two complexes in a small preadditive category with a total complex, maps from a diagonal to a common target and a chosen summand -/
abbrev JBBifunctorCoproductDesc : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ t : PLift (HasMapBifunctor K L F (.up ℤ)), letI := t.down; Σ A : C, Σ n : ℤ, (∀ a b : ℤ, ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) (a,b) = n → ((F.obj (K.X a)).obj (L.X b) ⟶ A)) × {p : ℤ × ℤ // ComplexShape.π (.up ℤ) (.up ℤ) (.up ℤ) p = n}
noncomputable abbrev JBBifunctorCoproductDescProperty (x : JBBifunctorCoproductDesc) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,⟨t⟩,A,n,f,⟨⟨j,k⟩,h⟩⟩
  exact ιMapBifunctor K L F (.up ℤ) j k n h ≫ mapBifunctorDesc f = f j k h
end JBBifunctorComponentDescentModels
section JBReducedResolutionComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an additive endofunctor on a small preadditive category, a left resolution and an object -/
abbrev JBResolutionRetract : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C, PLift F.Additive × Abelian.LeftResolution F × C
noncomputable abbrev JBResolutionRetractProperty (x : JBResolutionRetract) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,L,X⟩
  exact let e := Abelian.LeftResolution.karoubi.retractArrow L X; e.i ≫ e.r = 𝟙 _
/-- an additive endofunctor on a small idempotent complete preadditive category, a left resolution and two objects -/
abbrev JBResolutionZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C, PLift F.Additive × Abelian.LeftResolution F × PLift (IsIdempotentComplete C) × C × C
noncomputable abbrev JBResolutionZeroProperty (x : JBResolutionZero) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,L,⟨v⟩,X,Y⟩
  exact L.reduced.F.map (0 : X ⟶ Y) = 0
end JBReducedResolutionComparisonsModels
section JBHomotopyQuotientFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a functor to a small abelian category from its cochain complexes inverting homotopy equivalences -/
abbrev JBHomotopyUniversalLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ F : CochainComplex C ℤ ⥤ C, PLift ((HomologicalComplex.homotopyEquivalences C (.up ℤ)).IsInvertedBy F)
noncomputable abbrev JBHomotopyUniversalLiftProperty (x : JBHomotopyUniversalLift) : Prop := by
  rcases x with ⟨C,c,a,F,⟨h⟩⟩
  exact let e := (ComplexShape.up ℤ).strictUniversalPropertyFixedTargetQuotient (fun j => ⟨j-1, by simp⟩) C C; HomotopyCategory.quotient C (.up ℤ) ⋙ e.lift F h = F
/-- an additive endofunctor preserving homology on a small abelian category admitting localization of cochain complexes at quasi-isomorphisms -/
abbrev JBQuasiIsoLocalizationFactor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ F : C ⥤ C, Σ u : PLift F.Additive, letI := u.down; PLift F.PreservesHomology × MorphismProperty.HasLocalization.{0} (HomologicalComplex.quasiIso C (.up ℤ))
noncomputable abbrev JBQuasiIsoLocalizationFactorProperty (x : JBQuasiIsoLocalizationFactor) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,w⟩
  exact let e := F.mapHomologicalComplexUpToQuasiIsoFactors (.up ℤ); e.hom ≫ e.inv = 𝟙 _
end JBHomotopyQuotientFactorizationsModels
section JBCochainTensorUnitComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a small preadditive monoidal category with zero object and biadditive tensor -/
abbrev JBCochainUnitGrading : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ m : MonoidalCategory C, letI := m; PLift (HasZeroObject C) × PLift (curriedTensor C).Additive × PLift (∀ X, ((curriedTensor C).obj X).Additive)
noncomputable abbrev JBCochainUnitGradingProperty (x : JBCochainUnitGrading) : Prop := by
  rcases x with ⟨C,c,a,m,⟨z⟩,⟨u⟩,⟨v⟩⟩
  exact let e := HomologicalComplex.tensorUnitIso C (.up ℤ); e.hom ≫ e.inv = 𝟙 _
/-- a small preadditive monoidal category with zero object, biadditive tensor preserving initial objects in each variable and graded tensor existence, associativity and extensionality hypotheses -/
abbrev JBCochainMonoidalUnit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ m : MonoidalCategory C, letI := m; PLift (HasZeroObject C) × PLift (curriedTensor C).Additive × PLift (∀ X, ((curriedTensor C).obj X).Additive) × PLift (∀ X Y : GradedObject ℤ C, GradedObject.HasTensor X Y) × PLift (∀ X, PreservesColimit (CategoryTheory.Functor.empty.{0} C) ((curriedTensor C).obj X)) × PLift (∀ X, PreservesColimit (CategoryTheory.Functor.empty.{0} C) ((curriedTensor C).flip.obj X)) × PLift (∀ X Y Z W : GradedObject ℤ C, GradedObject.HasTensor₄ObjExt X Y Z W) × PLift (∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensor₁₂Tensor X Y Z) × PLift (∀ X Y Z : GradedObject ℤ C, GradedObject.HasGoodTensorTensor₂₃ X Y Z)
noncomputable abbrev JBCochainMonoidalUnitProperty (x : JBCochainMonoidalUnit) : Prop := by
  rcases x with ⟨C,c,a,m,⟨z⟩,⟨u⟩,⟨v⟩,⟨j⟩,⟨k⟩,⟨l⟩,⟨p⟩,⟨q⟩,⟨r⟩⟩
  exact let e := (HomologicalComplex.Monoidal.inducingFunctorData C (.up ℤ)).εIso; e.hom ≫ e.inv = 𝟙 _
end JBCochainTensorUnitComparisonsModels
section JBLeftTripleTotalDescentModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a biadditive endobifunctor on a small preadditive category and three cochain complexes with the left iterated totalization and its graded coproduct comparison, maps to a common target on one diagonal and a chosen summand -/
abbrev JBLeftTripleTotalDesc : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ w : PLift (HasMapBifunctor K L F (.up ℤ)), letI := w.down; PLift (HasMapBifunctor (mapBifunctor K L F (.up ℤ)) M F (.up ℤ)) × PLift (HasGoodTrifunctor₁₂Obj F F K L M (.up ℤ) (.up ℤ)) × (Σ A : C, Σ n : ℤ, (∀ a b d : ℤ, ComplexShape.r (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) (a,b,d) = n → ((F.obj ((F.obj (K.X a)).obj (L.X b))).obj (M.X d) ⟶ A)) × {p : ℤ × ℤ × ℤ // ComplexShape.r (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) p = n})
noncomputable abbrev JBLeftTripleTotalDescProperty (x : JBLeftTripleTotalDesc) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,M,⟨w⟩,⟨t⟩,⟨g⟩,A,n,f,⟨⟨j,k,l⟩,h⟩⟩
  exact mapBifunctor₁₂.ι F F K L M (.up ℤ) (.up ℤ) j k l n h ≫ mapBifunctor₁₂.mapBifunctor₁₂Desc f = f j k l h
end JBLeftTripleTotalDescentModels
section JBRightTripleTotalDescentModels
open CategoryTheory CategoryTheory.Limits HomologicalComplex
/-- a biadditive endobifunctor on a small preadditive category and three cochain complexes with the right iterated totalization and its graded coproduct comparison, maps to a common target on one diagonal and a chosen summand -/
abbrev JBRightTripleTotalDesc : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C ⥤ C, Σ u : PLift F.Additive, letI := u.down; Σ v : PLift (∀ X, (F.obj X).Additive), letI := v.down; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ M : CochainComplex C ℤ, Σ w : PLift (HasMapBifunctor L M F (.up ℤ)), letI := w.down; PLift (HasMapBifunctor K (mapBifunctor L M F (.up ℤ)) F (.up ℤ)) × PLift (HasGoodTrifunctor₂₃Obj F F K L M (.up ℤ) (.up ℤ) (.up ℤ)) × (Σ A : C, Σ n : ℤ, (∀ a b d : ℤ, ComplexShape.r (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) (a,b,d) = n → ((F.obj (K.X a)).obj ((F.obj (L.X b)).obj (M.X d)) ⟶ A)) × {p : ℤ × ℤ × ℤ // ComplexShape.r (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) (.up ℤ) p = n})
noncomputable abbrev JBRightTripleTotalDescProperty (x : JBRightTripleTotalDesc) : Prop := by
  rcases x with ⟨C,c,a,F,⟨u⟩,⟨v⟩,K,L,M,⟨w⟩,⟨t⟩,⟨g⟩,A,n,f,⟨⟨j,k,l⟩,h⟩⟩
  exact mapBifunctor₂₃.ι F F K L M (.up ℤ) (.up ℤ) (.up ℤ) j k l n h ≫ mapBifunctor₂₃.mapBifunctor₂₃Desc (.up ℤ) f = f j k l h
end JBRightTripleTotalDescentModels
section JBBoundedHomotopyFunctorCompositionModels
open CategoryTheory CategoryTheory.Limits
/-- three additive endofunctors of a small preadditive category and an isomorphism identifying the third with the composite -/
abbrev JBBoundedHomotopyComposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C, Σ G : C ⥤ C, Σ H : C ⥤ C, PLift F.Additive × PLift G.Additive × PLift H.Additive × (F ⋙ G ≅ H)
noncomputable abbrev JBBoundedHomotopyCompositeProperty (x : JBBoundedHomotopyComposite) : Prop := by
  rcases x with ⟨C,c,a,F,G,H,⟨u⟩,⟨v⟩,⟨w⟩,e⟩
  exact let e := CategoryTheory.Functor.mapHomotopyCategoryPlusCompIso e; e.hom ≫ e.inv = 𝟙 _
end JBBoundedHomotopyFunctorCompositionModels
section JBHomComplexClassRepresentationsModels
open CategoryTheory CategoryTheory.Limits
/-- two cochain complexes in a small preadditive category and a cohomology class of a specified degree -/
abbrev JBHomComplexCohomologyClass : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ K : CochainComplex C ℤ, Σ L : CochainComplex C ℤ, Σ n : ℤ, CochainComplex.HomComplex.CohomologyClass K L n
noncomputable abbrev JBHomComplexCohomologyClassProperty (x : JBHomComplexCohomologyClass) : Prop := by
  rcases x with ⟨C,c,a,K,L,n,x⟩
  exact let e := CochainComplex.HomComplex.homologyAddEquiv K L n; e (e.symm x) = x
end JBHomComplexClassRepresentationsModels
section
open CategoryTheory CategoryTheory.Limits
/-- A cone with a chosen index in a diagram of module presheaves. -/
structure ModulePresheafConeData (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  J : Type
  [a : SmallCategory J]
  F : J ⥤ PresheafOfModules.{0} R
  j : J
  t : Cone F
/-- Marked cone of module presheaves. -/
noncomputable abbrev ModulePresheafConeInput (X : Type) [SmallCategory X] : Type 1 :=
  ModulePresheafConeData X
/-- Leg of a module presheaf cone. -/
noncomputable abbrev ModulePresheafConeArrow (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ModulePresheafConeData X, letI := d.a; (d.t.pt ⟶ d.F.obj d.j)
noncomputable abbrev ModulePresheafLimitProject {X : Type} [SmallCategory X] (x : ModulePresheafConeInput X) : ModulePresheafConeArrow X := letI := x.a; let f : x.t.pt ⟶ PresheafOfModules.limitPresheafOfModules x.F := (PresheafOfModules.isLimitLimitCone x.F).lift x.t; ⟨x, f ≫ (PresheafOfModules.limitCone x.F).π.app x.j⟩
noncomputable abbrev ModulePresheafConeLeg {X : Type} [SmallCategory X] (x : ModulePresheafConeInput X) : ModulePresheafConeArrow X := letI := x.a; ⟨x,x.t.π.app x.j⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A cocone with a chosen index in a diagram of module presheaves. -/
structure ModulePresheafCoconeData (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  J : Type
  [a : SmallCategory J]
  F : J ⥤ PresheafOfModules.{0} R
  j : J
  t : Cocone F
/-- Marked cocone of module presheaves. -/
noncomputable abbrev ModulePresheafCoconeInput (X : Type) [SmallCategory X] : Type 1 :=
  ModulePresheafCoconeData X
/-- Leg of a module presheaf cocone. -/
noncomputable abbrev ModulePresheafCoconeArrow (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : ModulePresheafCoconeData X, letI := d.a; (d.F.obj d.j ⟶ d.t.pt)
noncomputable abbrev ModulePresheafColimitDescent {X : Type} [SmallCategory X] (x : ModulePresheafCoconeInput X) : ModulePresheafCoconeArrow X := letI := x.a; let f : PresheafOfModules.colimitPresheafOfModules x.F ⟶ x.t.pt := (PresheafOfModules.isColimitColimitCocone x.F).desc x.t; ⟨x, (PresheafOfModules.colimitCocone x.F).ι.app x.j ≫ f⟩
noncomputable abbrev ModulePresheafCoconeLeg {X : Type} [SmallCategory X] (x : ModulePresheafCoconeInput X) : ModulePresheafCoconeArrow X := letI := x.a; ⟨x,x.t.ι.app x.j⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A map from a filtered module colimit and a local element. -/
structure FilteredModuleMap (X : Type) [SmallCategory X] where
  [i : IsCofiltered X]
  [a : InitiallySmall.{0} X]
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  c : Cocone R
  h : IsColimit c
  N : ModuleCat.{0} c.pt
  f : (PresheafOfModules.colimitFunctor h).obj M ⟶ N
  U : Xᵒᵖ
  z : M.obj U
/-- Marked filtered module colimit map. -/
noncomputable abbrev FilteredModuleMapInput (X : Type) [SmallCategory X] : Type 1 :=
  FilteredModuleMap X
/-- Value of a filtered module colimit map. -/
noncomputable abbrev FilteredModuleMapValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : FilteredModuleMap X, d.N
noncomputable abbrev FilteredModuleAdjoint {X : Type} [SmallCategory X] (x : FilteredModuleMapInput X) : FilteredModuleMapValue X := letI := x.i; letI := x.a; ⟨x, ((PresheafOfModules.colimitAdjunction x.h).homEquiv x.M x.N x.f).app x.U x.z⟩
noncomputable abbrev FilteredModuleAdditive {X : Type} [SmallCategory X] (x : FilteredModuleMapInput X) : FilteredModuleMapValue X := letI := x.i; letI := x.a; ⟨x,(PresheafOfModules.ModuleColimit.homEquiv' x.h (colimit.isColimit x.M.presheaf) x.f.hom.toAddMonoidHom).app x.U x.z⟩
noncomputable abbrev FilteredModuleDirect {X : Type} [SmallCategory X] (x : FilteredModuleMapInput X) : FilteredModuleMapValue X := letI := x.i; letI := x.a; ⟨x,x.f (colimit.ι x.M.presheaf x.U x.z)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A semilinear system of modules and a map out of it. -/
structure SemilinearSectionSystem (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : Xᵒᵖ ⥤ AddCommGrpCat.{0}
  [a : ∀ U, Module (R.obj U) (M.obj U)]
  compat : ∀ ⦃U V : Xᵒᵖ⦄ (f : U ⟶ V) (r : R.obj U) (m : M.obj U),
    M.map f (r • m) = R.map f r • M.map f m
  N : PresheafOfModules.{0} R
  g : M ⟶ N.presheaf
  linear : ∀ U (r : R.obj U) (m : M.obj U), g.app U (r • m) = r • g.app U m
  U : Xᵒᵖ
  z : M.obj U
/-- Marked map of semilinear systems. -/
noncomputable abbrev SemilinearSystemInput (X : Type) [SmallCategory X] : Type 1 :=
  SemilinearSectionSystem X
/-- Local image of a semilinear system. -/
noncomputable abbrev SemilinearSystemValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : SemilinearSectionSystem X, d.N.obj d.U
noncomputable abbrev SemilinearSystemBundled {X : Type} [SmallCategory X] (x : SemilinearSystemInput X) : SemilinearSystemValue X := letI := x.a; let L := PresheafOfModules.ofPresheaf (R := x.R) x.M x.compat; ⟨x,(PresheafOfModules.homMk (M₁ := L) (M₂ := x.N) x.g x.linear).app x.U x.z⟩
noncomputable abbrev SemilinearSystemPointwise {X : Type} [SmallCategory X] (x : SemilinearSystemInput X) : SemilinearSystemValue X := ⟨x,x.g.app x.U x.z⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Compatible local isomorphisms of two module presheaves. -/
structure LocalModuleIsoSystem (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  M : PresheafOfModulesOfCommRing.{0} R
  N : PresheafOfModulesOfCommRing.{0} R
  e : ∀ U, M.obj U ≅ N.obj U
  nat : ∀ ⦃U V : Xᵒᵖ⦄ (f : U ⟶ V), M.map f ≫ (ModuleCat.restrictScalars (R.map f).hom).map (e V).hom = (e U).hom ≫ N.map f
/-- Compatible system of local module isomorphisms. -/
noncomputable abbrev LocalModuleIsoInput (X : Type) [SmallCategory X] : Type 1 :=
  LocalModuleIsoSystem X
/-- Arrow of a local isomorphism system. -/
noncomputable abbrev LocalModuleIsoArrow (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : LocalModuleIsoSystem X, (d.M ⟶ d.N)
noncomputable abbrev LocalModuleIsoRing {X : Type} [SmallCategory X] (x : LocalModuleIsoInput X) : LocalModuleIsoArrow X := ⟨x, (PresheafOfModules.isoMk (M₁ := x.M) (M₂ := x.N) x.e x.nat).hom⟩
noncomputable abbrev LocalModuleIsoComm {X : Type} [SmallCategory X] (x : LocalModuleIsoInput X) : LocalModuleIsoArrow X := ⟨x, (PresheafOfModulesOfCommRing.isoMk (M₁ := x.M) (M₂ := x.N) x.e x.nat).hom⟩
noncomputable abbrev LocalModuleIsoDirect {X : Type} [SmallCategory X] (x : LocalModuleIsoInput X) : LocalModuleIsoArrow X := ⟨x, PresheafOfModulesOfCommRing.homMk (M₁ := x.M) (M₂ := x.N) (fun U => (x.e U).hom) (fun f => x.nat f)⟩
end
section
open CategoryTheory CategoryTheory.Limits
open PresheafOfModulesOfCommRing
/-- A map from a pullback over presheaves of commutative rings. -/
structure CommutativePresheafTransfer (X : Type) [SmallCategory X] where
  Y : Type
  [a : SmallCategory Y]
  F : X ⥤ Y
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  S : Yᵒᵖ ⥤ CommRingCat.{0}
  f : R ⟶ F.op ⋙ S
  M : PresheafOfModulesOfCommRing.{0} R
  N : PresheafOfModulesOfCommRing.{0} S
  g : (PresheafOfModulesOfCommRing.pullback f).obj M ⟶ N
/-- Map from a commutative presheaf pullback. -/
noncomputable abbrev CommutativePresheafTransferInput (X : Type) [SmallCategory X] : Type 1 :=
  CommutativePresheafTransfer X
/-- Map into a commutative presheaf pushforward. -/
noncomputable abbrev CommutativePresheafTransferValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : CommutativePresheafTransfer X, letI := d.a; (d.M ⟶ (PresheafOfModulesOfCommRing.pushforward d.f).obj d.N)
noncomputable abbrev CommutativePresheafTranspose {X : Type} [SmallCategory X] (x : CommutativePresheafTransferInput X) : CommutativePresheafTransferValue X := letI := x.a; let e := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction.{0} x.f; ⟨x, e.homEquiv x.M x.N x.g⟩
noncomputable abbrev CommutativePresheafUnit {X : Type} [SmallCategory X] (x : CommutativePresheafTransferInput X) : CommutativePresheafTransferValue X := letI := x.a; let e := PresheafOfModulesOfCommRing.pullbackPushforwardAdjunction.{0} x.f; ⟨x, e.unit.app x.M ≫ (PresheafOfModulesOfCommRing.pushforward x.f).map x.g⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A local scalar on a precomposed presheaf of commutative rings. -/
structure CommutativeRankOneData (X : Type) [SmallCategory X] where
  Y : Type
  [a : SmallCategory Y]
  F : Y ⥤ X
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  U : Yᵒᵖ
  V : Yᵒᵖ
  i : U ⟶ V
  z : R.obj (F.op.obj U)
/-- Rank one precomposition datum. -/
noncomputable abbrev CommutativeRankOneInput (X : Type) [SmallCategory X] : Type 1 :=
  CommutativeRankOneData X
/-- Scalar after precomposition. -/
noncomputable abbrev CommutativeRankOneValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : CommutativeRankOneData X, letI := d.a; d.R.obj (d.F.op.obj d.V)
noncomputable abbrev CommutativeRankOneRing {X : Type} [SmallCategory X] (x : CommutativeRankOneInput X) : CommutativeRankOneValue X := letI := x.a; let L := PresheafOfModulesOfCommRing.unit x.R; ⟨x, ((PresheafOfModules.pushforward₀OfCommRingCat x.F x.R).obj L).map x.i x.z⟩
noncomputable abbrev CommutativeRankOneComm {X : Type} [SmallCategory X] (x : CommutativeRankOneInput X) : CommutativeRankOneValue X := letI := x.a; let L := PresheafOfModulesOfCommRing.unit x.R; ⟨x, ((PresheafOfModulesOfCommRing.pushforward₀ x.F x.R).obj L).map x.i x.z⟩
noncomputable abbrev CommutativeRankOneScalar {X : Type} [SmallCategory X] (x : CommutativeRankOneInput X) : CommutativeRankOneValue X := letI := x.a; ⟨x, x.R.map (x.F.op.map x.i) x.z⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Choice of left homology data. -/
noncomputable abbrev LeftHomologyObjects (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S : ShortComplex X, S.LeftHomologyData
noncomputable abbrev LeftHomologyChosenIdentity {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,(LeftHomologyMapData.id x.2).φH⟩
noncomputable abbrev LeftHomologyChosenId {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,𝟙 x.2.H⟩
noncomputable abbrev LeftHomologyChosenZero {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,(LeftHomologyMapData.zero x.2 x.2).φH⟩
noncomputable abbrev LeftHomologyChosenNull {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,0⟩
/-- Choice of right homology data. -/
noncomputable abbrev RightHomologyObjects (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S : ShortComplex X, S.RightHomologyData
noncomputable abbrev RightHomologyChosenIdentity {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,(RightHomologyMapData.id x.2).φH⟩
noncomputable abbrev RightHomologyChosenId {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,𝟙 x.2.H⟩
noncomputable abbrev RightHomologyChosenZero {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,(RightHomologyMapData.zero x.2 x.2).φH⟩
noncomputable abbrev RightHomologyChosenNull {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyObjects X) : ArrowsOf X := ⟨x.2.H,x.2.H,0⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Two composable maps of short complexes with left homology data. -/
structure LeftHomologyCompositionData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  U : ShortComplex X
  s : S.LeftHomologyData
  t : T.LeftHomologyData
  u : U.LeftHomologyData
  f : S ⟶ T
  g : T ⟶ U
  a : LeftHomologyMapData f s t
  b : LeftHomologyMapData g t u
/-- Composable pair of left homology maps. -/
noncomputable abbrev LeftHomologyCompositionInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  LeftHomologyCompositionData X
noncomputable abbrev LeftHomologyCompositionInduced {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyCompositionInput X) : ArrowsOf X := ⟨_,_, (LeftHomologyMapData.comp x.a x.b).φH⟩
noncomputable abbrev LeftHomologyCompositionIndividual {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyCompositionInput X) : ArrowsOf X := ⟨_,_,x.a.φH ≫ x.b.φH⟩
/-- Two composable maps of short complexes with right homology data. -/
structure RightHomologyCompositionData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  U : ShortComplex X
  s : S.RightHomologyData
  t : T.RightHomologyData
  u : U.RightHomologyData
  f : S ⟶ T
  g : T ⟶ U
  a : RightHomologyMapData f s t
  b : RightHomologyMapData g t u
/-- Composable pair of right homology maps. -/
noncomputable abbrev RightHomologyCompositionInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  RightHomologyCompositionData X
noncomputable abbrev RightHomologyCompositionInduced {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyCompositionInput X) : ArrowsOf X := ⟨_,_, (RightHomologyMapData.comp x.a x.b).φH⟩
noncomputable abbrev RightHomologyCompositionIndividual {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyCompositionInput X) : ArrowsOf X := ⟨_,_,x.a.φH ≫ x.b.φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Parallel maps of short complexes with left homology data. -/
structure LeftHomologyParallelData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.LeftHomologyData
  t : T.LeftHomologyData
  f : S ⟶ T
  g : S ⟶ T
  a : LeftHomologyMapData f s t
  b : LeftHomologyMapData g s t
/-- Parallel pair of left homology maps. -/
noncomputable abbrev LeftHomologyParallelInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  LeftHomologyParallelData X
noncomputable abbrev LeftHomologyParallelSum {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,(LeftHomologyMapData.add x.a x.b).φH⟩
noncomputable abbrev LeftHomologyParallelAddition {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,x.a.φH + x.b.φH⟩
noncomputable abbrev LeftHomologyParallelDifference {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,(LeftHomologyMapData.add x.a (LeftHomologyMapData.neg x.b)).φH⟩
noncomputable abbrev LeftHomologyParallelSubtraction {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,x.a.φH - x.b.φH⟩
/-- Parallel maps of short complexes with right homology data. -/
structure RightHomologyParallelData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.RightHomologyData
  t : T.RightHomologyData
  f : S ⟶ T
  g : S ⟶ T
  a : RightHomologyMapData f s t
  b : RightHomologyMapData g s t
/-- Parallel pair of right homology maps. -/
noncomputable abbrev RightHomologyParallelInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  RightHomologyParallelData X
noncomputable abbrev RightHomologyParallelSum {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,(RightHomologyMapData.add x.a x.b).φH⟩
noncomputable abbrev RightHomologyParallelAddition {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,x.a.φH + x.b.φH⟩
noncomputable abbrev RightHomologyParallelDifference {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,(RightHomologyMapData.add x.a (RightHomologyMapData.neg x.b)).φH⟩
noncomputable abbrev RightHomologyParallelSubtraction {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyParallelInput X) : ArrowsOf X := ⟨x.s.H,x.t.H,x.a.φH - x.b.φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A map of short complexes with left homology data. -/
structure LeftHomologyDualityData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.LeftHomologyData
  t : T.LeftHomologyData
  f : S ⟶ T
  a : LeftHomologyMapData f s t
/-- Specified left homology arrow. -/
noncomputable abbrev LeftHomologyDualityInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  LeftHomologyDualityData X
noncomputable abbrev LeftHomologyDualityRecovered {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyDualityInput X) : ArrowsOf X := ⟨_,_, (RightHomologyMapData.unop (LeftHomologyMapData.op x.a)).φH⟩
noncomputable abbrev LeftHomologyDualityOriginal {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyDualityInput X) : ArrowsOf X := ⟨_,_,x.a.φH⟩
/-- A map of short complexes with right homology data. -/
structure RightHomologyDualityData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.RightHomologyData
  t : T.RightHomologyData
  f : S ⟶ T
  a : RightHomologyMapData f s t
/-- Specified right homology arrow. -/
noncomputable abbrev RightHomologyDualityInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  RightHomologyDualityData X
noncomputable abbrev RightHomologyDualityRecovered {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyDualityInput X) : ArrowsOf X := ⟨_,_, (LeftHomologyMapData.unop (RightHomologyMapData.op x.a)).φH⟩
noncomputable abbrev RightHomologyDualityOriginal {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyDualityInput X) : ArrowsOf X := ⟨_,_,x.a.φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A morphism between short complexes with vanishing differentials. -/
structure ZeroDifferentialArrow (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  a : S.f = 0
  b : S.g = 0
  c : T.f = 0
  d : T.g = 0
/-- Zero differential chain map. -/
noncomputable abbrev ZeroDifferentialMap (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  ZeroDifferentialArrow X
noncomputable abbrev ZeroDifferentialMiddle {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroDifferentialMap X) : ArrowsOf X := ⟨_,_,x.f.τ₂⟩
noncomputable abbrev ZeroDifferentialLeft {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroDifferentialMap X) : ArrowsOf X := ⟨_,_, (LeftHomologyMapData.ofZeros x.f x.a x.b x.c x.d).φH⟩
noncomputable abbrev ZeroDifferentialRight {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroDifferentialMap X) : ArrowsOf X := ⟨_,_, (RightHomologyMapData.ofZeros x.f x.a x.b x.c x.d).φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A map of short complexes with vanishing initial arrows and chosen kernels. -/
structure KernelHomologyData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  a : S.f = 0
  b : T.f = 0
  c : KernelFork S.g
  d : KernelFork T.g
  i : IsLimit c
  j : IsLimit d
  k : c.pt ⟶ d.pt
  comm : c.ι ≫ f.τ₂ = k ≫ d.ι
/-- Kernel diagram of short complexes. -/
noncomputable abbrev KernelHomologyInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  KernelHomologyData X
noncomputable abbrev KernelHomologyGiven {X : Type} [SmallCategory X] [Preadditive X] (x : KernelHomologyInput X) : ArrowsOf X := ⟨_,_,x.k⟩
noncomputable abbrev KernelHomologyLeft {X : Type} [SmallCategory X] [Preadditive X] (x : KernelHomologyInput X) : ArrowsOf X := ⟨_,_, (LeftHomologyMapData.ofIsLimitKernelFork x.f x.a x.c x.i x.b x.d x.j x.k x.comm).φH⟩
noncomputable abbrev KernelHomologyRight {X : Type} [SmallCategory X] [Preadditive X] (x : KernelHomologyInput X) : ArrowsOf X := ⟨_,_, (RightHomologyMapData.ofIsLimitKernelFork x.f x.a x.c x.i x.b x.d x.j x.k x.comm).φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A map of short complexes with vanishing final arrows and chosen cokernels. -/
structure CokernelHomologyData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  a : S.g = 0
  b : T.g = 0
  c : CokernelCofork S.f
  d : CokernelCofork T.f
  i : IsColimit c
  j : IsColimit d
  k : c.pt ⟶ d.pt
  comm : f.τ₂ ≫ d.π = c.π ≫ k
/-- Cokernel diagram of short complexes. -/
noncomputable abbrev CokernelHomologyInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  CokernelHomologyData X
noncomputable abbrev CokernelHomologyGiven {X : Type} [SmallCategory X] [Preadditive X] (x : CokernelHomologyInput X) : ArrowsOf X := ⟨_,_,x.k⟩
noncomputable abbrev CokernelHomologyLeft {X : Type} [SmallCategory X] [Preadditive X] (x : CokernelHomologyInput X) : ArrowsOf X := ⟨_,_, (LeftHomologyMapData.ofIsColimitCokernelCofork x.f x.a x.c x.i x.b x.d x.j x.k x.comm).φH⟩
noncomputable abbrev CokernelHomologyRight {X : Type} [SmallCategory X] [Preadditive X] (x : CokernelHomologyInput X) : ArrowsOf X := ⟨_,_, (RightHomologyMapData.ofIsColimitCokernelCofork x.f x.a x.c x.i x.b x.d x.j x.k x.comm).φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A chosen kernel when both arrows vanish. -/
structure ZeroKernelComparison (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  a : S.f = 0
  b : S.g = 0
  c : KernelFork S.g
  i : IsLimit c
/-- Kernel choice for a zero differential complex. -/
noncomputable abbrev ZeroKernelChoice (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  ZeroKernelComparison X
noncomputable abbrev ZeroKernelInclusion {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroKernelChoice X) : ArrowsOf X := ⟨_,_,x.c.ι⟩
noncomputable abbrev ZeroKernelLeft {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroKernelChoice X) : ArrowsOf X := ⟨_,_, (LeftHomologyMapData.compatibilityOfZerosOfIsLimitKernelFork x.S x.a x.b x.c x.i).φH⟩
noncomputable abbrev ZeroKernelRight {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroKernelChoice X) : ArrowsOf X := ⟨_,_, (RightHomologyMapData.compatibilityOfZerosOfIsLimitKernelFork x.S x.a x.b x.c x.i).φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A functor preserving chosen left homology data. -/
structure LeftHomologyTransportData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.LeftHomologyData
  t : T.LeftHomologyData
  f : S ⟶ T
  a : LeftHomologyMapData f s t
  F : X ⥤ X
  [i : F.PreservesZeroMorphisms]
  [u : s.IsPreservedBy F]
  [v : t.IsPreservedBy F]
/-- Functorial left homology diagram. -/
noncomputable abbrev LeftHomologyTransportFunctorInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  LeftHomologyTransportData X
noncomputable abbrev LeftHomologyTransportInduced {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyTransportFunctorInput X) : ArrowsOf X := letI := x.i; letI := x.u; letI := x.v; ⟨_,_, (LeftHomologyMapData.map x.a x.F).φH⟩
noncomputable abbrev LeftHomologyTransportImage {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyTransportFunctorInput X) : ArrowsOf X := ⟨_,_,x.F.map x.a.φH⟩
/-- A functor preserving chosen right homology data. -/
structure RightHomologyTransportData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.RightHomologyData
  t : T.RightHomologyData
  f : S ⟶ T
  a : RightHomologyMapData f s t
  F : X ⥤ X
  [i : F.PreservesZeroMorphisms]
  [u : s.IsPreservedBy F]
  [v : t.IsPreservedBy F]
/-- Functorial right homology diagram. -/
noncomputable abbrev RightHomologyTransportFunctorInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  RightHomologyTransportData X
noncomputable abbrev RightHomologyTransportInduced {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyTransportFunctorInput X) : ArrowsOf X := letI := x.i; letI := x.u; letI := x.v; ⟨_,_, (RightHomologyMapData.map x.a x.F).φH⟩
noncomputable abbrev RightHomologyTransportImage {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyTransportFunctorInput X) : ArrowsOf X := ⟨_,_,x.F.map x.a.φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A transformation of endofunctors preserving left homology. -/
structure LeftHomologyNaturalityData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  s : S.LeftHomologyData
  F : X ⥤ X
  G : X ⥤ X
  a : F ⟶ G
  [i : F.PreservesZeroMorphisms]
  [j : G.PreservesZeroMorphisms]
  [u : F.PreservesLeftHomologyOf S]
  [v : G.PreservesLeftHomologyOf S]
/-- Natural left homology diagram. -/
noncomputable abbrev LeftHomologyNaturalityInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  LeftHomologyNaturalityData X
noncomputable abbrev LeftHomologyNaturalityInduced {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyNaturalityInput X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.u; letI := x.v; ⟨_,_, (LeftHomologyMapData.natTransApp x.s x.a).φH⟩
noncomputable abbrev LeftHomologyNaturalityComponent {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyNaturalityInput X) : ArrowsOf X := ⟨_,_,x.a.app x.s.H⟩
/-- A transformation of endofunctors preserving right homology. -/
structure RightHomologyNaturalityData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  s : S.RightHomologyData
  F : X ⥤ X
  G : X ⥤ X
  a : F ⟶ G
  [i : F.PreservesZeroMorphisms]
  [j : G.PreservesZeroMorphisms]
  [u : F.PreservesRightHomologyOf S]
  [v : G.PreservesRightHomologyOf S]
/-- Natural right homology diagram. -/
noncomputable abbrev RightHomologyNaturalityInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  RightHomologyNaturalityData X
noncomputable abbrev RightHomologyNaturalityInduced {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyNaturalityInput X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.u; letI := x.v; ⟨_,_, (RightHomologyMapData.natTransApp x.s x.a).φH⟩
noncomputable abbrev RightHomologyNaturalityComponent {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyNaturalityInput X) : ArrowsOf X := ⟨_,_,x.a.app x.s.H⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A map of short complexes with left homology data and a chosen scalar. -/
structure LeftHomologyScalarData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.LeftHomologyData
  t : T.LeftHomologyData
  f : S ⟶ T
  a : LeftHomologyMapData f s t
  R : Type
  [i : Semiring R]
  [u : CategoryTheory.Linear R X]
  r : R
/-- Scaled left homology arrow. -/
noncomputable abbrev LeftHomologyScalarInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  LeftHomologyScalarData X
noncomputable abbrev LeftHomologyScalarInduced {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyScalarInput X) : ArrowsOf X := letI := x.i; letI := x.u; ⟨_,_, (LeftHomologyMapData.smul x.a x.r).φH⟩
noncomputable abbrev LeftHomologyScalarMultiple {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyScalarInput X) : ArrowsOf X := letI := x.i; letI := x.u; ⟨_,_,x.r • x.a.φH⟩
/-- A map of short complexes with right homology data and a chosen scalar. -/
structure RightHomologyScalarData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  s : S.RightHomologyData
  t : T.RightHomologyData
  f : S ⟶ T
  a : RightHomologyMapData f s t
  R : Type
  [i : Semiring R]
  [u : CategoryTheory.Linear R X]
  r : R
/-- Scaled right homology arrow. -/
noncomputable abbrev RightHomologyScalarInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  RightHomologyScalarData X
noncomputable abbrev RightHomologyScalarInduced {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyScalarInput X) : ArrowsOf X := letI := x.i; letI := x.u; ⟨_,_, (RightHomologyMapData.smul x.a x.r).φH⟩
noncomputable abbrev RightHomologyScalarMultiple {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyScalarInput X) : ArrowsOf X := letI := x.i; letI := x.u; ⟨_,_,x.r • x.a.φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Short complex of vanishing first differential. -/
noncomputable abbrev KernelHomologyComplex (X : Type) [SmallCategory X] [Abelian X] : Type :=
  {S : ShortComplex X // S.f = 0}
noncomputable abbrev KernelHomologyModel {X : Type} [SmallCategory X] [Abelian X] (x : KernelHomologyComplex X) : ArrowsOf X := ⟨_,_,(HomologyData.ofHasKernel x.1 x.2).left.i⟩
noncomputable abbrev KernelHomologyOriginal {X : Type} [SmallCategory X] [Abelian X] (x : KernelHomologyComplex X) : ArrowsOf X := ⟨_,_,kernel.ι x.1.g⟩
/-- Short complex of vanishing second differential. -/
noncomputable abbrev CokernelHomologyComplex (X : Type) [SmallCategory X] [Abelian X] : Type :=
  {S : ShortComplex X // S.g = 0}
noncomputable abbrev CokernelHomologyModel {X : Type} [SmallCategory X] [Abelian X] (x : CokernelHomologyComplex X) : ArrowsOf X := ⟨_,_,(HomologyData.ofHasCokernel x.1 x.2).right.p⟩
noncomputable abbrev CokernelHomologyOriginal {X : Type} [SmallCategory X] [Abelian X] (x : CokernelHomologyComplex X) : ArrowsOf X := ⟨_,_,cokernel.π x.1.f⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A short complex map with epi, invertible and mono components, and source homology data. -/
structure HomologyTransferSourceData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  [i : Epi f.τ₁]
  [j : IsIso f.τ₂]
  [k : Mono f.τ₃]
  h : S.HomologyData
/-- Homology transfer from the source. -/
noncomputable abbrev HomologyTransferSourceInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  HomologyTransferSourceData X
noncomputable abbrev HomologyTransferSourceInduced {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransferSourceInput X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.k; ⟨_,_, (HomologyData.ofEpiOfIsIsoOfMono x.f x.h).iso.hom⟩
noncomputable abbrev HomologyTransferSourceGiven {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransferSourceInput X) : ArrowsOf X := ⟨_,_,x.h.iso.hom⟩
/-- A short complex map with epi, invertible and mono components, and target homology data. -/
structure HomologyTransferTargetData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  [i : Epi f.τ₁]
  [j : IsIso f.τ₂]
  [k : Mono f.τ₃]
  h : T.HomologyData
/-- Homology transfer from the target. -/
noncomputable abbrev HomologyTransferTargetInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  HomologyTransferTargetData X
noncomputable abbrev HomologyTransferTargetInduced {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransferTargetInput X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.k; ⟨_,_, (HomologyData.ofEpiOfIsIsoOfMono' x.f x.h).iso.hom⟩
noncomputable abbrev HomologyTransferTargetGiven {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyTransferTargetInput X) : ArrowsOf X := ⟨_,_,x.h.iso.hom⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A factorisation of the canonical map from cycles to opcycles. -/
structure CycleFactorisation (X : Type) [SmallCategory X] [Abelian X] where
  S : ShortComplex X
  k : KernelFork S.g
  c : CokernelCofork S.f
  a : IsLimit k
  b : IsColimit c
  H : X
  p : k.pt ⟶ H
  i : H ⟶ c.pt
  h : k.ι ≫ c.π = p ≫ i
  [e : Epi p]
  [m : Mono i]
  U : X
  z : U ⟶ H
/-- Marked homology image factorization. -/
noncomputable abbrev CycleImageFactorInput (X : Type) [SmallCategory X] [Abelian X] : Type :=
  CycleFactorisation X
noncomputable abbrev CycleImageFactorImage {X : Type} [SmallCategory X] [Abelian X] (x : CycleImageFactorInput X) : ArrowsOf X := letI := x.e; letI := x.m; ⟨_,_, x.z ≫ (HomologyData.ofEpiMonoFactorisation.isoImage x.S x.a x.b x.h).hom ≫ image.ι (x.S.iCycles ≫ x.S.pOpcycles)⟩
noncomputable abbrev CycleImageFactorInclusion {X : Type} [SmallCategory X] [Abelian X] (x : CycleImageFactorInput X) : ArrowsOf X := letI := x.e; letI := x.m; ⟨_,_, x.z ≫ (HomologyData.ofEpiMonoFactorisation x.S x.a x.b x.h).right.ι ≫ (x.S.isoOpcyclesOfIsColimit x.b).hom⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A homotopy component and an additive endofunctor. -/
structure AdditiveHomotopyData (X : Type) [SmallCategory X] [Preadditive X] where
  I : Type
  c : ComplexShape I
  M : HomologicalComplex X c
  N : HomologicalComplex X c
  f : M ⟶ N
  g : M ⟶ N
  h : Homotopy f g
  i : I
  j : I
  F : X ⥤ X
  [a : F.Additive]
/-- Homotopy transport datum. -/
noncomputable abbrev AdditiveHomotopyInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  AdditiveHomotopyData X
noncomputable abbrev AdditiveHomotopyTransport {X : Type} [SmallCategory X] [Preadditive X] (x : AdditiveHomotopyInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (x.F.mapHomotopy x.h).hom x.i x.j⟩
noncomputable abbrev AdditiveHomotopyImage {X : Type} [SmallCategory X] [Preadditive X] (x : AdditiveHomotopyInput X) : ArrowsOf X := ⟨_,_, x.F.map (x.h.hom x.i x.j)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A homotopy equivalence, degree and additive endofunctor. -/
structure AdditiveHomotopyEquivData (X : Type) [SmallCategory X] [Preadditive X] where
  I : Type
  c : ComplexShape I
  M : HomologicalComplex X c
  N : HomologicalComplex X c
  h : HomotopyEquiv M N
  i : I
  F : X ⥤ X
  [a : F.Additive]
/-- Homotopy equivalence transport datum. -/
noncomputable abbrev AdditiveHomotopyEquivInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  AdditiveHomotopyEquivData X
noncomputable abbrev AdditiveHomotopyEquivForward {X : Type} [SmallCategory X] [Preadditive X] (x : AdditiveHomotopyEquivInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (x.F.mapHomotopyEquiv x.h).hom.f x.i⟩
noncomputable abbrev AdditiveHomotopyEquivImageForward {X : Type} [SmallCategory X] [Preadditive X] (x : AdditiveHomotopyEquivInput X) : ArrowsOf X := ⟨_,_, x.F.map (x.h.hom.f x.i)⟩
noncomputable abbrev AdditiveHomotopyEquivBackward {X : Type} [SmallCategory X] [Preadditive X] (x : AdditiveHomotopyEquivInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (x.F.mapHomotopyEquiv x.h).inv.f x.i⟩
noncomputable abbrev AdditiveHomotopyEquivImageBackward {X : Type} [SmallCategory X] [Preadditive X] (x : AdditiveHomotopyEquivInput X) : ArrowsOf X := ⟨_,_, x.F.map (x.h.inv.f x.i)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A chain map between complexes with specified homotopies to the identities. -/
structure HomotopyCompositionData (X : Type) [SmallCategory X] [Preadditive X] where
  I : Type
  c : ComplexShape I
  M : HomologicalComplex X c
  N : HomologicalComplex X c
  f : M ⟶ M
  g : M ⟶ N
  k : N ⟶ N
  h : Homotopy f (𝟙 M)
  l : Homotopy k (𝟙 N)
  i : I
  j : I
/-- Homotopy composition diagram. -/
noncomputable abbrev HomotopyCompositionInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  HomotopyCompositionData X
noncomputable abbrev HomotopyCompositionLeftAdjusted {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopyCompositionInput X) : ArrowsOf X := ⟨_,_, (x.l.compLeftId x.g).hom x.i x.j⟩
noncomputable abbrev HomotopyCompositionLeftRaw {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopyCompositionInput X) : ArrowsOf X := ⟨_,_, (Homotopy.compLeft x.l x.g).hom x.i x.j⟩
noncomputable abbrev HomotopyCompositionRightAdjusted {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopyCompositionInput X) : ArrowsOf X := ⟨_,_, (x.h.compRightId x.g).hom x.i x.j⟩
noncomputable abbrev HomotopyCompositionRightRaw {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopyCompositionInput X) : ArrowsOf X := ⟨_,_, (Homotopy.compRight x.h x.g).hom x.i x.j⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A homotopy and a relation-reflecting embedding of its shape. -/
structure ShapeHomotopyData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  c : ComplexShape I
  M : HomologicalComplex X c
  N : HomologicalComplex X c
  f : M ⟶ N
  g : M ⟶ N
  h : Homotopy f g
  J : Type
  d : ComplexShape J
  e : c.Embedding d
  [a : e.IsRelIff]
  i : I
  j : I
/-- Homotopy extension datum. -/
noncomputable abbrev ShapeHomotopyInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  ShapeHomotopyData X
noncomputable abbrev ShapeHomotopyExtension {X : Type} [SmallCategory X] [Abelian X] (x : ShapeHomotopyInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (Homotopy.extend x.h x.e).hom (x.e.f x.i) (x.e.f x.j)⟩
noncomputable abbrev ShapeHomotopyExtensionComponent {X : Type} [SmallCategory X] [Abelian X] (x : ShapeHomotopyInput X) : ArrowsOf X := letI := x.a; ⟨_,_, Homotopy.extend.hom x.e x.h.hom (x.e.f x.i) (x.e.f x.j)⟩
noncomputable abbrev ShapeHomotopyRecovered {X : Type} [SmallCategory X] [Abelian X] (x : ShapeHomotopyInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (Homotopy.ofExtend (Homotopy.extend x.h x.e)).hom x.i x.j⟩
noncomputable abbrev ShapeHomotopyOriginal {X : Type} [SmallCategory X] [Abelian X] (x : ShapeHomotopyInput X) : ArrowsOf X := ⟨_,_,x.h.hom x.i x.j⟩
end
section
open CategoryTheory
/-- Graded translation datum. -/
noncomputable abbrev GradedTranslationInput : Type :=
  ℤ × ℤ × ℤ
/-- Optional graded index. -/
noncomputable abbrev PartialGradedIndex : Type :=
  Option ℤ
noncomputable abbrev GradedTranslationOriginal (x : GradedTranslationInput) : PartialGradedIndex := some x.2.2
noncomputable abbrev GradedTranslationIncreasing (x : GradedTranslationInput) : PartialGradedIndex := let e := ComplexShape.embeddingUp'Add x.1 x.2.1; ComplexShape.Embedding.r e (x.2.2 + x.2.1)
noncomputable abbrev GradedTranslationDecreasing (x : GradedTranslationInput) : PartialGradedIndex := let e := ComplexShape.embeddingDown'Add x.1 x.2.1; ComplexShape.Embedding.r e (x.2.2 + x.2.1)
noncomputable abbrev GradedTranslationReverse (x : GradedTranslationInput) : PartialGradedIndex := ComplexShape.Embedding.r ComplexShape.embeddingUpIntDownInt (-x.2.2)
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A boundary degree for lower truncation. -/
structure LowerBoundaryData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  J : Type
  c : ComplexShape I
  d : ComplexShape J
  K : HomologicalComplex X d
  e : c.Embedding d
  j : I
  [a : e.IsTruncGE]
  h : e.BoundaryGE j
/-- Lower truncation boundary datum. -/
noncomputable abbrev LowerBoundaryInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  LowerBoundaryData X
noncomputable abbrev LowerBoundaryDifferential {X : Type} [SmallCategory X] [Abelian X] (x : LowerBoundaryInput X) : ArrowsOf X := letI := x.a; ⟨_,_, HomologicalComplex.truncGE'.d x.K x.e x.j (x.c.next x.j)⟩
noncomputable abbrev LowerBoundaryHomology {X : Type} [SmallCategory X] [Abelian X] (x : LowerBoundaryInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (HomologicalComplex.truncGE'.homologyData x.K x.e (x.c.prev x.j) x.j (x.c.next x.j) rfl rfl x.h).right.g'⟩
noncomputable abbrev LowerBoundaryComparison {X : Type} [SmallCategory X] [Abelian X] (x : LowerBoundaryInput X) : ArrowsOf X := letI := x.a; ⟨_,_, HomologicalComplex.restrictionToTruncGE'.f x.K x.e x.j⟩
noncomputable abbrev LowerBoundaryProjection {X : Type} [SmallCategory X] [Abelian X] (x : LowerBoundaryInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (x.K.restrictionXIso x.e (i := x.j) rfl).hom ≫ x.K.pOpcycles (x.e.f x.j) ≫ (x.K.truncGE'XIsoOpcycles x.e rfl x.h).inv⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A degree away from the boundary of a lower truncation. -/
structure LowerInteriorData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  J : Type
  c : ComplexShape I
  d : ComplexShape J
  K : HomologicalComplex X d
  e : c.Embedding d
  j : I
  [a : e.IsTruncGE]
  h : ¬ e.BoundaryGE j
/-- Lower truncation interior datum. -/
noncomputable abbrev LowerInteriorInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  LowerInteriorData X
noncomputable abbrev LowerInteriorRoundTrip {X : Type} [SmallCategory X] [Abelian X] (x : LowerInteriorInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (x.K.truncGE'XIso x.e rfl x.h).hom ≫ (x.K.truncGE'XIso x.e rfl x.h).inv⟩
noncomputable abbrev LowerInteriorIdentity {X : Type} [SmallCategory X] [Abelian X] (x : LowerInteriorInput X) : ArrowsOf X := letI := x.a; ⟨_,_, 𝟙 (HomologicalComplex.truncGE'.X x.K x.e x.j)⟩
/-- A degree away from the boundary of a upper truncation. -/
structure UpperInteriorData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  J : Type
  c : ComplexShape I
  d : ComplexShape J
  K : HomologicalComplex X d
  e : c.Embedding d
  j : I
  [a : e.IsTruncLE]
  h : ¬ e.BoundaryLE j
/-- Upper truncation interior datum. -/
noncomputable abbrev UpperInteriorInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  UpperInteriorData X
noncomputable abbrev UpperInteriorRoundTrip {X : Type} [SmallCategory X] [Abelian X] (x : UpperInteriorInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (x.K.truncLE'XIso x.e rfl x.h).hom ≫ (x.K.truncLE'XIso x.e rfl x.h).inv⟩
noncomputable abbrev UpperInteriorIdentity {X : Type} [SmallCategory X] [Abelian X] (x : UpperInteriorInput X) : ArrowsOf X := letI := x.a; ⟨_,_, 𝟙 ((x.K.truncLE' x.e).X x.j)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A complex and two degrees of a larger shape. -/
structure ExtensionDegreeData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  J : Type
  c : ComplexShape I
  d : ComplexShape J
  K : HomologicalComplex X c
  e : c.Embedding d
  j : J
  k : J
/-- Complex extension datum. -/
noncomputable abbrev ExtensionDegreeInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  ExtensionDegreeData X
noncomputable abbrev ExtensionDegreeDifferential {X : Type} [SmallCategory X] [Abelian X] (x : ExtensionDegreeInput X) : ArrowsOf X := ⟨_,_,(x.K.extend x.e).d x.j x.k⟩
noncomputable abbrev ExtensionDegreeLookup {X : Type} [SmallCategory X] [Abelian X] (x : ExtensionDegreeInput X) : ArrowsOf X := ⟨_,_,HomologicalComplex.extend.d x.K (x.e.r x.j) (x.e.r x.k)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Chosen homology data at a degree before extension by zero. -/
structure ExtendedHomologyData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  J : Type
  c : ComplexShape I
  d : ComplexShape J
  K : HomologicalComplex X c
  e : c.Embedding d
  j : I
  h : (K.sc' (c.prev j) j (c.next j)).HomologyData
/-- Homology extension datum. -/
noncomputable abbrev ExtendedHomologyInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  ExtendedHomologyData X
noncomputable abbrev ExtendedHomologyCycle {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedHomologyInput X) : ArrowsOf X := let h := HomologicalComplex.extend.homologyData x.K x.e (j := x.j) rfl rfl rfl rfl rfl x.h; ⟨_,_,h.left.i⟩
noncomputable abbrev ExtendedHomologyCycleImage {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedHomologyInput X) : ArrowsOf X := ⟨_,_,x.h.left.i ≫ (x.K.extendXIso x.e (i := x.j) rfl).inv⟩
noncomputable abbrev ExtendedHomologyOpcycle {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedHomologyInput X) : ArrowsOf X := let h := HomologicalComplex.extend.homologyData x.K x.e (j := x.j) rfl rfl rfl rfl rfl x.h; ⟨_,_,h.right.p⟩
noncomputable abbrev ExtendedHomologyOpcycleImage {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedHomologyInput X) : ArrowsOf X := ⟨_,_,(x.K.extendXIso x.e (i := x.j) rfl).hom ≫ x.h.right.p⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A map of complexes and a degree retained by brutal truncation. -/
structure RetainedTermData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  J : Type
  c : ComplexShape I
  d : ComplexShape J
  K : HomologicalComplex X d
  e : c.Embedding d
  j : I
  [a : e.IsRelIff]
  L : HomologicalComplex X d
  f : K ⟶ L
/-- Brutal truncation diagram. -/
noncomputable abbrev RetainedTermInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  RetainedTermData X
noncomputable abbrev BrutalTruncationMapFirst {X : Type} [SmallCategory X] [Abelian X] (x : RetainedTermInput X) : ArrowsOf X := letI := x.a; ⟨_,_, (HomologicalComplex.stupidTruncMap x.f x.e).f (x.e.f x.j) ≫ (x.L.stupidTruncXIso x.e (i := x.j) rfl).hom⟩
noncomputable abbrev BrutalTruncationMapLast {X : Type} [SmallCategory X] [Abelian X] (x : RetainedTermInput X) : ArrowsOf X := letI := x.a; ⟨_,_,(x.K.stupidTruncXIso x.e (i := x.j) rfl).hom ≫ x.f.f (x.e.f x.j)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A map of complexes and an embedding of shapes. -/
structure HomotopyImageData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  c : ComplexShape I
  M : HomologicalComplex X c
  N : HomologicalComplex X c
  f : M ⟶ N
  J : Type
  d : ComplexShape J
  e : c.Embedding d
  [a : e.IsRelIff]
/-- Homotopy category extension diagram. -/
noncomputable abbrev HomotopyImageInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  HomotopyImageData X
/-- Extended homotopy class. -/
noncomputable abbrev HomotopyImageArrow (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  Σ v : HomotopyImageData X, letI := v.a; ((HomotopyCategory.quotient X v.d).obj (v.M.extend v.e) ⟶ (HomotopyCategory.quotient X v.d).obj (v.N.extend v.e))
noncomputable abbrev HomotopyExtensionQuotient {X : Type} [SmallCategory X] [Abelian X] (x : HomotopyImageInput X) : HomotopyImageArrow X := letI := x.a; ⟨x, (x.e.extendHomotopyFunctor X).map ((HomotopyCategory.quotient X x.c).map x.f)⟩
noncomputable abbrev HomotopyQuotientExtension {X : Type} [SmallCategory X] [Abelian X] (x : HomotopyImageInput X) : HomotopyImageArrow X := letI := x.a; ⟨x, (HomotopyCategory.quotient X x.d).map (HomologicalComplex.extendMap x.f x.e)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Chosen kernel and cokernel at a degree of the smaller shape. -/
structure ExtendedForkData (X : Type) [SmallCategory X] [Abelian X] where
  I : Type
  J : Type
  c : ComplexShape I
  d : ComplexShape J
  K : HomologicalComplex X c
  e : c.Embedding d
  j : I
  u : KernelFork (K.d j (c.next j))
  v : CokernelCofork (K.d (c.prev j) j)
  a : IsLimit u
  b : IsColimit v
/-- Degreewise extension datum. -/
noncomputable abbrev ExtendedForkInput (X : Type) [SmallCategory X] [Abelian X] : Type 1 :=
  ExtendedForkData X
noncomputable abbrev ExtendedForkKernelComparison {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedForkInput X) : ArrowsOf X := ⟨_,_, (HomologicalComplex.extend.leftHomologyData.isLimitKernelFork x.K x.e (j := x.j) rfl rfl rfl x.u x.a).lift (HomologicalComplex.extend.leftHomologyData.kernelFork x.K x.e (j := x.j) rfl rfl rfl x.u)⟩
noncomputable abbrev ExtendedForkKernelIdentity {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedForkInput X) : ArrowsOf X := ⟨_,_,𝟙 x.u.pt⟩
noncomputable abbrev ExtendedForkCokernelComparison {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedForkInput X) : ArrowsOf X := ⟨_,_, (HomologicalComplex.extend.rightHomologyData.isColimitCokernelCofork x.K x.e (j := x.j) rfl rfl rfl x.v x.b).desc (HomologicalComplex.extend.rightHomologyData.cokernelCofork x.K x.e (j := x.j) rfl rfl rfl x.v)⟩
noncomputable abbrev ExtendedForkCokernelIdentity {X : Type} [SmallCategory X] [Abelian X] (x : ExtendedForkInput X) : ArrowsOf X := ⟨_,_,𝟙 x.v.pt⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A chosen cokernel when both arrows vanish. -/
structure ZeroCokernelComparison (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  a : S.f = 0
  b : S.g = 0
  c : CokernelCofork S.f
  i : IsColimit c
/-- Cokernel choice for a zero differential complex. -/
noncomputable abbrev ZeroCokernelChoice (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  ZeroCokernelComparison X
noncomputable abbrev ZeroCokernelProjection {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroCokernelChoice X) : ArrowsOf X := ⟨_,_,x.c.π⟩
noncomputable abbrev ZeroCokernelLeft {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroCokernelChoice X) : ArrowsOf X := ⟨_,_, (LeftHomologyMapData.compatibilityOfZerosOfIsColimitCokernelCofork x.S x.a x.b x.c x.i).φH⟩
noncomputable abbrev ZeroCokernelRight {X : Type} [SmallCategory X] [Preadditive X] (x : ZeroCokernelChoice X) : ArrowsOf X := ⟨_,_, (RightHomologyMapData.compatibilityOfZerosOfIsColimitCokernelCofork x.S x.a x.b x.c x.i).φH⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A map with epic, invertible and monic components and left homology data at both ends. -/
structure LeftHomologyTransferPair (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  [i : Epi f.τ₁]
  [j : IsIso f.τ₂]
  [k : Mono f.τ₃]
  s : S.LeftHomologyData
  t : T.LeftHomologyData
/-- Bidirectional left homology transfer. -/
noncomputable abbrev LeftHomologyTransferDiagram (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  LeftHomologyTransferPair X
noncomputable abbrev LeftHomologyTransferForward {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyTransferDiagram X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.k; ⟨_,_, (LeftHomologyMapData.ofEpiOfIsIsoOfMono x.f x.s).φH⟩
noncomputable abbrev LeftHomologyTransferForwardIdentity {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyTransferDiagram X) : ArrowsOf X := ⟨_,_, 𝟙 x.s.H⟩
noncomputable abbrev LeftHomologyTransferBackward {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyTransferDiagram X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.k; ⟨_,_, (LeftHomologyMapData.ofEpiOfIsIsoOfMono' x.f x.t).φH⟩
noncomputable abbrev LeftHomologyTransferBackwardIdentity {X : Type} [SmallCategory X] [Preadditive X] (x : LeftHomologyTransferDiagram X) : ArrowsOf X := ⟨_,_, 𝟙 x.t.H⟩
/-- A map with epic, invertible and monic components and right homology data at both ends. -/
structure RightHomologyTransferPair (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  [i : Epi f.τ₁]
  [j : IsIso f.τ₂]
  [k : Mono f.τ₃]
  s : S.RightHomologyData
  t : T.RightHomologyData
/-- Bidirectional right homology transfer. -/
noncomputable abbrev RightHomologyTransferDiagram (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  RightHomologyTransferPair X
noncomputable abbrev RightHomologyTransferForward {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyTransferDiagram X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.k; ⟨_,_, (RightHomologyMapData.ofEpiOfIsIsoOfMono x.f x.s).φH⟩
noncomputable abbrev RightHomologyTransferForwardIdentity {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyTransferDiagram X) : ArrowsOf X := ⟨_,_, 𝟙 x.s.H⟩
noncomputable abbrev RightHomologyTransferBackward {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyTransferDiagram X) : ArrowsOf X := letI := x.i; letI := x.j; letI := x.k; ⟨_,_, (RightHomologyMapData.ofEpiOfIsIsoOfMono' x.f x.t).φH⟩
noncomputable abbrev RightHomologyTransferBackwardIdentity {X : Type} [SmallCategory X] [Preadditive X] (x : RightHomologyTransferDiagram X) : ArrowsOf X := ⟨_,_, 𝟙 x.t.H⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Split short complex. -/
noncomputable abbrev ChosenComplexSplitting (X : Type) [SmallCategory X] [Abelian X] : Type :=
  Σ S : ShortComplex X, S.Splitting
noncomputable abbrev ChosenComplexSplittingComparison {X : Type} [SmallCategory X] [Abelian X] (x : ChosenComplexSplitting X) : ArrowsOf X := ⟨_,_,(Splitting.homologyData x.2).iso.hom⟩
noncomputable abbrev ChosenComplexSplittingZero {X : Type} [SmallCategory X] [Abelian X] (x : ChosenComplexSplitting X) : ArrowsOf X := ⟨_,_,𝟙 (Splitting.leftHomologyData x.2).H⟩
noncomputable abbrev ChosenComplexSplittingBiprod {X : Type} [SmallCategory X] [Abelian X] (x : ChosenComplexSplitting X) : ArrowsOf X := ⟨_,_,(Splitting.isoBinaryBiproduct x.2).hom⟩
noncomputable abbrev ChosenComplexSplittingLift {X : Type} [SmallCategory X] [Abelian X] (x : ChosenComplexSplitting X) : ArrowsOf X := ⟨_,_,biprod.lift x.2.r x.1.g⟩
noncomputable abbrev ChosenComplexSplittingDual {X : Type} [SmallCategory X] [Abelian X] (x : ChosenComplexSplitting X) : ArrowsOf X := ⟨_,_,(Splitting.unop (Splitting.op x.2)).r⟩
noncomputable abbrev ChosenComplexSplittingRetract {X : Type} [SmallCategory X] [Abelian X] (x : ChosenComplexSplitting X) : ArrowsOf X := ⟨_,_,x.2.r⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Transport diagram of split complexes. -/
noncomputable abbrev SplitComplexIsoDiagram (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S T : ShortComplex X, S.Splitting × (S ≅ T)
noncomputable abbrev SplitComplexIsoSection {X : Type} [SmallCategory X] [Preadditive X] (x : SplitComplexIsoDiagram X) : ArrowsOf X := let h := x.2.2.1; let e := x.2.2.2; ⟨_,_, (Splitting.ofIso h e).s⟩
noncomputable abbrev SplitComplexIsoConjugate {X : Type} [SmallCategory X] [Preadditive X] (x : SplitComplexIsoDiagram X) : ArrowsOf X := let h := x.2.2.1; let e := x.2.2.2; ⟨_,_, e.inv.τ₃ ≫ h.s ≫ e.hom.τ₂⟩
/-- Functorial splitting diagram. -/
noncomputable abbrev SplitComplexFunctorDiagram (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S : ShortComplex X, S.Splitting × {F : X ⥤ X // F.Additive}
noncomputable abbrev SplitComplexFunctorSection {X : Type} [SmallCategory X] [Preadditive X] (x : SplitComplexFunctorDiagram X) : ArrowsOf X := letI := x.2.2.property; ⟨_,_, (Splitting.map x.2.1 x.2.2.val).s⟩
noncomputable abbrev SplitComplexFunctorImage {X : Type} [SmallCategory X] [Preadditive X] (x : SplitComplexFunctorDiagram X) : ArrowsOf X := ⟨_,_, x.2.2.val.map x.2.1.s⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Homology comparison diagram. -/
noncomputable abbrev HomologyChangeOfComplex (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ S T : ShortComplex X, (S ≅ T) × S.HomologyData × T.HomologyData
noncomputable abbrev HomologyChangeCyclesIso {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, (cyclesMapIso' e a.left b.left).hom⟩
noncomputable abbrev HomologyChangeCyclesMap {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, cyclesMap' e.hom a.left b.left⟩
noncomputable abbrev HomologyChangeOpcyclesIso {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, (opcyclesMapIso' e a.right b.right).hom⟩
noncomputable abbrev HomologyChangeOpcyclesMap {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, opcyclesMap' e.hom a.right b.right⟩
noncomputable abbrev HomologyChangeLeftIso {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, (leftHomologyMapIso' e a.left b.left).hom⟩
noncomputable abbrev HomologyChangeLeftMap {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, leftHomologyMap' e.hom a.left b.left⟩
noncomputable abbrev HomologyChangeRightIso {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, (rightHomologyMapIso' e a.right b.right).hom⟩
noncomputable abbrev HomologyChangeRightMap {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, rightHomologyMap' e.hom a.right b.right⟩
noncomputable abbrev HomologyChangeFullIso {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, (homologyMapIso' e a b).hom⟩
noncomputable abbrev HomologyChangeFullMap {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyChangeOfComplex X) : ArrowsOf X := let e := x.2.2.1; let a := x.2.2.2.1; let b := x.2.2.2.2; ⟨_,_, homologyMap' e.hom a b⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
noncomputable abbrev SnakeSequenceMiddleArrow {X : Type} [SmallCategory X] [Abelian X] (x : JESnakeInputOf X) : ArrowsOf X := ⟨_,_, (SnakeInput.composableArrows x).map' 2 3⟩
noncomputable abbrev SnakeSequenceFunctorArrow {X : Type} [SmallCategory X] [Abelian X] (x : JESnakeInputOf X) : ArrowsOf X := ⟨_,_, (SnakeInput.composableArrowsFunctor.obj x).map' 2 3⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A comparison of left and right homology known to be invertible. -/
structure HomologyAgreementData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  l : S.LeftHomologyData
  r : S.RightHomologyData
  [h : IsIso (leftRightHomologyComparison' l r)]
/-- Compatible homology pair. -/
noncomputable abbrev HomologyAgreementInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  HomologyAgreementData X
noncomputable abbrev HomologyAgreementIso {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyAgreementInput X) : ArrowsOf X := letI := x.h; ⟨_,_, (HomologyData.ofIsIsoLeftRightHomologyComparison' x.l x.r).iso.hom⟩
noncomputable abbrev HomologyAgreementMap {X : Type} [SmallCategory X] [Preadditive X] (x : HomologyAgreementInput X) : ArrowsOf X := ⟨_,_, leftRightHomologyComparison' x.l x.r⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A scalar acting on a short complex homotopy. -/
structure ShortHomotopyScalarData (X : Type) [SmallCategory X] [Preadditive X] where
  S : ShortComplex X
  T : ShortComplex X
  f : S ⟶ T
  g : S ⟶ T
  h : ShortComplex.Homotopy f g
  R : Type
  [a : Semiring R]
  [b : CategoryTheory.Linear R X]
  r : R
/-- Scaled short complex homotopy. -/
noncomputable abbrev ShortHomotopyScalarInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  ShortHomotopyScalarData X
noncomputable abbrev ShortHomotopyScalarFirst {X : Type} [SmallCategory X] [Preadditive X] (x : ShortHomotopyScalarInput X) : ArrowsOf X := letI := x.a; letI := x.b; ⟨_,_, (ShortComplex.Homotopy.smul x.h x.r).h₁⟩
noncomputable abbrev ShortHomotopyComponentFirst {X : Type} [SmallCategory X] [Preadditive X] (x : ShortHomotopyScalarInput X) : ArrowsOf X := letI := x.a; letI := x.b; ⟨_,_, x.r • x.h.h₁⟩
noncomputable abbrev ShortHomotopyScalarSecond {X : Type} [SmallCategory X] [Preadditive X] (x : ShortHomotopyScalarInput X) : ArrowsOf X := letI := x.a; letI := x.b; ⟨_,_, (ShortComplex.Homotopy.smul x.h x.r).h₂⟩
noncomputable abbrev ShortHomotopyComponentSecond {X : Type} [SmallCategory X] [Preadditive X] (x : ShortHomotopyScalarInput X) : ArrowsOf X := letI := x.a; letI := x.b; ⟨_,_, x.r • x.h.h₂⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- An isomorphism of finite complexes with a chosen consecutive triple. -/
structure ConsecutiveTripleData (X : Type) [SmallCategory X] [Preadditive X] where
  n : ℕ
  S : ComposableArrows X n
  T : ComposableArrows X n
  e : S ≅ T
  a : S.IsComplex
  b : T.IsComplex
  i : ℕ
  h : i + 2 ≤ n
/-- Marked triple of isomorphic complexes. -/
noncomputable abbrev ConsecutiveTripleInput (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  ConsecutiveTripleData X
noncomputable abbrev ConsecutiveTripleMiddle {X : Type} [SmallCategory X] [Preadditive X] (x : ConsecutiveTripleInput X) : ArrowsOf X := ⟨_,_, (ComposableArrows.scMapIso x.e x.a x.b x.i x.h).hom.τ₂⟩
noncomputable abbrev ConsecutiveTripleExplicit {X : Type} [SmallCategory X] [Preadditive X] (x : ConsecutiveTripleInput X) : ArrowsOf X := ⟨_,_, (ComposableArrows.sc'MapIso x.e x.a x.b x.i (x.i + 1) (x.i + 2) rfl rfl x.h).hom.τ₂⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Marked differential graded object. -/
noncomputable abbrev GradedDifferentialPoint (X : Type) [SmallCategory X] [Preadditive X] : Type :=
  Σ b : ℤ, DifferentialObject ℤ (GradedObjectWithShift b X) × ℤ
noncomputable abbrev GradedDifferentialUnit {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialPoint X) : ArrowsOf X := ⟨_,_,((HomologicalComplex.dgoEquivHomologicalComplexUnitIso x.1 X).hom.app x.2.1).f x.2.2⟩
noncomputable abbrev GradedDifferentialEquiv {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialPoint X) : ArrowsOf X := ⟨_,_,((HomologicalComplex.dgoEquivHomologicalComplex x.1 X).unitIso.hom.app x.2.1).f x.2.2⟩
noncomputable abbrev GradedDifferentialId {X : Type} [SmallCategory X] [Preadditive X] (x : GradedDifferentialPoint X) : ArrowsOf X := ⟨_,_,𝟙 (x.2.1.obj x.2.2)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A complex all of whose terms belong to a full subcategory. -/
structure TermwisePropertyData (X : Type) [SmallCategory X] [Preadditive X] where
  I : Type
  c : ComplexShape I
  K : HomologicalComplex X c
  P : ObjectProperty X
  h : ∀ i, P (K.X i)
  i : I
  j : I
/-- Termwise subcategory datum. -/
noncomputable abbrev TermwisePropertyInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  TermwisePropertyData X
noncomputable abbrev TermwisePropertyLift {X : Type} [SmallCategory X] [Preadditive X] (x : TermwisePropertyInput X) : ArrowsOf X := ⟨_,_, ((HomologicalComplex.liftObjectProperty x.P x.K x.h).d x.i x.j).hom⟩
noncomputable abbrev TermwisePropertyOriginal {X : Type} [SmallCategory X] [Preadditive X] (x : TermwisePropertyInput X) : ArrowsOf X := ⟨_,_, x.K.d x.i x.j⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- Marked arrow of cochain complexes. -/
noncomputable abbrev ConeDiagramPoint (X : Type) [SmallCategory X] [Abelian X] : Type :=
  ComposableArrows (CochainComplex X ℤ) 1 × ℤ
noncomputable abbrev ConeDiagramFunctor {X : Type} [SmallCategory X] [Abelian X] (x : ConeDiagramPoint X) : ArrowsOf X := ⟨_,_, ((HomotopyCategory.composableArrowsFunctor X).obj x.1).d x.2 (x.2+1)⟩
noncomputable abbrev ConeDiagramExplicit {X : Type} [SmallCategory X] [Abelian X] (x : ConeDiagramPoint X) : ArrowsOf X := ⟨_,_, (CochainComplex.mappingCone (x.1.map' 0 1)).d x.2 (x.2+1)⟩
end
section
open CategoryTheory CategoryTheory.Limits CategoryTheory.ShortComplex
/-- A natural transformation of additive endofunctors evaluated on a complex. -/
structure HomotopyTransformationData (X : Type) [SmallCategory X] [Preadditive X] where
  I : Type
  c : ComplexShape I
  K : HomologicalComplex X c
  F : X ⥤ X
  G : X ⥤ X
  [a : F.Additive]
  [b : G.Additive]
  t : F ⟶ G
/-- Homotopy transformation datum. -/
noncomputable abbrev HomotopyTransformationInput (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  HomotopyTransformationData X
/-- Class of a transformation component. -/
noncomputable abbrev HomotopyTransformationClass (X : Type) [SmallCategory X] [Preadditive X] : Type 1 :=
  Σ d : HomotopyTransformationData X, letI := d.a; letI := d.b; ((HomotopyCategory.quotient X d.c).obj ((d.F.mapHomologicalComplex d.c).obj d.K) ⟶ (HomotopyCategory.quotient X d.c).obj ((d.G.mapHomologicalComplex d.c).obj d.K))
noncomputable abbrev HomotopyTransformationComponent {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopyTransformationInput X) : HomotopyTransformationClass X := letI := x.a; letI := x.b; ⟨x, (NatTrans.mapHomotopyCategory x.t x.c).app ((HomotopyCategory.quotient X x.c).obj x.K)⟩
noncomputable abbrev HomotopyTransformationQuotient {X : Type} [SmallCategory X] [Preadditive X] (x : HomotopyTransformationInput X) : HomotopyTransformationClass X := letI := x.a; letI := x.b; ⟨x, (HomotopyCategory.quotient X x.c).map ((NatTrans.mapHomologicalComplex x.t x.c).app x.K)⟩
end
section
open CategoryTheory
/-- Marked abelian group equivalence. -/
noncomputable abbrev AdditiveCategoryPoint : Type 1 :=
  Σ M N : AddCommGrpCat.{0}, (M ≃+ N) × M
/-- Image point of an abelian group equivalence. -/
noncomputable abbrev AdditiveCategoryValue : Type 1 :=
  Σ d : AdditiveCategoryPoint, d.2.1
noncomputable abbrev AdditiveCategoryEvaluation (x : AdditiveCategoryPoint) : AdditiveCategoryValue := let e := x.2.2.1; let y := x.2.2.2; ⟨x,e y⟩
noncomputable abbrev AdditiveCategoryRecovered (x : AdditiveCategoryPoint) : AdditiveCategoryValue := let e := x.2.2.1; let y := x.2.2.2; ⟨x, CategoryTheory.Iso.addCommGroupIsoToAddEquiv (AddEquiv.toAddCommGrpIso e) y⟩
noncomputable abbrev AdditiveCategoryHom (x : AdditiveCategoryPoint) : AdditiveCategoryValue := let e := x.2.2.1; let y := x.2.2.2; ⟨x, AddCommGrpCat.homAddEquiv (AddEquiv.toAddCommGrpIso e).hom y⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked commutative bialgebra equivalence. -/
noncomputable abbrev BialgebraCategoryPoint (X : Type) [CommRing X] : Type 1 :=
  Σ M N : CommBialgCat.{0} X, (M ≃ₐc[X] N) × M
/-- Image point of a commutative bialgebra equivalence. -/
noncomputable abbrev BialgebraCategoryValue (X : Type) [CommRing X] : Type 1 :=
  Σ d : BialgebraCategoryPoint X, d.2.1
noncomputable abbrev BialgebraCategoryEvaluation {X : Type} [CommRing X] (x : BialgebraCategoryPoint X) : BialgebraCategoryValue X := ⟨x,x.2.2.1 x.2.2.2⟩
noncomputable abbrev BialgebraCategoryRecovered {X : Type} [CommRing X] (x : BialgebraCategoryPoint X) : BialgebraCategoryValue X := ⟨x,CommBialgCat.bialgEquivOfIso (CommBialgCat.isoMk x.2.2.1) x.2.2.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked categorical algebra isomorphism. -/
noncomputable abbrev AlgebraIsoPoint (X : Type) [CommRing X] : Type 1 :=
  Σ M N : AlgCat.{0} X, (M ≅ N) × M
/-- Image point of a categorical algebra isomorphism. -/
noncomputable abbrev AlgebraIsoValue (X : Type) [CommRing X] : Type 1 :=
  Σ d : AlgebraIsoPoint X, d.2.1
noncomputable abbrev AlgebraIsoEvaluation {X : Type} [CommRing X] (x : AlgebraIsoPoint X) : AlgebraIsoValue X := ⟨x,x.2.2.1.hom x.2.2.2⟩
noncomputable abbrev AlgebraIsoUnderlying {X : Type} [CommRing X] (x : AlgebraIsoPoint X) : AlgebraIsoValue X := ⟨x,CategoryTheory.Iso.toAlgEquiv x.2.2.1 x.2.2.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked categorical semimodule isomorphism. -/
noncomputable abbrev SemimoduleIsoPoint (X : Type) [CommSemiring X] : Type 1 :=
  Σ M N : SemimoduleCat.{0} X, (M ≅ N) × M
/-- Image point of a categorical semimodule isomorphism. -/
noncomputable abbrev SemimoduleIsoValue (X : Type) [CommSemiring X] : Type 1 :=
  Σ d : SemimoduleIsoPoint X, d.2.1
noncomputable abbrev SemimoduleIsoEvaluation {X : Type} [CommSemiring X] (x : SemimoduleIsoPoint X) : SemimoduleIsoValue X := ⟨x,x.2.2.1.hom x.2.2.2⟩
noncomputable abbrev SemimoduleIsoUnderlying {X : Type} [CommSemiring X] (x : SemimoduleIsoPoint X) : SemimoduleIsoValue X := ⟨x,CategoryTheory.Iso.toLinearEquivₛ x.2.2.1 x.2.2.2⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A point in the equalizer of two algebra maps. -/
structure AlgebraEqualizerData (X : Type) [CommRing X] where
  M : CommAlgCat.{0} X
  N : CommAlgCat.{0} X
  f : M →ₐ[X] N
  g : M →ₐ[X] N
  z : AlgHom.equalizer f g
/-- Marked algebra equalizer. -/
noncomputable abbrev AlgebraEqualizerInput (X : Type) [CommRing X] : Type 1 :=
  AlgebraEqualizerData X
/-- Point in the equalizer source. -/
noncomputable abbrev AlgebraEqualizerValue (X : Type) [CommRing X] : Type 1 :=
  Σ d : AlgebraEqualizerData X, d.M
noncomputable abbrev AlgebraEqualizerUnder {X : Type} [CommRing X] (x : AlgebraEqualizerInput X) : AlgebraEqualizerValue X := let R := CommRingCat.of X; ⟨x, (CommRingCat.Under.equalizerFork (R := R) x.f.toUnder x.g.toUnder).ι.right x.z⟩
noncomputable abbrev AlgebraEqualizerAlgebra {X : Type} [CommRing X] (x : AlgebraEqualizerInput X) : AlgebraEqualizerValue X := let R := CommRingCat.of X; ⟨x, (CommRingCat.Under.equalizerFork' (R := R) x.f x.g).ι.right x.z⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- Marked commutative algebra map. -/
noncomputable abbrev UniverseLiftGeneralMap (X : Type) [CommRing X] : Type 1 :=
  Σ M N : CommAlgCat.{0} X, (M ⟶ N) × (M : Type)
/-- Image point of a marked commutative algebra map. -/
noncomputable abbrev UniverseLiftGeneralValue (X : Type) [CommRing X] : Type 1 :=
  Σ d : UniverseLiftGeneralMap X, (d.2.1 : Type)
noncomputable abbrev UniverseLiftGeneralTransport {X : Type} [CommRing X] (x : UniverseLiftGeneralMap X) : UniverseLiftGeneralValue X := ⟨x, ((CommAlgCat.uliftFunctor.{1} X).map x.2.2.1 (ULift.up x.2.2.2)).down⟩
noncomputable abbrev UniverseLiftGeneralOriginal {X : Type} [CommRing X] (x : UniverseLiftGeneralMap X) : UniverseLiftGeneralValue X := ⟨x, x.2.2.1 x.2.2.2⟩
/-- Marked map of finitely generated algebras. -/
noncomputable abbrev UniverseLiftFiniteMap (X : Type) [CommRing X] : Type 1 :=
  Σ M N : FGAlgCat.{0} X, (M ⟶ N) × (M.1 : Type)
/-- Image point of a marked map of finitely generated algebras. -/
noncomputable abbrev UniverseLiftFiniteValue (X : Type) [CommRing X] : Type 1 :=
  Σ d : UniverseLiftFiniteMap X, (d.2.1.1 : Type)
noncomputable abbrev UniverseLiftFiniteTransport {X : Type} [CommRing X] (x : UniverseLiftFiniteMap X) : UniverseLiftFiniteValue X := ⟨x, (((FGAlgCat.uliftFunctor.{1} X).map x.2.2.1).hom (ULift.up x.2.2.2)).down⟩
noncomputable abbrev UniverseLiftFiniteOriginal {X : Type} [CommRing X] (x : UniverseLiftFiniteMap X) : UniverseLiftFiniteValue X := ⟨x, x.2.2.1.hom x.2.2.2⟩
end
section
open CategoryTheory
/-- A polynomial map to a topological ring and a chosen variable. -/
structure TopologicalPolynomialPoint where
  I : Type
  A : CommRingCat.{0}
  R : CommRingCat.{0}
  [t : TopologicalSpace R]
  [a : IsTopologicalRing R]
  f : CommRingCat.of (MvPolynomial I A) ⟶ R
  i : I
/-- Marked polynomial ring map into a topological ring. -/
noncomputable abbrev TopologicalPolynomialInput : Type 1 :=
  TopologicalPolynomialPoint
/-- Value in the topological target ring. -/
noncomputable abbrev TopologicalPolynomialValue : Type 1 :=
  Σ d : TopologicalPolynomialPoint, d.R
noncomputable abbrev TopologicalPolynomialCoordinate (x : TopologicalPolynomialInput) : TopologicalPolynomialValue := letI := x.t; letI := x.a; ⟨x, (CommRingCat.HomTopology.mvPolynomialHomeomorph x.I x.R x.A x.f).2 x.i⟩
noncomputable abbrev TopologicalPolynomialImage (x : TopologicalPolynomialInput) : TopologicalPolynomialValue := ⟨x,x.f (MvPolynomial.X x.i)⟩
end
section JBAbelianSquareSequencesModels
open CategoryTheory CategoryTheory.Limits
/-- two arrows to a common object -/
abbrev JBAbelianPullbackZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Z) × (Y ⟶ Z)
noncomputable abbrev JBAbelianPullbackZeroProperty (x : JBAbelianPullbackZero) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,f,g⟩
  exact Abelian.PullbackToBiproductIsKernel.pullbackToBiproduct f g ≫ biprod.desc f (-g) = 0
/-- two arrows from a common object -/
abbrev JBAbelianPushoutZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Y) × (X ⟶ Z)
noncomputable abbrev JBAbelianPushoutZeroProperty (x : JBAbelianPushoutZero) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,f,g⟩
  exact biprod.lift f (-g) ≫ Abelian.BiproductToPushoutIsCokernel.biproductToPushout f g = 0
end JBAbelianSquareSequencesModels
section JBAbelianProjectiveResolutionSquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a map with chosen projective resolutions -/
abbrev JBProjectiveResolutionSquare0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y) × ProjectiveResolution X × ProjectiveResolution Y
noncomputable abbrev JBProjectiveResolutionSquare0Property (x : JBProjectiveResolutionSquare0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,P,Q⟩
  exact ProjectiveResolution.liftFOne f P Q ≫ Q.complex.d 1 0 = P.complex.d 1 0 ≫ ProjectiveResolution.liftFZero f P Q
/-- a map with chosen projective resolutions -/
abbrev JBProjectiveResolutionSquare1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y) × ProjectiveResolution X × ProjectiveResolution Y
noncomputable abbrev JBProjectiveResolutionSquare1Property (x : JBProjectiveResolutionSquare1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,P,Q⟩
  exact let d := ProjectiveResolution.liftFSucc P Q 0 (ProjectiveResolution.liftFZero f P Q) (ProjectiveResolution.liftFOne f P Q) (ProjectiveResolution.liftFOne_zero_comm f P Q); d.1 ≫ Q.complex.d 2 1 = P.complex.d 2 1 ≫ ProjectiveResolution.liftFOne f P Q
end JBAbelianProjectiveResolutionSquaresModels
section JBInjectiveResolutionSquaresModels
open CategoryTheory CategoryTheory.Limits
/-- a map with chosen injective resolutions -/
abbrev JBInjectiveResolutionSquare0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (Y ⟶ X) × InjectiveResolution X × InjectiveResolution Y
noncomputable abbrev JBInjectiveResolutionSquare0Property (x : JBInjectiveResolutionSquare0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,P,Q⟩
  exact Q.cocomplex.d 0 1 ≫ InjectiveResolution.descFOne f P Q = InjectiveResolution.descFZero f P Q ≫ P.cocomplex.d 0 1
/-- a map with chosen injective resolutions -/
abbrev JBInjectiveResolutionSquare1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, (Y ⟶ X) × InjectiveResolution X × InjectiveResolution Y
noncomputable abbrev JBInjectiveResolutionSquare1Property (x : JBInjectiveResolutionSquare1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,P,Q⟩
  exact let d := InjectiveResolution.descFSucc P Q 0 (InjectiveResolution.descFZero f P Q) (InjectiveResolution.descFOne f P Q) (InjectiveResolution.descFOne_zero_comm f P Q); Q.cocomplex.d 1 2 ≫ d.1 = InjectiveResolution.descFOne f P Q ≫ P.cocomplex.d 1 2
end JBInjectiveResolutionSquaresModels
section JBProjectiveComparisonHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- an object with a projective resolution -/
abbrev JBProjectiveResolutionIdentityHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, ProjectiveResolution X
noncomputable abbrev JBProjectiveResolutionIdentityHomotopyProperty (x : JBProjectiveResolutionIdentityHomotopy) : Prop := by
  rcases x with ⟨C,c,a,X,P⟩
  exact (ProjectiveResolution.liftIdHomotopy X P).hom 0 0 = 0
/-- two composable arrows and chosen resolutions -/
abbrev JBProjectiveResolutionCompositeHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Y) × (Y ⟶ Z) × ProjectiveResolution X × ProjectiveResolution Y × ProjectiveResolution Z
noncomputable abbrev JBProjectiveResolutionCompositeHomotopyProperty (x : JBProjectiveResolutionCompositeHomotopy) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,f,g,P,Q,R⟩
  exact (ProjectiveResolution.liftCompHomotopy f g P Q R).hom 0 0 = 0
end JBProjectiveComparisonHomotopiesModels
section JBInjectiveComparisonHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- an object with a injective resolution -/
abbrev JBInjectiveResolutionIdentityHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, InjectiveResolution X
noncomputable abbrev JBInjectiveResolutionIdentityHomotopyProperty (x : JBInjectiveResolutionIdentityHomotopy) : Prop := by
  rcases x with ⟨C,c,a,X,P⟩
  exact (InjectiveResolution.descIdHomotopy X P).hom 0 0 = 0
/-- two composable arrows and chosen resolutions -/
abbrev JBInjectiveResolutionCompositeHomotopy : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Y) × (Y ⟶ Z) × InjectiveResolution X × InjectiveResolution Y × InjectiveResolution Z
noncomputable abbrev JBInjectiveResolutionCompositeHomotopyProperty (x : JBInjectiveResolutionCompositeHomotopy) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,f,g,P,Q,R⟩
  exact (InjectiveResolution.descCompHomotopy f g P Q R).hom 0 0 = 0
end JBInjectiveComparisonHomotopiesModels
section JBInjectiveDescentHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- a map of injective resolutions vanishing on the augmentation -/
abbrev JBInjectiveDescentZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ P : InjectiveResolution X, Σ Q : InjectiveResolution Y, {g : P.cocomplex ⟶ Q.cocomplex // P.ι ≫ g = 0}
noncomputable abbrev JBInjectiveDescentZeroProperty (x : JBInjectiveDescentZero) : Prop := by
  rcases x with ⟨C,c,a,X,Y,P,Q,g,h⟩
  exact (InjectiveResolution.descHomotopyZero g h).hom 0 0 = 0
/-- two descents of a common arrow -/
abbrev JBInjectiveDescents : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ P : InjectiveResolution X, Σ Q : InjectiveResolution Y, Σ f : X ⟶ Y, Σ g : P.cocomplex ⟶ Q.cocomplex, Σ k : P.cocomplex ⟶ Q.cocomplex, PLift (P.ι ≫ g = (CochainComplex.single₀ C).map f ≫ Q.ι ∧ P.ι ≫ k = (CochainComplex.single₀ C).map f ≫ Q.ι)
noncomputable abbrev JBInjectiveDescentsProperty (x : JBInjectiveDescents) : Prop := by
  rcases x with ⟨C,c,a,X,Y,P,Q,f,g,k,⟨h,l⟩⟩
  exact (InjectiveResolution.descHomotopy f g k h l).hom 0 0 = 0
end JBInjectiveDescentHomotopiesModels
section JBProjectiveChosenAugmentationsModels
open CategoryTheory CategoryTheory.Limits
/-- an object with a chosen projective resolution -/
abbrev JBProjectiveChosenAugmentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; PLift (EnoughProjectives C) × C
noncomputable abbrev JBProjectiveChosenAugmentationProperty (x : JBProjectiveChosenAugmentation) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X⟩
  exact Epi ((ProjectiveResolution.of X).π.f 0)
end JBProjectiveChosenAugmentationsModels
section JBInjectiveChosenAugmentationsModels
open CategoryTheory CategoryTheory.Limits
/-- an object with a chosen injective resolution -/
abbrev JBInjectiveChosenAugmentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; PLift (EnoughInjectives C) × C
noncomputable abbrev JBInjectiveChosenAugmentationProperty (x : JBInjectiveChosenAugmentation) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X⟩
  exact Mono ((InjectiveResolution.of X).ι.f 0)
end JBInjectiveChosenAugmentationsModels
section JBProjectiveExtClassComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
/-- a resolution and two extension classes -/
abbrev JBProjectiveClassComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ h : PLift (HasExt.{0} C), letI := h.down; Σ X : C, Σ Y : C, Σ n : ℕ, ProjectiveResolution X × Abelian.Ext X Y n × Abelian.Ext X Y n
noncomputable abbrev JBProjectiveClassComparisonProperty (x : JBProjectiveClassComparison) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X,Y,n,P,u,v⟩
  exact let e := P.extAddEquivCohomologyClass (Y := Y) (n := n); e (u + v) = e u + e v
end JBProjectiveExtClassComparisonsModels
section JBInjectiveExtClassComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
/-- a resolution and two extension classes -/
abbrev JBInjectiveClassComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ h : PLift (HasExt.{0} C), letI := h.down; Σ X : C, Σ Y : C, Σ n : ℕ, InjectiveResolution Y × Abelian.Ext X Y n × Abelian.Ext X Y n
noncomputable abbrev JBInjectiveClassComparisonProperty (x : JBInjectiveClassComparison) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X,Y,n,P,u,v⟩
  exact let e := P.extAddEquivCohomologyClass (X := X) (n := n); e (u + v) = e u + e v
end JBInjectiveExtClassComparisonsModels
section JBLinearExtensionComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a projective resolution in a linear category, a degree and a target -/
abbrev JBProjectiveLinearExt : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ R : Type, Σ r : Ring R, letI := r; Σ X : C, PLift (Linear R C) × PLift (EnoughProjectives C) × ProjectiveResolution X × ℕ × C
noncomputable abbrev JBProjectiveLinearExtProperty (x : JBProjectiveLinearExt) : Prop := by
  rcases x with ⟨C,c,a,R,r,X,⟨l⟩,⟨h⟩,P,n,Y⟩
  exact let e := P.isoExt (R := R) n Y; e.hom ≫ e.inv = 𝟙 _
end JBLinearExtensionComparisonsModels
section JBGeneratorSubobjectIterationsModels
open CategoryTheory CategoryTheory.Limits
/-- a generator, a subobject and a stage of a well-order -/
abbrev JBGeneratorMonoDiagram : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ y : PLift (IsGrothendieckAbelian.{0} C), letI := y.down; Σ G : C, Σ X : C, Σ J : Type, Σ o : LinearOrder J, letI := o; Σ b : OrderBot J, letI := b; Σ s : SuccOrder J, letI := s; Σ w : PLift (WellFoundedLT J), letI := w.down; PLift (IsSeparator G) × Subobject X × J
noncomputable abbrev JBGeneratorMonoDiagramProperty (x : JBGeneratorMonoDiagram) : Prop := by
  rcases x with ⟨C,c,a,⟨y⟩,G,X,J,o,b,s,⟨w⟩,⟨h⟩,A,j⟩
  exact (IsGrothendieckAbelian.generatingMonomorphisms.functorToMonoOver h A J).map (𝟙 j) = 𝟙 _
/-- a generator, a subobject and a stage of a well-order -/
abbrev JBGeneratorBottomPresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ y : PLift (IsGrothendieckAbelian.{0} C), letI := y.down; Σ G : C, Σ X : C, Σ J : Type, Σ o : LinearOrder J, letI := o; Σ b : OrderBot J, letI := b; Σ s : SuccOrder J, letI := s; Σ w : PLift (WellFoundedLT J), letI := w.down; PLift (IsSeparator G) × Subobject X × J
noncomputable abbrev JBGeneratorBottomPresentationProperty (x : JBGeneratorBottomPresentation) : Prop := by
  rcases x with ⟨C,c,a,⟨y⟩,G,X,J,o,b,s,⟨w⟩,⟨h⟩,A,j⟩
  exact let e := (IsGrothendieckAbelian.generatingMonomorphisms.transfiniteCompositionOfShapeMapFromBot h A j).isoBot; e.hom ≫ e.inv = 𝟙 _
end JBGeneratorSubobjectIterationsModels
section JBGeneratorTopIterationsModels
open CategoryTheory CategoryTheory.Limits
/-- a monomorphism whose subobject iteration reaches the top -/
abbrev JBGeneratorTopPresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ y : PLift (IsGrothendieckAbelian.{0} C), letI := y.down; Σ G : C, Σ X : C, Σ J : Type, Σ o : LinearOrder J, letI := o; Σ b : OrderBot J, letI := b; Σ s : SuccOrder J, letI := s; Σ w : PLift (WellFoundedLT J), letI := w.down; Σ A : C, Σ f : A ⟶ X, Σ m : PLift (Mono f), letI := m.down; Σ h : PLift (IsSeparator G), {j : J // transfiniteIterate (IsGrothendieckAbelian.generatingMonomorphisms.largerSubobject h.down) j (Subobject.mk f) = ⊤}
noncomputable abbrev JBGeneratorTopPresentationProperty (x : JBGeneratorTopPresentation) : Prop := by
  rcases x with ⟨C,c,a,⟨y⟩,G,X,J,o,b,s,⟨w⟩,A,f,⟨m⟩,⟨h⟩,j,k⟩
  exact let e := (IsGrothendieckAbelian.generatingMonomorphisms.transfiniteCompositionOfShapeOfEqTop h (f := f) (j := j) k).isoBot; e.hom ≫ e.inv = 𝟙 _
end JBGeneratorTopIterationsModels
section JBAbelianCoimageFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow with a mono factorization -/
abbrev JBAbelianCoimageUniversal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, MonoFactorisation f
noncomputable abbrev JBAbelianCoimageUniversalProperty (x : JBAbelianCoimageUniversal) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,d⟩
  exact let v := Abelian.OfCoimageImageComparisonIsIso.imageFactorisation f; v.isImage.lift d ≫ d.m = v.F.m
end JBAbelianCoimageFactorizationsModels
section JBFilteredSubobjectCoconesModels
open CategoryTheory CategoryTheory.Limits
/-- a filtered family with supremum represented by its cocone -/
abbrev JBFilteredMonoOver : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ y : PLift (IsGrothendieckAbelian.{0} C), letI := y.down; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ X : C, Σ F : J ⥤ MonoOver X, Σ d : Cocone (F ⋙ MonoOver.forget X), Σ m : PLift (Mono d.pt.hom), letI := m.down; PLift (IsFiltered J) × PLift (Subobject.mk d.pt.hom = ⨆ k, Subobject.mk (F.obj k).obj.hom)
noncomputable abbrev JBFilteredMonoOverProperty (x : JBFilteredMonoOver) : Prop := by
  rcases x with ⟨C,c,a,⟨y⟩,J,j,X,F,d,⟨m⟩,⟨l⟩,⟨h⟩⟩
  exact (IsGrothendieckAbelian.isColimitMapCoconeOfSubobjectMkEqISup F d h).desc ((Over.forget X).mapCocone d) = 𝟙 _
end JBFilteredSubobjectCoconesModels
section JBSerreExactTransformationsModels
open CategoryTheory CategoryTheory.Limits
/-- a Serre localization and an arrow between exact functors -/
abbrev JBSerreExactWhisker : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ P : ObjectProperty C, Σ p : PLift P.IsSerreClass, letI := p.down; Σ L : C ⥤ C, Σ F : C ⥤ₑ C, Σ G : C ⥤ₑ C, PLift (L.IsLocalization P.isoModSerre) × PLift L.Additive × (F ⟶ G)
noncomputable abbrev JBSerreExactWhiskerProperty (x : JBSerreExactWhisker) : Prop := by
  rcases x with ⟨C,c,a,P,⟨p⟩,L,F,G,⟨h⟩,⟨k⟩,f⟩
  exact (ObjectProperty.SerreClassLocalization.fullyFaithfulWhiskeringLeft L P C).preimage ((ObjectProperty.SerreClassLocalization.whiskeringLeft L P C).map f) = f
end JBSerreExactTransformationsModels
section JBInjectivePresentationSequencesModels
open CategoryTheory CategoryTheory.Limits
/-- an injective presentation in an abelian category -/
abbrev JBInjectivePresentationExact : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Abelian C, letI := a; Σ X : C, InjectivePresentation X
noncomputable abbrev JBInjectivePresentationExactProperty (x : JBInjectivePresentationExact) : Prop := by
  rcases x with ⟨C,c,a,X,P⟩
  exact P.shortComplex.ShortExact
end JBInjectivePresentationSequencesModels
section JBKernelSubobjectOrderModels
open CategoryTheory CategoryTheory.Limits
/-- a pair of quotients of one object -/
abbrev JBSubobjectkernelOrder : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ X : C, PLift (HasKernels C) × (Subobject (Opposite.op X))ᵒᵈ × (Subobject (Opposite.op X))ᵒᵈ
noncomputable abbrev JBSubobjectkernelOrderProperty (x : JBSubobjectkernelOrder) : Prop := by
  rcases x with ⟨C,c,z,X,⟨h⟩,P,Q⟩
  exact P ≤ Q → kernelOrderHom X P ≤ kernelOrderHom X Q
/-- a pair of subobjects of one object -/
abbrev JBSubobjectcokernelOrder : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ X : C, PLift (HasCokernels C) × Subobject X × Subobject X
noncomputable abbrev JBSubobjectcokernelOrderProperty (x : JBSubobjectcokernelOrder) : Prop := by
  rcases x with ⟨C,c,z,X,⟨h⟩,P,Q⟩
  exact P ≤ Q → cokernelOrderHom X P ≤ cokernelOrderHom X Q
end JBKernelSubobjectOrderModels
section JBCommaSubobjectComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a functor preserving the relevant finite universal constructions and an arrow -/
abbrev JBCommaStructuredArrowSub : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ X : C, Σ A : StructuredArrow X F, PLift (HasFiniteLimits C) × PLift (PreservesFiniteLimits F) × Subobject A
noncomputable abbrev JBCommaStructuredArrowSubProperty (x : JBCommaStructuredArrowSub) : Prop := by
  rcases x with ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,x⟩
  exact let e := (StructuredArrow.subobjectEquiv A).toEquiv; e.symm (e x) = x
/-- a functor preserving the relevant finite universal constructions and an arrow -/
abbrev JBCommaCostructuredArrowSub : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ X : C, Σ A : CostructuredArrow F X, PLift (HasFiniteColimits C) × PLift (PreservesFiniteColimits F) × Subobject (Opposite.op A)
noncomputable abbrev JBCommaCostructuredArrowSubProperty (x : JBCommaCostructuredArrowSub) : Prop := by
  rcases x with ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,x⟩
  exact let e := (CostructuredArrow.quotientEquiv A).toEquiv; e.symm (e x) = x
end JBCommaSubobjectComparisonsModels
section JBCommaSubobjectLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a class in a comma category with the finite preservation hypotheses -/
abbrev JBCommaLiftStructuredArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ X : C, Σ A : StructuredArrow X F, PLift (HasFiniteLimits C) × PLift (PreservesFiniteLimits F) × Subobject A
noncomputable abbrev JBCommaLiftStructuredArrowProperty (x : JBCommaLiftStructuredArrow) : Prop := by
  rcases x with ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,P⟩
  exact StructuredArrow.liftSubobject (A := A) (StructuredArrow.projectSubobject P) (StructuredArrow.projectSubobject_factors P).choose_spec = P
/-- a class in a comma category with the finite preservation hypotheses -/
abbrev JBCommaLiftCostructuredArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ X : C, Σ A : CostructuredArrow F X, PLift (HasFiniteColimits C) × PLift (PreservesFiniteColimits F) × Subobject (Opposite.op A)
noncomputable abbrev JBCommaLiftCostructuredArrowProperty (x : JBCommaLiftCostructuredArrow) : Prop := by
  rcases x with ⟨C,c,F,X,A,⟨h⟩,⟨k⟩,P⟩
  exact CostructuredArrow.liftQuotient (A := A) (CostructuredArrow.projectQuotient P) (CostructuredArrow.projectQuotient_factors P).choose_spec = P
end JBCommaSubobjectLiftsModels
section JBSubobjectRepresentativeComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a monomorphism over an object -/
abbrev JBSubobjectRepresentativeIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, MonoOver X
noncomputable abbrev JBSubobjectRepresentativeIsoProperty (x : JBSubobjectRepresentativeIso) : Prop := by
  rcases x with ⟨C,c,X,a⟩
  exact let e := Subobject.representativeIso a; e.hom ≫ e.inv = 𝟙 _
/-- a subobject -/
abbrev JBMonoOverEquivalence : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Subobject X
noncomputable abbrev JBMonoOverEquivalenceProperty (x : JBMonoOverEquivalence) : Prop := by
  rcases x with ⟨C,c,X,a⟩
  exact let e := (Subobject.equivMonoOver X).unitIso.app a; e.hom ≫ e.inv = 𝟙 _
/-- a functor between categories of monomorphisms -/
abbrev JBLowerRepresentativeComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (MonoOver Y ⥤ MonoOver X)
noncomputable abbrev JBLowerRepresentativeComparisonProperty (x : JBLowerRepresentativeComparison) : Prop := by
  rcases x with ⟨C,c,X,Y,F⟩
  exact let e := Subobject.lowerCompRepresentativeIso F; e.hom ≫ e.inv = 𝟙 _
/-- an arrow in a category with images -/
abbrev JBExistsRepresentativeComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ⟶ Y) × PLift (HasImages C)
noncomputable abbrev JBExistsRepresentativeComparisonProperty (x : JBExistsRepresentativeComparison) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩⟩
  exact let e := Subobject.existsCompRepresentativeIso f; e.hom ≫ e.inv = 𝟙 _
end JBSubobjectRepresentativeComparisonsModels
section JBSubobjectTransportComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a subobject and an isomorphism of its ambient object -/
abbrev JBSubobjectMapIsoUnit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ≅ Y) × Subobject X
noncomputable abbrev JBSubobjectMapIsoUnitProperty (x : JBSubobjectMapIsoUnit) : Prop := by
  rcases x with ⟨C,c,X,Y,f,x⟩
  exact let e := (Subobject.mapIso f).unitIso.app x; e.hom ≫ e.inv = 𝟙 _
/-- a subobject and an isomorphism of its ambient object -/
abbrev JBSubobjectOrderMapIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ≅ Y) × Subobject X
noncomputable abbrev JBSubobjectOrderMapIsoProperty (x : JBSubobjectOrderMapIso) : Prop := by
  rcases x with ⟨C,c,X,Y,f,x⟩
  exact let e := (Subobject.mapIsoToOrderIso f).toEquiv; e.symm (e x) = x
end JBSubobjectTransportComparisonsModels
section JBSubobjectFunctorActionsModels
open CategoryTheory CategoryTheory.Limits
/-- a bifunctor on monomorphisms and a subobject -/
abbrev JBSubobjectBinaryAction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, (MonoOver X ⥤ MonoOver Y ⥤ MonoOver Z) × Subobject X
noncomputable abbrev JBSubobjectBinaryActionProperty (x : JBSubobjectBinaryAction) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,F,a⟩
  exact (Subobject.lower₂ F).map (𝟙 a) = 𝟙 _
/-- an adjunction on monomorphisms and a comparison of subobjects -/
abbrev JBSubobjectLowerAdjunction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ F : MonoOver X ⥤ MonoOver Y, Σ G : MonoOver Y ⥤ MonoOver X, Σ A : Subobject X, Σ B : Subobject Y, (F ⊣ G) × ((Subobject.lower F).obj A ⟶ B)
noncomputable abbrev JBSubobjectLowerAdjunctionProperty (x : JBSubobjectLowerAdjunction) : Prop := by
  rcases x with ⟨C,c,X,Y,F,G,A,B,h,x⟩
  exact let e := (Subobject.lowerAdjunction h).homEquiv A B; e.symm (e x) = x
end JBSubobjectFunctorActionsModels
section JBImagePullbackAdjunctionsModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow and a comparison of its direct image with a subobject -/
abbrev JBAdjointmapPullback : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ h : PLift (Mono f), letI := h.down; Σ A : Subobject X, Σ B : Subobject Y, PLift (HasPullbacks C) × ((Subobject.map f).obj A ⟶ B)
noncomputable abbrev JBAdjointmapPullbackProperty (x : JBAdjointmapPullback) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,A,B,⟨k⟩,x⟩
  exact let e := (Subobject.mapPullbackAdj f).homEquiv A B; e.symm (e x) = x
/-- an arrow and a comparison of its direct image with a subobject -/
abbrev JBAdjointexistsPullback : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ h : PLift (HasImages C), letI := h.down; Σ A : Subobject X, Σ B : Subobject Y, PLift (HasPullbacks C) × ((Subobject.«exists» f).obj A ⟶ B)
noncomputable abbrev JBAdjointexistsPullbackProperty (x : JBAdjointexistsPullback) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,A,B,⟨k⟩,x⟩
  exact let e := (Subobject.existsPullbackAdj f).homEquiv A B; e.symm (e x) = x
end JBImagePullbackAdjunctionsModels
section JBSubobjectOrderComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a subobject of a subobject -/
abbrev JBSubobjectInterval : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ A : Subobject X, Subobject (A : C)
noncomputable abbrev JBSubobjectIntervalProperty (x : JBSubobjectInterval) : Prop := by
  rcases x with ⟨C,c,X,A,x⟩
  exact let e := (Subobject.subobjectOrderIso A).toEquiv; e.symm (e x) = x
/-- a subset of a type -/
abbrev JBTypeSubsetComparison : Type _ := Σ X : Type, Set X
noncomputable abbrev JBTypeSubsetComparisonProperty (x : JBTypeSubsetComparison) : Prop := by
  rcases x with ⟨X,x⟩
  exact let e := (Types.subobjectEquivSet X).toEquiv; e (e.symm x) = x
end JBSubobjectOrderComparisonsModels
section JBSubobjectChainConditionsModels
open CategoryTheory CategoryTheory.Limits
/-- a monomorphism into an Artinian object -/
abbrev JBSubobjectArtinianTest : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (Mono f) × PLift (isArtinianObject Y)
noncomputable abbrev JBSubobjectArtinianTestProperty (x : JBSubobjectArtinianTest) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact isArtinianObject X
/-- a monomorphism into a Noetherian object -/
abbrev JBSubobjectNoetherianTest : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (Mono f) × PLift (isNoetherianObject Y)
noncomputable abbrev JBSubobjectNoetherianTestProperty (x : JBSubobjectNoetherianTest) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact isNoetherianObject X
end JBSubobjectChainConditionsModels
section JBMonoOverFunctorLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- an object and its slice category -/
abbrev JBMonoOverLiftIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; C
noncomputable abbrev JBMonoOverLiftIdentityProperty (x : JBMonoOverLiftIdentity) : Prop := by
  rcases x with ⟨C,c,X⟩
  exact let e := MonoOver.liftId (X := X); e.hom ≫ e.inv = 𝟙 _
/-- two endofunctors preserving monomorphisms over an object -/
abbrev JBMonoOverLiftComposition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ F : Over X ⥤ Over X, Σ G : Over X ⥤ Over X, PLift (∀ a : MonoOver X, Mono (F.obj ((MonoOver.forget X).obj a)).hom) × PLift (∀ a : MonoOver X, Mono (G.obj ((MonoOver.forget X).obj a)).hom)
noncomputable abbrev JBMonoOverLiftCompositionProperty (x : JBMonoOverLiftComposition) : Prop := by
  rcases x with ⟨C,c,X,F,G,⟨h⟩,⟨k⟩⟩
  exact let e := MonoOver.liftComp F G h k; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism between endofunctors preserving monomorphisms -/
abbrev JBMonoOverLiftIsomorphism : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ F : Over X ⥤ Over X, Σ G : Over X ⥤ Over X, PLift (∀ a : MonoOver X, Mono (F.obj ((MonoOver.forget X).obj a)).hom) × PLift (∀ a : MonoOver X, Mono (G.obj ((MonoOver.forget X).obj a)).hom) × (F ≅ G)
noncomputable abbrev JBMonoOverLiftIsomorphismProperty (x : JBMonoOverLiftIsomorphism) : Prop := by
  rcases x with ⟨C,c,X,F,G,⟨h⟩,⟨k⟩,e⟩
  exact let e := MonoOver.liftIso h k e; e.hom ≫ e.inv = 𝟙 _
end JBMonoOverFunctorLiftsModels
section JBMonoOverPullbackComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an object of a category with pullbacks -/
abbrev JBMonoOverPullbackIdentity : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; C × PLift (HasPullbacks C)
noncomputable abbrev JBMonoOverPullbackIdentityProperty (x : JBMonoOverPullbackIdentity) : Prop := by
  rcases x with ⟨C,c,X,⟨h⟩⟩
  exact let e := MonoOver.pullbackId (X := X); e.hom ≫ e.inv = 𝟙 _
/-- a composable pair in a category with pullbacks -/
abbrev JBMonoOverPullbackComposition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Y) × (Y ⟶ Z) × PLift (HasPullbacks C)
noncomputable abbrev JBMonoOverPullbackCompositionProperty (x : JBMonoOverPullbackComposition) : Prop := by
  rcases x with ⟨C,c,X,Y,Z,f,g,⟨h⟩⟩
  exact let e := MonoOver.pullbackComp f g; e.hom ≫ e.inv = 𝟙 _
/-- a monomorphism in a category with pullbacks -/
abbrev JBMonoOverPullbackMapSelf : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (Mono f) × PLift (HasPullbacks C)
noncomputable abbrev JBMonoOverPullbackMapSelfProperty (x : JBMonoOverPullbackMapSelf) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact let e := MonoOver.pullbackMapSelf f; e.hom ≫ e.inv = 𝟙 _
end JBMonoOverPullbackComparisonsModels
section JBMonoOverExtremalImagesModels
open CategoryTheory CategoryTheory.Limits
/-- a monomorphism -/
abbrev JBMonoOverMapTop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (Mono f)
noncomputable abbrev JBMonoOverMapTopProperty (x : JBMonoOverMapTop) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩⟩
  exact let e := MonoOver.mapTop f; e.hom ≫ e.inv = 𝟙 _
/-- a monomorphism in a category with monic initial arrows -/
abbrev JBMonoOverMapBottom : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (Mono f) × PLift (HasInitial C) × PLift (InitialMonoClass C)
noncomputable abbrev JBMonoOverMapBottomProperty (x : JBMonoOverMapBottom) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,⟨i⟩,⟨k⟩⟩
  exact let e := MonoOver.mapBot f; e.hom ≫ e.inv = 𝟙 _
/-- an object in a category with a zero object and zero morphisms -/
abbrev JBMonoOverBottomZero : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; PLift (HasZeroObject C) × C
noncomputable abbrev JBMonoOverBottomZeroProperty (x : JBMonoOverBottomZero) : Prop := by
  rcases x with ⟨C,c,z,⟨h⟩,X⟩
  exact let e := MonoOver.botCoeIsoZero (B := X); e.hom ≫ e.inv = 𝟙 _
end JBMonoOverExtremalImagesModels
section JBMonoOverTopPullbacksModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in a category with pullbacks -/
abbrev JBMonoOverPullbackTop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, (X ⟶ Y) × PLift (HasPullbacks C)
noncomputable abbrev JBMonoOverPullbackTopProperty (x : JBMonoOverPullbackTop) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨k⟩⟩
  exact let e := MonoOver.pullbackTop f; e.hom ≫ e.inv = 𝟙 _
/-- a monomorphism in a category with pullbacks -/
abbrev JBMonoOverSelfTop : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (Mono f) × PLift (HasPullbacks C)
noncomputable abbrev JBMonoOverSelfTopProperty (x : JBMonoOverSelfTop) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact let e := MonoOver.pullbackSelf f; e.hom ≫ e.inv = 𝟙 _
/-- a monomorphism in a category with pullbacks -/
abbrev JBMonoOverTopLE : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, PLift (Mono f) × PLift (HasPullbacks C)
noncomputable abbrev JBMonoOverTopLEProperty (x : JBMonoOverTopLE) : Prop := by
  rcases x with ⟨C,c,X,Y,f,⟨h⟩,⟨k⟩⟩
  exact MonoOver.topLEPullbackSelf f ≫ MonoOver.leTop _ = 𝟙 _
end JBMonoOverTopPullbacksModels
section JBMonoOverSquareComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a pullback square whose vertical arrows are monic -/
abbrev JBMonoOverChosenPullback : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ A : MonoOver Y, Σ B : MonoOver X, Σ g : (B : C) ⟶ (A : C), PLift (HasPullbacks C) × PLift (IsPullback g B.arrow A.arrow f)
noncomputable abbrev JBMonoOverChosenPullbackProperty (x : JBMonoOverChosenPullback) : Prop := by
  rcases x with ⟨C,c,X,Y,f,A,B,g,⟨k⟩,⟨h⟩⟩
  exact let e := MonoOver.pullbackObjIsoOfIsPullback f A B g h; e.hom ≫ e.inv = 𝟙 _
end JBMonoOverSquareComparisonsModels
section JBMonoOverCoproductImagesModels
open CategoryTheory CategoryTheory.Limits
/-- a diagram of monomorphisms into a common target -/
abbrev JBMonoOverCoproductImage : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ Y : C, Σ _F : J ⥤ MonoOver Y, PLift (HasCoproducts.{0} C) × PLift (HasStrongEpiMonoFactorisations C)
noncomputable abbrev JBMonoOverCoproductImageProperty (x : JBMonoOverCoproductImage) : Prop := by
  rcases x with ⟨C,c,J,j,Y,F,⟨h⟩,⟨k⟩⟩
  exact let a := MonoOver.strongEpiMonoFactorisationSigmaDesc F; a.e ≫ a.m = Sigma.desc (fun i => (F.obj i).arrow)
/-- a diagram of monomorphisms into a common target -/
abbrev JBMonoOverCoproductLimit : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ Y : C, Σ _F : J ⥤ MonoOver Y, PLift (HasCoproducts.{0} C) × PLift (HasStrongEpiMonoFactorisations C)
noncomputable abbrev JBMonoOverCoproductLimitProperty (x : JBMonoOverCoproductLimit) : Prop := by
  rcases x with ⟨C,c,J,j,Y,F,⟨h⟩,⟨k⟩⟩
  exact (MonoOver.isColimitCoconeOfHasStrongEpiMonoFactorisation F).desc (MonoOver.coconeOfHasStrongEpiMonoFactorisation F) = 𝟙 _
/-- a cocone on a diagram of monomorphisms -/
abbrev JBMonoOverCoproductLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ J : Type, Σ j : SmallCategory J, letI := j; Σ Y : C, Σ F : J ⥤ MonoOver Y, PLift (HasCoproducts.{0} C) × PLift (HasStrongEpiMonoFactorisations C) × Cocone F
noncomputable abbrev JBMonoOverCoproductLiftProperty (x : JBMonoOverCoproductLift) : Prop := by
  rcases x with ⟨C,c,J,j,Y,F,⟨h⟩,⟨k⟩,d⟩
  exact (MonoOver.liftStructOfHasStrongEpiMonoFactorisation F d).l ≫ d.pt.arrow = (MonoOver.strongEpiMonoFactorisationSigmaDesc F).m
end JBMonoOverCoproductImagesModels
section JBMonoOverFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- a map factoring through a monomorphism -/
abbrev JBMonoOverFactorization : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ Y : C, Σ P : MonoOver Y, Σ f : X ⟶ Y, PLift (P.Factors f)
noncomputable abbrev JBMonoOverFactorizationProperty (x : JBMonoOverFactorization) : Prop := by
  rcases x with ⟨C,c,X,Y,P,f,⟨h⟩⟩
  exact P.factorThru f h ≫ P.arrow = f
end JBMonoOverFactorizationsModels
section JBMonoOverLatticeComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- two monomorphisms and a common lower bound -/
abbrev JBMonoOverIntersection : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ A : MonoOver X, Σ B : MonoOver X, Σ D : MonoOver X, (D ⟶ A) × (D ⟶ B) × PLift (HasPullbacks C)
noncomputable abbrev JBMonoOverIntersectionProperty (x : JBMonoOverIntersection) : Prop := by
  rcases x with ⟨C,c,X,A,B,D,f,g,⟨h⟩⟩
  exact MonoOver.leInf A B D f g ≫ MonoOver.infLERight A B = g
/-- two monomorphisms and a common upper bound -/
abbrev JBMonoOverUnion : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, Σ A : MonoOver X, Σ B : MonoOver X, Σ D : MonoOver X, (A ⟶ D) × (B ⟶ D) × PLift (HasImages C) × PLift (HasBinaryCoproducts C)
noncomputable abbrev JBMonoOverUnionProperty (x : JBMonoOverUnion) : Prop := by
  rcases x with ⟨C,c,X,A,B,D,f,g,⟨h⟩,⟨k⟩⟩
  exact MonoOver.leSupRight A B ≫ MonoOver.supLe A B D f g = g
/-- a monomorphism in a category with monic initial arrows -/
abbrev JBMonoOverBottomComposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : C, MonoOver X × PLift (HasInitial C) × PLift (InitialMonoClass C)
noncomputable abbrev JBMonoOverBottomCompositeProperty (x : JBMonoOverBottomComposite) : Prop := by
  rcases x with ⟨C,c,X,A,⟨h⟩,⟨k⟩⟩
  exact MonoOver.botLE A ≫ MonoOver.leTop A = MonoOver.leTop _
end JBMonoOverLatticeComparisonsModels
section JBClassifierTerminalComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a subobject classifier -/
abbrev JBClassifierTerminal : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Subobject.Classifier C
noncomputable abbrev JBClassifierTerminalProperty (x : JBClassifierTerminal) : Prop := by
  rcases x with ⟨C,c,k⟩
  exact (Subobject.Classifier.isTerminalΩ₀ (c := k)).from k.Ω₀ = 𝟙 _
/-- a representation of the subobject presheaf and a test object -/
abbrev JBRepresentedClassifierArrow : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ y : PLift (HasPullbacks C), letI := y.down; Σ X : C, SubobjectRepresentableBy X × C
noncomputable abbrev JBRepresentedClassifierArrowProperty (x : JBRepresentedClassifierArrow) : Prop := by
  rcases x with ⟨C,c,⟨y⟩,X,h,A⟩
  exact h.χ₀ A = h.isTerminalΩ₀.from A
end JBClassifierTerminalComparisonsModels
section JBRepresentedClassifierComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a representation of the subobject presheaf with a chosen terminal object -/
abbrev JBTruthDomainIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ y : PLift (HasPullbacks C), letI := y.down; Σ X : C, SubobjectRepresentableBy X × PLift (HasTerminal C)
noncomputable abbrev JBTruthDomainIsoProperty (x : JBTruthDomainIso) : Prop := by
  rcases x with ⟨C,c,⟨y⟩,X,h,⟨k⟩⟩
  exact let e := h.isoΩ₀; e.hom ≫ e.inv = 𝟙 _
/-- a representation of the subobject presheaf with a chosen terminal object -/
abbrev JBRepresentedClassifierMono : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ y : PLift (HasPullbacks C), letI := y.down; Σ X : C, SubobjectRepresentableBy X × PLift (HasTerminal C)
noncomputable abbrev JBRepresentedClassifierMonoProperty (x : JBRepresentedClassifierMono) : Prop := by
  rcases x with ⟨C,c,⟨y⟩,X,h,⟨k⟩⟩
  exact Mono h.classifier.truth
end JBRepresentedClassifierComparisonsModels
section JBIteratedMonoSlicesModels
open CategoryTheory CategoryTheory.Limits
/-- an iterated slice whose comparison preserves monomorphisms in both directions -/
abbrev JBIteratedMonoSlice : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ A : C, Σ f : Over A, PLift (∀ g : MonoOver f, Mono ((Over.iteratedSliceEquiv f).functor.obj ((MonoOver.forget f).obj g)).hom) × PLift (∀ g : MonoOver f.left, Mono ((Over.iteratedSliceEquiv f).inverse.obj ((MonoOver.forget f.left).obj g)).hom) × MonoOver f
noncomputable abbrev JBIteratedMonoSliceProperty (x : JBIteratedMonoSlice) : Prop := by
  rcases x with ⟨C,c,A,f,⟨h⟩,⟨k⟩,g⟩
  exact let e := (MonoOver.slice (f := f) h k).unitIso.app g; e.hom ≫ e.inv = 𝟙 _
end JBIteratedMonoSlicesModels
section JBLeftArrowHomotopyDiagonalsModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows in a preadditive category with a chosen map -/
abbrev JBLeftArrowReflexive : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, (U ⟶ V)
noncomputable abbrev JBLeftArrowReflexiveProperty (x : JBLeftArrowReflexive) : Prop := by
  rcases x with ⟨C,c,a,U,V,f⟩
  exact (Arrow.LeftHomotopy.refl f).hom = 0
/-- maps of arrows in a preadditive category with a given equality -/
abbrev JBLeftArrowEquality : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, PLift (f = g)
noncomputable abbrev JBLeftArrowEqualityProperty (x : JBLeftArrowEquality) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,⟨e⟩⟩
  exact (Arrow.LeftHomotopy.ofEq e).hom = 0
/-- maps of arrows in a preadditive category with a homotopy -/
abbrev JBLeftArrowReverse : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.LeftHomotopy f g
noncomputable abbrev JBLeftArrowReverseProperty (x : JBLeftArrowReverse) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,k⟩
  exact k.symm.hom = -k.hom
/-- maps of arrows in a preadditive category with a homotopy -/
abbrev JBLeftArrowRelation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.LeftHomotopy f g
noncomputable abbrev JBLeftArrowRelationProperty (x : JBLeftArrowRelation) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,k⟩
  exact Arrow.leftHomotopic C g f
end JBLeftArrowHomotopyDiagonalsModels
section JBRightArrowHomotopyDiagonalsModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows in a preadditive category with a chosen map -/
abbrev JBRightArrowReflexive : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, (U ⟶ V)
noncomputable abbrev JBRightArrowReflexiveProperty (x : JBRightArrowReflexive) : Prop := by
  rcases x with ⟨C,c,a,U,V,f⟩
  exact (Arrow.RightHomotopy.refl f).hom = 0
/-- maps of arrows in a preadditive category with a given equality -/
abbrev JBRightArrowEquality : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, PLift (f = g)
noncomputable abbrev JBRightArrowEqualityProperty (x : JBRightArrowEquality) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,⟨e⟩⟩
  exact (Arrow.RightHomotopy.ofEq e).hom = 0
/-- maps of arrows in a preadditive category with a homotopy -/
abbrev JBRightArrowReverse : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.RightHomotopy f g
noncomputable abbrev JBRightArrowReverseProperty (x : JBRightArrowReverse) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,k⟩
  exact k.symm.hom = -k.hom
/-- maps of arrows in a preadditive category with a homotopy -/
abbrev JBRightArrowRelation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.RightHomotopy f g
noncomputable abbrev JBRightArrowRelationProperty (x : JBRightArrowRelation) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,k⟩
  exact Arrow.rightHomotopic C g f
end JBRightArrowHomotopyDiagonalsModels
section JBLeftArrowHomotopySumsModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows in a preadditive category with two successive homotopies -/
abbrev JBLeftArrowTransitive : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Σ l : U ⟶ V, Arrow.LeftHomotopy f g × Arrow.LeftHomotopy g l
noncomputable abbrev JBLeftArrowTransitiveProperty (x : JBLeftArrowTransitive) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,l,k,m⟩
  exact (k.trans m).hom = k.hom + m.hom
/-- maps of arrows in a preadditive category with two homotopies -/
abbrev JBLeftArrowSum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Σ l : U ⟶ V, Σ r : U ⟶ V, Arrow.LeftHomotopy f g × Arrow.LeftHomotopy l r
noncomputable abbrev JBLeftArrowSumProperty (x : JBLeftArrowSum) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,l,r,k,m⟩
  exact (k.add m).hom = k.hom + m.hom
end JBLeftArrowHomotopySumsModels
section JBRightArrowHomotopySumsModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows in a preadditive category with two successive homotopies -/
abbrev JBRightArrowTransitive : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Σ l : U ⟶ V, Arrow.RightHomotopy f g × Arrow.RightHomotopy g l
noncomputable abbrev JBRightArrowTransitiveProperty (x : JBRightArrowTransitive) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,l,k,m⟩
  exact (k.trans m).hom = k.hom + m.hom
/-- maps of arrows in a preadditive category with two homotopies -/
abbrev JBRightArrowSum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Σ l : U ⟶ V, Σ r : U ⟶ V, Arrow.RightHomotopy f g × Arrow.RightHomotopy l r
noncomputable abbrev JBRightArrowSumProperty (x : JBRightArrowSum) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,l,r,k,m⟩
  exact (k.add m).hom = k.hom + m.hom
end JBRightArrowHomotopySumsModels
section JBLeftArrowHomotopyCompositionModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows with a left homotopy -/
abbrev JBLeftArrowPre : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ W : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.LeftHomotopy f g × (W ⟶ U)
noncomputable abbrev JBLeftArrowPreProperty (x : JBLeftArrowPre) : Prop := by
  rcases x with ⟨C,c,a,U,V,W,f,g,k,l⟩
  exact (k.compLeft l).hom = l.right ≫ k.hom
/-- maps of arrows with a left homotopy -/
abbrev JBLeftArrowPost : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ W : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.LeftHomotopy f g × (V ⟶ W)
noncomputable abbrev JBLeftArrowPostProperty (x : JBLeftArrowPost) : Prop := by
  rcases x with ⟨C,c,a,U,V,W,f,g,k,l⟩
  exact (k.compRight l).hom = k.hom ≫ l.left
/-- maps of arrows with a left homotopy -/
abbrev JBLeftArrowComposition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ W : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Σ l : V ⟶ W, Σ m : V ⟶ W, Arrow.LeftHomotopy f g × Arrow.LeftHomotopy l m
noncomputable abbrev JBLeftArrowCompositionProperty (x : JBLeftArrowComposition) : Prop := by
  rcases x with ⟨C,c,a,U,V,W,f,g,l,m,k,r⟩
  exact (k.comp r).hom = k.hom ≫ l.left + g.right ≫ r.hom
end JBLeftArrowHomotopyCompositionModels
section JBRightArrowHomotopyCompositionModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows with a right homotopy -/
abbrev JBRightArrowPre : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ W : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.RightHomotopy f g × (W ⟶ U)
noncomputable abbrev JBRightArrowPreProperty (x : JBRightArrowPre) : Prop := by
  rcases x with ⟨C,c,a,U,V,W,f,g,k,l⟩
  exact (k.compLeft l).hom = l.right ≫ k.hom
/-- maps of arrows with a right homotopy -/
abbrev JBRightArrowPost : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ W : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.RightHomotopy f g × (V ⟶ W)
noncomputable abbrev JBRightArrowPostProperty (x : JBRightArrowPost) : Prop := by
  rcases x with ⟨C,c,a,U,V,W,f,g,k,l⟩
  exact (k.compRight l).hom = k.hom ≫ l.left
/-- maps of arrows with a right homotopy -/
abbrev JBRightArrowComposition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ W : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Σ l : V ⟶ W, Σ m : V ⟶ W, Arrow.RightHomotopy f g × Arrow.RightHomotopy l m
noncomputable abbrev JBRightArrowCompositionProperty (x : JBRightArrowComposition) : Prop := by
  rcases x with ⟨C,c,a,U,V,W,f,g,l,m,k,r⟩
  exact (k.comp r).hom = k.hom ≫ l.left + g.right ≫ r.hom
end JBRightArrowHomotopyCompositionModels
section JBLeftArrowIdentityHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows with a left homotopy -/
abbrev JBLeftArrowPreId : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : V ⟶ V, Arrow.LeftHomotopy f (𝟙 V) × (U ⟶ V)
noncomputable abbrev JBLeftArrowPreIdProperty (x : JBLeftArrowPreId) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,k,l⟩
  exact (k.compLeftId l).hom = l.right ≫ k.hom
/-- maps of arrows with a left homotopy -/
abbrev JBLeftArrowPostId : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ U, Arrow.LeftHomotopy f (𝟙 U) × (U ⟶ V)
noncomputable abbrev JBLeftArrowPostIdProperty (x : JBLeftArrowPostId) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,k,l⟩
  exact (k.compRightId l).hom = k.hom ≫ l.left
end JBLeftArrowIdentityHomotopiesModels
section JBRightArrowIdentityHomotopiesModels
open CategoryTheory CategoryTheory.Limits
/-- maps of arrows with a right homotopy -/
abbrev JBRightArrowPreId : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : V ⟶ V, Arrow.RightHomotopy f (𝟙 V) × (U ⟶ V)
noncomputable abbrev JBRightArrowPreIdProperty (x : JBRightArrowPreId) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,k,l⟩
  exact (k.compLeftId l).hom = l.right ≫ k.hom
/-- maps of arrows with a right homotopy -/
abbrev JBRightArrowPostId : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ U, Arrow.RightHomotopy f (𝟙 U) × (U ⟶ V)
noncomputable abbrev JBRightArrowPostIdProperty (x : JBRightArrowPostId) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,k,l⟩
  exact (k.compRightId l).hom = k.hom ≫ l.left
end JBRightArrowIdentityHomotopiesModels
section JBArrowHomotopyDifferencesModels
open CategoryTheory CategoryTheory.Limits
/-- a homotopy between parallel squares -/
abbrev JBFreydLeftDifference : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.LeftHomotopy f g
noncomputable abbrev JBFreydLeftDifferenceProperty (x : JBFreydLeftDifference) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,x⟩
  exact let e := Arrow.LeftHomotopy.equivSubZero (f := f) (g := g); e.symm (e x) = x
/-- a homotopy between parallel squares -/
abbrev JBFreydRightDifference : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, Arrow.RightHomotopy f g
noncomputable abbrev JBFreydRightDifferenceProperty (x : JBFreydRightDifference) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,x⟩
  exact let e := Arrow.RightHomotopy.equivSubZero (f := f) (g := g); e.symm (e x) = x
end JBArrowHomotopyDifferencesModels
section JBPreadditiveCompositionMapsModels
open CategoryTheory CategoryTheory.Limits
/-- composable arrows in a preadditive category -/
abbrev JBPreadditiveComposition0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (X ⟶ Y) × (Y ⟶ Z) × (Y ⟶ Z)
noncomputable abbrev JBPreadditiveComposition0Property (x : JBPreadditiveComposition0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,u,x,y⟩
  exact let f := Preadditive.leftComp Z u; f (x+y) = f x + f y
/-- composable arrows in a preadditive category -/
abbrev JBPreadditiveComposition1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ Z : C, (Y ⟶ Z) × (X ⟶ Y) × (X ⟶ Y)
noncomputable abbrev JBPreadditiveComposition1Property (x : JBPreadditiveComposition1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,u,x,y⟩
  exact let f := Preadditive.rightComp X u; f (x+y) = f x + f y
/-- composable arrows in a preadditive category -/
abbrev JBPreadditiveComposition2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ _Z : C, (X ⟶ Y) × (X ⟶ Y)
noncomputable abbrev JBPreadditiveComposition2Property (x : JBPreadditiveComposition2) : Prop := by
  rcases x with ⟨C,c,a,X,Y,Z,x,y⟩
  exact let f := Preadditive.compHom (P := X) (Q := Y) (R := Z); f (x+y) = f x + f y
end JBPreadditiveCompositionMapsModels
section JBOppositeAdditiveMapsModels
open CategoryTheory CategoryTheory.Limits
/-- two parallel arrows in a preadditive category -/
abbrev JBOppositeAdditive0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, (X ⟶ Y) × (X ⟶ Y)
noncomputable abbrev JBOppositeAdditive0Property (x : JBOppositeAdditive0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,x,y⟩
  exact let f := opHom X Y; f (x+y) = f x + f y
/-- two parallel arrows in a preadditive category -/
abbrev JBOppositeAdditive1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, (Opposite.op X ⟶ Opposite.op Y) × (Opposite.op X ⟶ Opposite.op Y)
noncomputable abbrev JBOppositeAdditive1Property (x : JBOppositeAdditive1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,x,y⟩
  exact let f := unopHom (Opposite.op X) (Opposite.op Y); f (x+y) = f x + f y
end JBOppositeAdditiveMapsModels
section JBNaturalTransformationSumsModels
open CategoryTheory CategoryTheory.Limits
/-- two natural transformations and an object -/
abbrev JBNatTransAppSum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C, Σ G : C ⥤ C, C × (F ⟶ G) × (F ⟶ G)
noncomputable abbrev JBNatTransAppSumProperty (x : JBNatTransAppSum) : Prop := by
  rcases x with ⟨C,c,a,F,G,X,x,y⟩
  exact let f := NatTrans.appHom (F := F) (G := G) X; f (x+y) = f x + f y
end JBNaturalTransformationSumsModels
section JBSemiadditiveLeftSumsModels
open CategoryTheory CategoryTheory.Limits
/-- an arrow in a category with zero maps and binary biproducts -/
abbrev JBSemiadditiveLeftSum : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : HasZeroMorphisms C, letI := z; Σ X : C, Σ Y : C, PLift (HasBinaryBiproducts C) × (X ⟶ Y)
noncomputable abbrev JBSemiadditiveLeftSumProperty (x : JBSemiadditiveLeftSum) : Prop := by
  rcases x with ⟨C,c,z,X,Y,⟨h⟩,f⟩
  exact SemiadditiveOfBinaryBiproducts.leftAdd X Y 0 f = f
end JBSemiadditiveLeftSumsModels
section JBPreadditiveYonedaComponentsModels
open CategoryTheory CategoryTheory.Limits
/-- an additive endofunctor and a map -/
abbrev JBAdditiveYonedaComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ F : C ⥤ C, Σ X : C, Σ Y : C, PLift F.Additive × (X ⟶ Y)
noncomputable abbrev JBAdditiveYonedaComponentProperty (x : JBAdditiveYonedaComponent) : Prop := by
  rcases x with ⟨C,c,a,F,X,Y,⟨h⟩,f⟩
  exact (preadditiveYonedaMap F Y).app (Opposite.op X) f = F.map f
end JBPreadditiveYonedaComponentsModels
section JBPreadditiveGroupComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a preadditive category with braided cartesian monoidal structure -/
abbrev JBAdditiveCommGrpEquivalence : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ m : CartesianMonoidalCategory C, letI := m; PLift (BraidedCategory C)
noncomputable abbrev JBAdditiveCommGrpEquivalenceProperty (x : JBAdditiveCommGrpEquivalence) : Prop := by
  rcases x with ⟨C,c,a,m,⟨h⟩⟩
  exact let e := Preadditive.commGrpEquivalenceAux (C := C); e.hom ≫ e.inv = 𝟙 _
end JBPreadditiveGroupComparisonsModels
section JBResolutionForkFactorizationsModels
open CategoryTheory CategoryTheory.Limits
/-- an object with an injective resolution -/
abbrev JBInjectiveResolutionFork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : PLift (HasZeroObject C), letI := z.down; Σ h : HasZeroMorphisms C, letI := h; Σ Z : C, InjectiveResolution Z
noncomputable abbrev JBInjectiveResolutionForkProperty (x : JBInjectiveResolutionFork) : Prop := by
  rcases x with ⟨C,c,⟨z⟩,h,Z,P⟩
  exact let s := P.kernelFork; let e := P.isLimitKernelFork; e.lift s ≫ s.ι = s.ι
/-- an object with a projective resolution -/
abbrev JBProjectiveResolutionFork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ z : PLift (HasZeroObject C), letI := z.down; Σ h : HasZeroMorphisms C, letI := h; Σ Z : C, ProjectiveResolution Z
noncomputable abbrev JBProjectiveResolutionForkProperty (x : JBProjectiveResolutionFork) : Prop := by
  rcases x with ⟨C,c,⟨z⟩,h,Z,P⟩
  exact let s := P.cokernelCofork; let e := P.isColimitCokernelCofork; s.π ≫ e.desc s = s.π
end JBResolutionForkFactorizationsModels
section JBInternalProjectiveRetractsModels
open CategoryTheory CategoryTheory.Limits
/-- a retract of an internally projective object in a closed monoidal category -/
abbrev JBInternalProjectiveRetract : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ n : MonoidalClosed C, letI := n; Σ X : C, Σ Y : C, Retract X Y × PLift (isInternallyProjective Y)
noncomputable abbrev JBInternalProjectiveRetractProperty (x : JBInternalProjectiveRetract) : Prop := by
  rcases x with ⟨C,c,m,n,X,Y,r,⟨h⟩⟩
  exact isInternallyProjective X
end JBInternalProjectiveRetractsModels
section JBOppositeEndomorphismCoordinatesModels
open CategoryTheory CategoryTheory.Limits
/-- an endomorphism of an object in a preadditive category -/
abbrev JBEndomorphismOppositeCoordinate : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ G : C, (G ⟶ G)
noncomputable abbrev JBEndomorphismOppositeCoordinateProperty (x : JBEndomorphismOppositeCoordinate) : Prop := by
  rcases x with ⟨C,c,a,G,x⟩
  exact let e := Preadditive.homSelfLinearEquivEndMulOpposite G; e.symm (e x) = x
end JBOppositeEndomorphismCoordinatesModels
section JBAdditiveEnvelopeIdentitiesModels
open CategoryTheory CategoryTheory.Limits
/-- a matrix of morphisms between two objects of the additive envelope -/
abbrev JBMatIdentityProduct : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ M : Mat_ C, Σ N : Mat_ C, Mat_.Hom M N
noncomputable abbrev JBMatIdentityProductProperty (x : JBMatIdentityProduct) : Prop := by
  rcases x with ⟨C,c,a,M,N,f⟩
  exact Mat_.Hom.comp (Mat_.Hom.id M) f = f
end JBAdditiveEnvelopeIdentitiesModels
section JBAdditiveEnvelopeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- an additive endofunctor on a category with finite biproducts -/
abbrev JBMatEmbeddingLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasFiniteBiproducts C), letI := h.down; Σ F : C ⥤ C, PLift F.Additive
noncomputable abbrev JBMatEmbeddingLiftProperty (x : JBMatEmbeddingLift) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,F,⟨z⟩⟩
  exact let e := Mat_.embeddingLiftIso F; e.hom ≫ e.inv = 𝟙 _
/-- an additive extension of an additive endofunctor together with an isomorphism on restriction -/
abbrev JBMatLiftUnique : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasFiniteBiproducts C), letI := h.down; Σ F : C ⥤ C, Σ t : PLift F.Additive, letI := t.down; Σ L : Mat_ C ⥤ C, PLift L.Additive × (Mat_.embedding C ⋙ L ≅ F)
noncomputable abbrev JBMatLiftUniqueProperty (x : JBMatLiftUnique) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,F,⟨t⟩,L,⟨z⟩,α⟩
  exact let e := Mat_.liftUnique F L α; e.inv ≫ e.hom = 𝟙 _
end JBAdditiveEnvelopeLiftsModels
section JBAdditiveEnvelopeEquivalencesModels
open CategoryTheory CategoryTheory.Limits
/-- the additive envelope of a preadditive category -/
abbrev JBMatLiftExt : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Preadditive C
noncomputable abbrev JBMatLiftExtProperty (x : JBMatLiftExt) : Prop := by
  rcases x with ⟨C,c,a⟩
  exact let e := Mat_.ext (Mat_.equivalenceSelfOfHasFiniteBiproductsAux (C := Mat_ C)); e.hom ≫ e.inv = 𝟙 _
/-- a pointed preadditive category -/
abbrev JBMatIteratedEnvelope : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; C
noncomputable abbrev JBMatIteratedEnvelopeProperty (x : JBMatIteratedEnvelope) : Prop := by
  rcases x with ⟨C,c,a,X⟩
  exact let e := (Mat_.equivalenceSelfOfHasFiniteBiproducts (Mat_ C)).counitIso.app ((Mat_.embedding C).obj X); e.hom ≫ e.inv = 𝟙 _
end JBAdditiveEnvelopeEquivalencesModels
section JBRightFreydCokernelDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive.RightFreyd
/-- a square in a preadditive category with binary biproducts -/
abbrev JBRightFreydCandidateDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ U : Arrow C, Σ V : Arrow C, (U ⟶ V)
noncomputable abbrev JBRightFreydCandidateDescentProperty (x : JBRightFreydCandidateDescent) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,U,V,f⟩
  exact Candidate.π f ≫ Candidate.desc f (Candidate.π f) (Candidate.condition f) = Candidate.π f
/-- a square in a preadditive category with binary biproducts -/
abbrev JBRightFreydCandidateCofork : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ U : Arrow C, Σ V : Arrow C, (U ⟶ V)
noncomputable abbrev JBRightFreydCandidateCoforkProperty (x : JBRightFreydCandidateCofork) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,U,V,f⟩
  exact let s := Candidate.cokernelCofork f; s.π ≫ (Candidate.isColimitCokernelCofork f).desc s = s.π
end JBRightFreydCokernelDescentsModels
section JBKernelBiconeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a binary bicone whose left injection is the kernel of the second projection -/
abbrev JBKernelBiconeLift0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ b : BinaryBicone X Y, IsLimit b.sndKernelFork
noncomputable abbrev JBKernelBiconeLift0Property (x : JBKernelBiconeLift0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,b,h⟩
  exact let l := (b.isBilimitOfKernelInl h).isLimit; l.lift b.toCone = 𝟙 _
/-- a binary bicone whose right injection is the kernel of the first projection -/
abbrev JBKernelBiconeLift1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ b : BinaryBicone X Y, IsLimit b.fstKernelFork
noncomputable abbrev JBKernelBiconeLift1Property (x : JBKernelBiconeLift1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,b,h⟩
  exact let l := (b.isBilimitOfKernelInr h).isLimit; l.lift b.toCone = 𝟙 _
end JBKernelBiconeLiftsModels
section JBCokernelBiconeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a binary bicone whose first projection is the cokernel of the right injection -/
abbrev JBCokernelBiconeLift0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ b : BinaryBicone X Y, IsColimit b.inrCokernelCofork
noncomputable abbrev JBCokernelBiconeLift0Property (x : JBCokernelBiconeLift0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,b,h⟩
  exact let l := (b.isBilimitOfCokernelFst h).isLimit; l.lift b.toCone = 𝟙 _
/-- a binary bicone whose second projection is the cokernel of the left injection -/
abbrev JBCokernelBiconeLift1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ b : BinaryBicone X Y, IsColimit b.inlCokernelCofork
noncomputable abbrev JBCokernelBiconeLift1Property (x : JBCokernelBiconeLift1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,b,h⟩
  exact let l := (b.isBilimitOfCokernelSnd h).isLimit; l.lift b.toCone = 𝟙 _
end JBCokernelBiconeLiftsModels
section JBUniversalBiconeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a binary bicone whose cone is a product -/
abbrev JBUniversalBiconeLift0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ b : BinaryBicone X Y, IsLimit b.toCone
noncomputable abbrev JBUniversalBiconeLift0Property (x : JBUniversalBiconeLift0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,b,h⟩
  exact let l := (isBinaryBilimitOfIsLimit b h).isLimit; l.lift b.toCone = 𝟙 _
/-- a binary bicone whose cocone is a coproduct -/
abbrev JBUniversalBiconeLift1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ b : BinaryBicone X Y, IsColimit b.toCocone
noncomputable abbrev JBUniversalBiconeLift1Property (x : JBUniversalBiconeLift1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,b,h⟩
  exact let l := (isBinaryBilimitOfIsColimit b h).isLimit; l.lift b.toCone = 𝟙 _
end JBUniversalBiconeLiftsModels
section JBBinaryUniversalConeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a binary product cone in a preadditive category -/
abbrev JBBinaryUniversalConeLift0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ t : Cone (pair X Y), IsLimit t
noncomputable abbrev JBBinaryUniversalConeLift0Property (x : JBBinaryUniversalConeLift0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,t,h⟩
  exact let l := (binaryBiconeIsBilimitOfLimitConeOfIsLimit h).isLimit; l.lift (BinaryBicone.ofLimitCone h).toCone = 𝟙 _
/-- a binary coproduct cocone in a preadditive category -/
abbrev JBBinaryUniversalConeLift1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ t : Cocone (pair X Y), IsColimit t
noncomputable abbrev JBBinaryUniversalConeLift1Property (x : JBBinaryUniversalConeLift1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,t,h⟩
  exact let l := (binaryBiconeIsBilimitOfColimitCoconeOfIsColimit h).isLimit; l.lift (BinaryBicone.ofColimitCocone h).toCone = 𝟙 _
end JBBinaryUniversalConeLiftsModels
section JBSplitArrowBiconeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a split monomorphism with a cokernel -/
abbrev JBSplitArrowBiconeLift0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ s : PLift (IsSplitMono f), letI := s.down; Σ t : CokernelCofork f, IsColimit t
noncomputable abbrev JBSplitArrowBiconeLift0Property (x : JBSplitArrowBiconeLift0) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,⟨s⟩,t,h⟩
  exact let l := (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel h).isLimit; l.lift (binaryBiconeOfIsSplitMonoOfCokernel h).toCone = 𝟙 _
/-- a split epimorphism with a kernel -/
abbrev JBSplitArrowBiconeLift1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ X : C, Σ Y : C, Σ f : X ⟶ Y, Σ s : PLift (IsSplitEpi f), letI := s.down; Σ t : KernelFork f, IsLimit t
noncomputable abbrev JBSplitArrowBiconeLift1Property (x : JBSplitArrowBiconeLift1) : Prop := by
  rcases x with ⟨C,c,a,X,Y,f,⟨s⟩,t,h⟩
  exact let l := (isBilimitBinaryBiconeOfIsSplitEpiOfKernel h).isLimit; l.lift (binaryBiconeOfIsSplitEpiOfKernel h).toCone = 𝟙 _
end JBSplitArrowBiconeLiftsModels
section JBAdjointPresentationArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- an injective presentation and an adjunction whose left adjoint preserves monomorphisms -/
abbrev JBAdjointInjectivePresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ G : C ⥤ C, Σ X : C, (F ⊣ G) × PLift (F.PreservesMonomorphisms) × InjectivePresentation X
noncomputable abbrev JBAdjointInjectivePresentationProperty (x : JBAdjointInjectivePresentation) : Prop := by
  rcases x with ⟨C,c,F,G,X,u,⟨h⟩,P⟩
  exact Mono (u.mapInjectivePresentation X P).f
/-- a projective presentation and an adjunction whose right adjoint preserves epimorphisms -/
abbrev JBAdjointProjectivePresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ G : C ⥤ C, Σ X : C, (F ⊣ G) × PLift (G.PreservesEpimorphisms) × ProjectivePresentation X
noncomputable abbrev JBAdjointProjectivePresentationProperty (x : JBAdjointProjectivePresentation) : Prop := by
  rcases x with ⟨C,c,F,G,X,u,⟨h⟩,P⟩
  exact Epi (u.mapProjectivePresentation X P).f
/-- an adjunction whose left adjoint preserves and reflects monomorphisms and an injective presentation of the image -/
abbrev JBReflectedInjectivePresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C, Σ G : C ⥤ C, Σ X : C, (F ⊣ G) × PLift F.PreservesMonomorphisms × PLift F.ReflectsMonomorphisms × InjectivePresentation (F.obj X)
noncomputable abbrev JBReflectedInjectivePresentationProperty (x : JBReflectedInjectivePresentation) : Prop := by
  rcases x with ⟨C,c,F,G,X,u,⟨h⟩,⟨r⟩,P⟩
  exact Mono (u.injectivePresentationOfMap X P).f
end JBAdjointPresentationArrowsModels
section JBEquivalentPresentationArrowsModels
open CategoryTheory CategoryTheory.Limits
/-- an autoequivalence and an injective presentation of the image of an object -/
abbrev JBEquivalentInjectivePresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ E : C ≌ C, Σ X : C, InjectivePresentation (E.functor.obj X)
noncomputable abbrev JBEquivalentInjectivePresentationProperty (x : JBEquivalentInjectivePresentation) : Prop := by
  rcases x with ⟨C,c,E,X,P⟩
  exact Mono (E.injectivePresentationOfMapInjectivePresentation X P).f
/-- an autoequivalence and a projective presentation of the image of an object -/
abbrev JBEquivalentProjectivePresentation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ E : C ≌ C, Σ X : C, ProjectivePresentation (E.functor.obj X)
noncomputable abbrev JBEquivalentProjectivePresentationProperty (x : JBEquivalentProjectivePresentation) : Prop := by
  rcases x with ⟨C,c,E,X,P⟩
  exact Epi (E.projectivePresentationOfMapProjectivePresentation X P).f
end JBEquivalentPresentationArrowsModels
section JBBiproductEliminationComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- a biproduct isomorphism with invertible upper left block -/
abbrev JBBiprodIsoElimination : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ X : C, Σ Y : C, Σ U : C, Σ V : C, Σ f : X ⊞ Y ≅ U ⊞ V, PLift (IsIso (biprod.inl ≫ f.hom ≫ biprod.fst))
noncomputable abbrev JBBiprodIsoEliminationProperty (x : JBBiprodIsoElimination) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X,Y,U,V,f,⟨t⟩⟩
  exact let e := Biprod.isoElim f; e.hom ≫ e.inv = 𝟙 _
/-- an invertible block matrix whose first diagonal entry is invertible -/
abbrev JBBiprodIsoBlockElimination : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasBinaryBiproducts C), letI := h.down; Σ X : C, Σ Y : C, Σ U : C, Σ V : C, Σ f : X ⟶ U, Σ g : X ⟶ V, Σ j : Y ⟶ U, Σ k : Y ⟶ V, PLift (IsIso f) × PLift (IsIso (Biprod.ofComponents f g j k))
noncomputable abbrev JBBiprodIsoBlockEliminationProperty (x : JBBiprodIsoBlockElimination) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,X,Y,U,V,f,g,j,k,⟨t⟩,⟨r⟩⟩
  exact let e := Biprod.isoElim' f g j k; e.inv ≫ e.hom = 𝟙 _
end JBBiproductEliminationComparisonsModels
section JBGroupCoyonedaComparisonModels
open CategoryTheory CategoryTheory.Limits
/-- two abelian groups -/
abbrev JBGroupAdditiveCoyoneda : Type _ := AddCommGrpCat.{0} × AddCommGrpCat.{0}
noncomputable abbrev JBGroupAdditiveCoyonedaProperty (x : JBGroupAdditiveCoyoneda) : Prop := by
  rcases x with ⟨X,Y⟩
  exact let e := (AddCommGrpCat.preadditiveCoyonedaIso.app (Opposite.op X)).app Y; e.hom ≫ e.inv = 𝟙 _
end JBGroupCoyonedaComparisonModels
section JBRightFreydEqualityWitnessesModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive.RightFreyd
/-- two parallel squares with equal images in the right Freyd category -/
abbrev JBRightFreydEqualityWitness : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ U : Arrow C, Σ V : Arrow C, Σ f : U ⟶ V, Σ g : U ⟶ V, PLift ((quotient C).map f = (quotient C).map g)
noncomputable abbrev JBRightFreydEqualityWitnessProperty (x : JBRightFreydEqualityWitness) : Prop := by
  rcases x with ⟨C,c,a,U,V,f,g,⟨h⟩⟩
  exact let t := homotopyOfEq f g h; f.right - g.right = t.hom ≫ V.hom
end JBRightFreydEqualityWitnessesModels
section JBOrthogonalMatrixCoordinatesModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism between finite biproducts of members of a hom orthogonal family in a linear category -/
abbrev JBHomOrthogonalCoordinates : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ h : PLift (HasFiniteBiproducts C), letI := h.down; Σ R : Type, Σ r : Semiring R, letI := r; Σ l : CategoryTheory.Linear R C, letI := l; Σ I : Type, Σ s : I → C, Σ A : Type, Σ B : Type, Σ m : PLift (Finite A), letI := m.down; Σ n : PLift (Finite B), letI := n.down; Σ f : A → I, Σ g : B → I, PLift (HomOrthogonal s) × ((⨁ fun i => s (f i)) ⟶ ⨁ fun j => s (g j))
noncomputable abbrev JBHomOrthogonalCoordinatesProperty (x : JBHomOrthogonalCoordinates) : Prop := by
  rcases x with ⟨C,c,a,⟨h⟩,R,r,l,I,s,A,B,⟨m⟩,⟨n⟩,f,g,⟨o⟩,x⟩
  exact let e := HomOrthogonal.matrixDecompositionLinearEquiv (R := R) (f := f) (g := g) o; e.symm (e x) = x
end JBOrthogonalMatrixCoordinatesModels
section JBGradedTensorUnitComponentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory
/-- a monoidal category with an initial object and grading by the natural numbers -/
abbrev JBGradedUnitZeroComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; PLift (HasInitial C)
noncomputable abbrev JBGradedUnitZeroComponentProperty (x : JBGradedUnitZeroComponent) : Prop := by
  rcases x with ⟨C,c,m,⟨h⟩⟩
  exact let e := GradedObject.Monoidal.tensorUnit₀ (I := ℕ) (C := C); e.hom ≫ e.inv = 𝟙 _
/-- a monoidal category with an initial object and a positive degree indexed by its predecessor -/
abbrev JBGradedUnitOtherComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; PLift (HasInitial C) × ℕ
noncomputable abbrev JBGradedUnitOtherComponentProperty (x : JBGradedUnitOtherComponent) : Prop := by
  rcases x with ⟨C,c,m,⟨h⟩,i⟩
  exact let e := IsInitial.uniqueUpToIso (isInitialTensorUnitApply (C := C) (i+1) (Nat.succ_ne_zero i)) initialIsInitial; e.hom ≫ e.inv = 𝟙 _
/-- an object and two distinct natural degrees in a category with an initial object -/
abbrev JBGradedSingleOtherComponent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ _X : C, Σ i : ℕ, Σ j : ℕ, PLift (HasInitial C) × PLift (i ≠ j)
noncomputable abbrev JBGradedSingleOtherComponentProperty (x : JBGradedSingleOtherComponent) : Prop := by
  rcases x with ⟨C,c,X,i,j,⟨h⟩,⟨w⟩⟩
  exact let e := IsInitial.uniqueUpToIso (isInitialSingleObjApply j X i w) initialIsInitial; e.hom ≫ e.inv = 𝟙 _
end JBGradedTensorUnitComponentsModels
section JBGradedTensorComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory
/-- two graded objects with a tensor product and a pair of automorphisms -/
abbrev JBGradedTensorAutomorphism : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : GradedObject ℕ C, Σ Y : GradedObject ℕ C, Σ z : PLift (HasTensor X Y), letI := z.down; (X ≅ X) × (Y ≅ Y)
noncomputable abbrev JBGradedTensorAutomorphismProperty (x : JBGradedTensorAutomorphism) : Prop := by
  rcases x with ⟨C,c,m,X,Y,⟨z⟩,e,g⟩
  exact let e := GradedObject.Monoidal.tensorIso e g; e.hom ≫ e.inv = 𝟙 _
/-- a family of maps from the tensor summands in a fixed degree and a marked summand -/
abbrev JBGradedTensorSummandDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : GradedObject ℕ C, Σ Y : GradedObject ℕ C, Σ z : PLift (HasTensor X Y), letI := z.down; Σ A : C, Σ i : ℕ, Σ j : ℕ, (∀ a b : ℕ, a + b = i+j → (X a ⊗ Y b ⟶ A))
noncomputable abbrev JBGradedTensorSummandDescentProperty (x : JBGradedTensorSummandDescent) : Prop := by
  rcases x with ⟨C,c,m,X,Y,⟨z⟩,A,i,j,f⟩
  exact ιTensorObj X Y i j (i+j) rfl ≫ tensorObjDesc (X₁ := X) (X₂ := Y) f = f i j rfl
end JBGradedTensorComparisonsModels
section JBGradedCoproductDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject
/-- a graded object with coproducts along the fibers of a degree map and a chosen target degree -/
abbrev JBGradedCofanDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : GradedObject ℕ C, Σ f : ℕ → ℕ, Σ h : PLift (X.HasMap f), letI := h.down; ℕ
noncomputable abbrev JBGradedCofanDescentProperty (x : JBGradedCofanDescent) : Prop := by
  rcases x with ⟨C,c,X,f,⟨h⟩,j⟩
  exact (X.isColimitCofanMapObj f j).desc (X.cofanMapObj f j) = 𝟙 _
/-- a graded object with fiber coproducts and a marked degree -/
abbrev JBGradedCofanConstructor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : GradedObject ℕ C, Σ f : ℕ → ℕ, Σ h : PLift (X.HasMap f), letI := h.down; ℕ
noncomputable abbrev JBGradedCofanConstructorProperty (x : JBGradedCofanConstructor) : Prop := by
  rcases x with ⟨C,c,X,f,⟨h⟩,j⟩
  exact (X.isColimitCofanMapObj f j).desc (CofanMapObjFun.mk X f j (X.mapObj f j) (fun i hi => X.ιMapObj f i j hi)) = 𝟙 _
end JBGradedCoproductDescentsModels
section JBComposedDegreeCoproductsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject
/-- a graded object with fiber coproducts along two successive degree maps and a chosen final degree -/
abbrev JBGradedCompositeCofan : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : GradedObject ℕ C, Σ f : ℕ → ℕ, Σ h : PLift (X.HasMap f), letI := h.down; Σ g : ℕ → ℕ, PLift ((X.mapObj f).HasMap g) × ℕ
noncomputable abbrev JBGradedCompositeCofanProperty (x : JBGradedCompositeCofan) : Prop := by
  rcases x with ⟨C,c,X,f,⟨h⟩,g,⟨w⟩,k⟩
  exact let t := fun j (_ : g j = k) => X.cofanMapObj f j; let u := (X.mapObj f).cofanMapObj g k; let l := X.isColimitCofanMapObjComp f g (g ∘ f) (fun _ => rfl) k t (fun j _ => X.isColimitCofanMapObj f j) u ((X.mapObj f).isColimitCofanMapObj g k); l.desc (X.cofanMapObjComp f g (g ∘ f) (fun _ => rfl) k t u) = 𝟙 _
end JBComposedDegreeCoproductsModels
section JBGradedFunctorComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject
/-- an isomorphism of graded objects in a category with coproducts -/
abbrev JBGradedTotalIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ X : GradedObject ℕ C, Σ Y : GradedObject ℕ C, PLift (HasCoproducts.{0} C) × (X ≅ Y)
noncomputable abbrev JBGradedTotalIsoProperty (x : JBGradedTotalIso) : Prop := by
  rcases x with ⟨C,c,X,Y,⟨h⟩,f⟩
  exact let e := (GradedObject.total ℕ C).mapIso f; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of trifunctors and three natural gradings -/
abbrev JBGradedTripleIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C ⥤ C ⥤ C, Σ G : C ⥤ C ⥤ C ⥤ C, (F ≅ G)
noncomputable abbrev JBGradedTripleIsoProperty (x : JBGradedTripleIso) : Prop := by
  rcases x with ⟨C,c,F,G,f⟩
  exact let e := mapTrifunctorMapIso f ℕ ℕ ℕ; e.hom ≫ e.inv = 𝟙 _
/-- a bifunctor and two graded automorphisms with coproducts along a degree map -/
abbrev JBGradedBifunctorIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ F : C ⥤ C ⥤ C, Σ X : GradedObject ℕ C, Σ Y : GradedObject ℕ C, Σ p : ℕ × ℕ → ℕ, PLift (HasMap (((mapBifunctor F ℕ ℕ).obj X).obj Y) p) × (X ≅ X) × (Y ≅ Y)
noncomputable abbrev JBGradedBifunctorIsoProperty (x : JBGradedBifunctorIso) : Prop := by
  rcases x with ⟨C,c,F,X,Y,p,⟨h⟩,f,g⟩
  exact let e := mapBifunctorMapMapIso F p f g; e.hom ≫ e.inv = 𝟙 _
end JBGradedFunctorComparisonsModels
section JBLeftSingleGradedComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject
/-- a bifunctor with a left unit and a marked graded component -/
abbrev JBLeftGradedSingleIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : PLift (HasInitial C), letI := h.down; Σ F : C ⥤ C ⥤ C, Σ X : C, Σ _Y : GradedObject ℕ C, (F.obj X ≅ 𝟭 C) × ℕ
noncomputable abbrev JBLeftGradedSingleIsoProperty (x : JBLeftGradedSingleIso) : Prop := by
  rcases x with ⟨C,c,⟨h⟩,F,X,Y,e,j⟩
  exact let e := mapBifunctorObjSingle₀ObjIso F X e Y ((0 : ℕ), j) rfl; e.hom ≫ e.inv = 𝟙 _
/-- a bifunctor preserving initial objects in its left argument and a marked positive degree and companion degree -/
abbrev JBLeftGradedSingleInitial : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : PLift (HasInitial C), letI := h.down; Σ F : C ⥤ C ⥤ C, Σ _X : C, Σ _Y : GradedObject ℕ C, PLift (∀ Z : C, PreservesColimit (Functor.empty.{0} C) (F.flip.obj Z)) × ℕ × ℕ
noncomputable abbrev JBLeftGradedSingleInitialProperty (x : JBLeftGradedSingleInitial) : Prop := by
  rcases x with ⟨C,c,⟨h⟩,F,X,Y,⟨w⟩,i,j⟩
  exact let e := IsInitial.uniqueUpToIso (mapBifunctorObjSingle₀ObjIsInitial F X Y (i+1,j) (Nat.succ_ne_zero i)) initialIsInitial; e.hom ≫ e.inv = 𝟙 _
end JBLeftSingleGradedComparisonsModels
section JBRightSingleGradedComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject
/-- a bifunctor with a right unit and a marked graded component -/
abbrev JBRightGradedSingleIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : PLift (HasInitial C), letI := h.down; Σ F : C ⥤ C ⥤ C, Σ X : C, Σ _Y : GradedObject ℕ C, (F.flip.obj X ≅ 𝟭 C) × ℕ
noncomputable abbrev JBRightGradedSingleIsoProperty (x : JBRightGradedSingleIso) : Prop := by
  rcases x with ⟨C,c,⟨h⟩,F,X,Y,e,j⟩
  exact let e := mapBifunctorObjObjSingle₀Iso F X e Y (j, (0 : ℕ)) rfl; e.hom ≫ e.inv = 𝟙 _
/-- a bifunctor preserving initial objects in its right argument and a marked positive degree and companion degree -/
abbrev JBRightGradedSingleInitial : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ h : PLift (HasInitial C), letI := h.down; Σ F : C ⥤ C ⥤ C, Σ _X : C, Σ _Y : GradedObject ℕ C, PLift (∀ Z : C, PreservesColimit (Functor.empty.{0} C) (F.obj Z)) × ℕ × ℕ
noncomputable abbrev JBRightGradedSingleInitialProperty (x : JBRightGradedSingleInitial) : Prop := by
  rcases x with ⟨C,c,⟨h⟩,F,X,Y,⟨w⟩,i,j⟩
  exact let e := IsInitial.uniqueUpToIso (mapBifunctorObjObjSingle₀IsInitial F X Y (j,i+1) (Nat.succ_ne_zero i)) initialIsInitial; e.hom ≫ e.inv = 𝟙 _
end JBRightSingleGradedComparisonsModels
section JBLeftTripleTensorDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory
/-- a family of maps from the left associated triple tensor summands of one degree with a marked triple and the required coproduct preservation -/
abbrev JBLeftGradedTripleDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : GradedObject ℕ C, Σ Y : GradedObject ℕ C, Σ Z : GradedObject ℕ C, Σ h : PLift (HasTensor X Y), letI := h.down; Σ l : PLift (HasTensor (tensorObj X Y) Z), letI := l.down; Σ m' : PLift (HasGoodTensor₁₂Tensor X Y Z), letI := m'.down; Σ A : C, Σ i : ℕ, Σ j : ℕ, Σ k : ℕ, (∀ a b d : ℕ, a+b+d = i+j+k → (((X a ⊗ Y b) ⊗ Z d) ⟶ A))
noncomputable abbrev JBLeftGradedTripleDescentProperty (x : JBLeftGradedTripleDescent) : Prop := by
  rcases x with ⟨C,c,m,X,Y,Z,⟨h⟩,⟨l⟩,⟨m'⟩,A,i,j,k,f⟩
  exact ιMapBifunctor₁₂BifunctorMapObj (curriedTensor C) (curriedTensor C) ρ₁₂ X Y Z i j k (i+j+k) rfl ≫ mapBifunctor₁₂BifunctorDesc (F₁₂ := curriedTensor C) (G := curriedTensor C) (ρ₁₂ := ρ₁₂) (X₁ := X) (X₂ := Y) (X₃ := Z) (j := i+j+k) f = f i j k rfl
end JBLeftTripleTensorDescentsModels
section JBRightTripleTensorDescentsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory
/-- a family of maps from the right associated triple tensor summands of one degree with a marked triple and the required coproduct preservation -/
abbrev JBRightGradedTripleDescent : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : GradedObject ℕ C, Σ Y : GradedObject ℕ C, Σ Z : GradedObject ℕ C, Σ h : PLift (HasTensor Y Z), letI := h.down; Σ l : PLift (HasTensor X (tensorObj Y Z)), letI := l.down; Σ m' : PLift (HasGoodTensorTensor₂₃ X Y Z), letI := m'.down; Σ A : C, Σ i : ℕ, Σ j : ℕ, Σ k : ℕ, (∀ a b d : ℕ, a+b+d = i+j+k → ((X a ⊗ (Y b ⊗ Z d)) ⟶ A))
noncomputable abbrev JBRightGradedTripleDescentProperty (x : JBRightGradedTripleDescent) : Prop := by
  rcases x with ⟨C,c,m,X,Y,Z,⟨h⟩,⟨l⟩,⟨m'⟩,A,i,j,k,f⟩
  exact ιMapBifunctorBifunctor₂₃MapObj (curriedTensor C) (curriedTensor C) ρ₂₃ X Y Z i j k (i+j+k) rfl ≫ mapBifunctorBifunctor₂₃Desc (F := curriedTensor C) (G₂₃ := curriedTensor C) (ρ₂₃ := ρ₂₃) (X₁ := X) (X₂ := Y) (X₃ := Z) (j := i+j+k) f = f i j k rfl
end JBRightTripleTensorDescentsModels
section JBGradedTriangleDegreesModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory
/-- three degrees in an additive monoid -/
abbrev JBGradedTriangleDegrees : Type _ := Σ I : Type, Σ a : AddMonoid I, letI := a; I × I × I
noncomputable abbrev JBGradedTriangleDegreesProperty (x : JBGradedTriangleDegrees) : Prop := by
  rcases x with ⟨I,a,i,j,k⟩
  exact let t := triangleIndexData I; i + t.p₂₃ (j,k) = t.p₁₂ (i,j) + k
end JBGradedTriangleDegreesModels
section JBTensorSummandExtensionalityModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.GradedObject CategoryTheory.GradedObject.Monoidal CategoryTheory.MonoidalCategory
/-- two maps agreeing on each left tensored triple summand with the required preservation of coproducts -/
abbrev JBLeftTensorSummandExt : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : GradedObject ℕ C, Σ Y : GradedObject ℕ C, Σ Z : GradedObject ℕ C, Σ h : PLift (HasTensor Y Z), letI := h.down; Σ l : PLift (HasTensor X (tensorObj Y Z)), letI := l.down; Σ m' : PLift (HasGoodTensorTensor₂₃ X Y Z), letI := m'.down; Σ W : C, Σ j : ℕ, Σ A : C, Σ f : W ⊗ tensorObj X (tensorObj Y Z) j ⟶ A, Σ g : W ⊗ tensorObj X (tensorObj Y Z) j ⟶ A, PLift (HasLeftTensor₃ObjExt W X Y Z j) × PLift (∀ i k l : ℕ, ∀ e : i+k+l = j, (W ◁ ιTensorObj₃ X Y Z i k l j e) ≫ f = (W ◁ ιTensorObj₃ X Y Z i k l j e) ≫ g)
noncomputable abbrev JBLeftTensorSummandExtProperty (x : JBLeftTensorSummandExt) : Prop := by
  rcases x with ⟨C,c,m,X,Y,Z,⟨h⟩,⟨l⟩,⟨m'⟩,W,j,A,f,g,⟨r⟩,⟨w⟩⟩
  exact f = g
end JBTensorSummandExtensionalityModels
section JBTriangleRotationComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
/-- a triangle in a preadditive category with additive integer shifts -/
abbrev JBTriRotationComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Triangle C
noncomputable abbrev JBTriRotationComparison0Property (x : JBTriRotationComparison0) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,T⟩
  exact let e := (rotateRotateRotateIso C).app T; e.hom ≫ e.inv = 𝟙 _
/-- a triangle in a preadditive category with additive integer shifts -/
abbrev JBTriRotationComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Triangle C
noncomputable abbrev JBTriRotationComparison1Property (x : JBTriRotationComparison1) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,T⟩
  exact let e := (invRotateInvRotateInvRotateIso C).app T; e.inv ≫ e.hom = 𝟙 _
/-- a triangle in a preadditive category with additive integer shifts -/
abbrev JBTriRotationComparison2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Triangle C
noncomputable abbrev JBTriRotationComparison2Property (x : JBTriRotationComparison2) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,T⟩
  exact let e := (invRotateIsoRotateRotateShiftFunctorNegOne C).app T; e.hom ≫ e.inv = 𝟙 _
end JBTriangleRotationComparisonsModels
section JBAdjacentTruncationComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- a t-structure with an integer cutoff -/
abbrev JBAdjacentTriangleComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; TStructure C × ℤ
noncomputable abbrev JBAdjacentTriangleComparison0Property (x : JBAdjacentTriangleComparison0) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,t,n⟩
  exact let e := t.triangleLEGEIsoTriangleLTGE n (n+1) rfl; e.hom ≫ e.inv = 𝟙 _
/-- a t-structure with an integer cutoff -/
abbrev JBAdjacentTriangleComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; TStructure C × ℤ
noncomputable abbrev JBAdjacentTriangleComparison1Property (x : JBAdjacentTriangleComparison1) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,t,n⟩
  exact let e := t.triangleLEGTIsoTriangleLEGE n (n+1) rfl; e.inv ≫ e.hom = 𝟙 _
/-- a t-structure with two integer cutoffs -/
abbrev JBAdjacentTriangleComparison2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; TStructure C × ℤ × ℤ
noncomputable abbrev JBAdjacentTriangleComparison2Property (x : JBAdjacentTriangleComparison2) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,t,l,n⟩
  exact let e := t.truncGELEIsoTruncGELT l n (n+1) rfl; e.hom ≫ e.inv = 𝟙 _
end JBAdjacentTruncationComparisonsModels
section JBCommutingTruncationComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- a triangulated category with a t-structure and two cutoff indices -/
abbrev JBTriangleTruncationOrder : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; PLift (IsTriangulated C) × TStructure C × ℤ × ℤ
noncomputable abbrev JBTriangleTruncationOrderProperty (x : JBTriangleTruncationOrder) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,l,n⟩
  exact let e := t.truncGELEIsoLEGE l n; e.hom ≫ e.inv = 𝟙 _
end JBCommutingTruncationComparisonsModels
section JBExtendedTruncationReductionsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- a t-structure in a triangulated category with two extended integer cutoffs -/
abbrev JBExtendedTruncReductionGELT : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; PLift (IsTriangulated C) × TStructure C × EInt × EInt
noncomputable abbrev JBExtendedTruncReductionGELTProperty (x : JBExtendedTruncReductionGELT) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,l,n⟩
  exact let e := asIso (t.eTruncLTGELTSelfToGELT l n); e.hom ≫ e.inv = 𝟙 _
/-- a t-structure in a triangulated category with two extended integer cutoffs -/
abbrev JBExtendedTruncReductionLTGE : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; PLift (IsTriangulated C) × TStructure C × EInt × EInt
noncomputable abbrev JBExtendedTruncReductionLTGEProperty (x : JBExtendedTruncReductionLTGE) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,l,n⟩
  exact let e := asIso (t.eTruncLTGELTSelfToLTGE l n); e.inv ≫ e.hom = 𝟙 _
end JBExtendedTruncationReductionsModels
section JBSpectralTriangleComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- an isomorphism in a triangulated category equipped with a t-structure -/
abbrev JBSpectralTriangleFunctor : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ X : C, Σ Y : C, PLift (IsTriangulated C) × TStructure C × (X ≅ Y)
noncomputable abbrev JBSpectralTriangleFunctorProperty (x : JBSpectralTriangleFunctor) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,X,Y,⟨r⟩,t,f⟩
  exact let e := t.spectralObjectFunctor.mapIso f; e.hom ≫ e.inv = 𝟙 _
/-- an object with three ordered extended integer cutoffs in a triangulated category with a t-structure -/
abbrev JBSpectralTriangleInterval : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ i : EInt, Σ j : EInt, Σ k : EInt, PLift (IsTriangulated C) × TStructure C × C × PLift (i ≤ j) × PLift (j ≤ k)
noncomputable abbrev JBSpectralTriangleIntervalProperty (x : JBSpectralTriangleInterval) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,i,j,k,⟨r⟩,t,X,⟨h⟩,⟨w⟩⟩
  exact let e := t.triangleω₁δObjIso i j k h w X; e.hom ≫ e.inv = 𝟙 _
end JBSpectralTriangleComparisonsModels
section JBInducedTruncationOrthogonalityModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- an arrow from degrees at most zero to degrees at least one for the induced t-structure -/
abbrev JBInducedOrthogonal0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ r : PLift (IsTriangulated C), letI := r.down; Σ t : TStructure C, Σ P : ObjectProperty C, Σ q : PLift P.IsTriangulated, letI := q.down; Σ h : PLift (P.HasInducedTStructure t), letI := h.down; Σ X : P.FullSubcategory, Σ Y : P.FullSubcategory, (X ⟶ Y) × PLift ((P.tStructure t).le 0 X) × PLift ((P.tStructure t).ge 1 Y)
noncomputable abbrev JBInducedOrthogonal0Property (x : JBInducedOrthogonal0) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,P,⟨q⟩,⟨h⟩,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact f = 0
/-- an arrow from degrees at most zero to degrees at least one for the bounded below t-structure -/
abbrev JBInducedOrthogonal1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ r : PLift (IsTriangulated C), letI := r.down; Σ t : TStructure C, Σ X : t.plus.FullSubcategory, Σ Y : t.plus.FullSubcategory, (X ⟶ Y) × PLift ((t.onPlus).le 0 X) × PLift ((t.onPlus).ge 1 Y)
noncomputable abbrev JBInducedOrthogonal1Property (x : JBInducedOrthogonal1) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact f = 0
/-- an arrow from degrees at most zero to degrees at least one for the bounded above t-structure -/
abbrev JBInducedOrthogonal2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ r : PLift (IsTriangulated C), letI := r.down; Σ t : TStructure C, Σ X : t.minus.FullSubcategory, Σ Y : t.minus.FullSubcategory, (X ⟶ Y) × PLift ((t.onMinus).le 0 X) × PLift ((t.onMinus).ge 1 Y)
noncomputable abbrev JBInducedOrthogonal2Property (x : JBInducedOrthogonal2) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact f = 0
/-- an arrow from degrees at most zero to degrees at least one for the bounded t-structure -/
abbrev JBInducedOrthogonal3 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ r : PLift (IsTriangulated C), letI := r.down; Σ t : TStructure C, Σ X : t.bounded.FullSubcategory, Σ Y : t.bounded.FullSubcategory, (X ⟶ Y) × PLift ((t.onBounded).le 0 X) × PLift ((t.onBounded).ge 1 Y)
noncomputable abbrev JBInducedOrthogonal3Property (x : JBInducedOrthogonal3) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,⟨r⟩,t,X,Y,f,⟨x⟩,⟨y⟩⟩
  exact f = 0
end JBInducedTruncationOrthogonalityModels
section JBOppositeTriangleRotationsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated Opposite
/-- a triangle in the opposite of a pretriangulated category -/
abbrev JBOppositeTriangleRotation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Triangle Cᵒᵖ
noncomputable abbrev JBOppositeTriangleRotationProperty (x : JBOppositeTriangleRotation) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,T⟩
  exact let e := Pretriangulated.Opposite.rotateTriangleOpEquivalenceInverseObjRotateUnopIso T; e.hom ≫ e.inv = 𝟙 _
/-- a shift compatible endofunctor on a pretriangulated category -/
abbrev JBOppositeFunctorTriangle : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ F : C ⥤ C, F.CommShift ℤ
noncomputable abbrev JBOppositeFunctorTriangleProperty (x : JBOppositeFunctorTriangle) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,F,h⟩
  exact let e := F.opMapTriangleCompTriangleOpEquivalenceInverse; e.hom ≫ e.inv = 𝟙 _
end JBOppositeTriangleRotationsModels
section JBReindexedSpectralObjectsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- a spectral object with an endofunctor of its index category and two composable arrows -/
abbrev JBReindexedSpectralTriangle : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ I : Type, Σ v : SmallCategory I, letI := v; SpectralObject C I × (I ⥤ I) × ComposableArrows I 2
noncomputable abbrev JBReindexedSpectralTriangleProperty (x : JBReindexedSpectralTriangle) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,I,v,X,F,D⟩
  exact let Y := X.precomp F; Y.ω₂.obj D ∈ distTriang C
end JBReindexedSpectralObjectsModels
section JBDistinguishedWeakKernelLiftsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- a distinguished triangle and a kernel fork of its second arrow -/
abbrev JBDistinguishedWeakLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ T : Triangle C, PLift (T ∈ distTriang C) × KernelFork T.mor₂
noncomputable abbrev JBDistinguishedWeakLiftProperty (x : JBDistinguishedWeakLift) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,T,⟨h⟩,s⟩
  exact (isWeakLimitKernelForkOfDistTriangle T h).lift s ≫ T.mor₁ = s.ι
end JBDistinguishedWeakKernelLiftsModels
section JBSixTermHomologySequencesModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- a homological functor with a shift sequence and a distinguished triangle with a starting index -/
abbrev JBSixTermTriangleHomology : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ A : Type, Σ v : SmallCategory A, letI := v; Σ e : Abelian A, letI := e; Σ F : C ⥤ A, Σ T : Triangle C, PLift F.IsHomological × F.ShiftSequence ℤ × PLift (T ∈ distTriang C) × ℤ
noncomputable abbrev JBSixTermTriangleHomologyProperty (x : JBSixTermTriangleHomology) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,A,v,e,F,T,⟨r⟩,s,⟨h⟩,n⟩
  exact (F.homologySequenceComposableArrows₅ T n (n+1) rfl).Exact
end JBSixTermHomologySequencesModels
section JBOctahedralTriangleTransportModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
/-- a triangulated endofunctor on a pretriangulated category -/
abbrev JBMappedOctahedra : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; Σ F : C ⥤ C, Σ u' : F.CommShift ℤ, letI := u'; PLift F.IsTriangulated
noncomputable abbrev JBMappedOctahedraProperty (x : JBMappedOctahedra) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,F,u',⟨t'⟩⟩
  exact ∀ (X Y Z A B D : C) (f : X ⟶ Y) (g : Y ⟶ Z) (j : X ⟶ Z) (w : f ≫ g = j) (v : Y ⟶ A) (s : A ⟶ X⟦(1 : ℤ)⟧) (h : Triangle.mk f v s ∈ distTriang C) (b : Z ⟶ B) (t : B ⟶ Y⟦(1 : ℤ)⟧) (k : Triangle.mk g b t ∈ distTriang C) (e : Z ⟶ D) (l : D ⟶ X⟦(1 : ℤ)⟧) (r : Triangle.mk j e l ∈ distTriang C) (H : Octahedron w h k r), (H.map F).triangle ∈ distTriang C
/-- a pretriangulated category with a chosen object -/
abbrev JBRebuiltOctahedra : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ a : Preadditive C, letI := a; Σ u : HasShift C ℤ, letI := u; Σ d : PLift (∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive), letI := d.down; Σ z : PLift (HasZeroObject C), letI := z.down; Σ p : Pretriangulated C, letI := p; C
noncomputable abbrev JBRebuiltOctahedraProperty (x : JBRebuiltOctahedra) : Prop := by
  rcases x with ⟨C,c,a,u,⟨d⟩,⟨z⟩,p,X⟩
  exact ∀ (Y Z A B D : C) (f : X ⟶ Y) (g : Y ⟶ Z) (j : X ⟶ Z) (w : f ≫ g = j) (v : Y ⟶ A) (s : A ⟶ X⟦(1 : ℤ)⟧) (h : Triangle.mk f v s ∈ distTriang C) (b : Z ⟶ B) (t : B ⟶ Y⟦(1 : ℤ)⟧) (k : Triangle.mk g b t ∈ distTriang C) (e : Z ⟶ D) (l : D ⟶ X⟦(1 : ℤ)⟧) (r : Triangle.mk j e l ∈ distTriang C) (H : Octahedron w h k r), (Octahedron.ofIso f g j w h k r f g j w (Iso.refl X) (Iso.refl Y) (Iso.refl Z) (by simp) (by simp) v s h b t k e l r H).triangle ∈ distTriang C
end JBOctahedralTriangleTransportModels
section JBRigidDualComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- an isomorphism in a left rigid category -/
abbrev JBLeftRigidDualComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : C, Σ Y : C, LeftRigidCategory C × (X ≅ Y)
noncomputable abbrev JBLeftRigidDualComparisonProperty (x : JBLeftRigidDualComparison) : Prop := by
  rcases x with ⟨C,c,m,X,Y,h,f⟩
  exact let e := (leftDualFunctor C).mapIso f; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism in a right rigid category -/
abbrev JBRightRigidDualComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : C, Σ Y : C, RightRigidCategory C × (X ≅ Y)
noncomputable abbrev JBRightRigidDualComparisonProperty (x : JBRightRigidDualComparison) : Prop := by
  rcases x with ⟨C,c,m,X,Y,h,f⟩
  exact let e := (rightDualFunctor C).mapIso f; e.inv ≫ e.hom = 𝟙 _
end JBRigidDualComparisonsModels
section JBExactPairingComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- two exact pairings exhibiting left duals of one object -/
abbrev JBLeftExactPairingComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : C, Σ Y : C, Σ Z : C, ExactPairing X Z × ExactPairing Y Z
noncomputable abbrev JBLeftExactPairingComparisonProperty (x : JBLeftExactPairingComparison) : Prop := by
  rcases x with ⟨C,c,m,X,Y,Z,h,t⟩
  exact let e := leftDualIso h t; e.hom ≫ e.inv = 𝟙 _
/-- two exact pairings exhibiting right duals of one object -/
abbrev JBRightExactPairingComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : C, Σ Y : C, Σ Z : C, ExactPairing X Y × ExactPairing X Z
noncomputable abbrev JBRightExactPairingComparisonProperty (x : JBRightExactPairingComparison) : Prop := by
  rcases x with ⟨C,c,m,X,Y,Z,h,t⟩
  exact let e := rightDualIso h t; e.inv ≫ e.hom = 𝟙 _
end JBExactPairingComparisonsModels
section JBCartesianInitialComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- an initial object and another object in a braided cartesian closed category -/
abbrev JBCartesianInitialComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Σ r : MonoidalClosed C, letI := r; Σ I : C, IsInitial I × C
noncomputable abbrev JBCartesianInitialComparison0Property (x : JBCartesianInitialComparison0) : Prop := by
  rcases x with ⟨C,c,m,h,r,I,t,X⟩
  exact let e := mulZero (A := X) t; e.hom ≫ e.inv = 𝟙 _
/-- an initial object and another object in a braided cartesian closed category -/
abbrev JBCartesianInitialComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Σ r : MonoidalClosed C, letI := r; Σ I : C, IsInitial I × C
noncomputable abbrev JBCartesianInitialComparison1Property (x : JBCartesianInitialComparison1) : Prop := by
  rcases x with ⟨C,c,m,h,r,I,t,X⟩
  exact let e := powZero (B := X) t; e.hom ≫ e.inv = 𝟙 _
end JBCartesianInitialComparisonsModels
section JBCartesianYonedaTransportModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- an isomorphism of internal rings in a braided cartesian category -/
abbrev JBCartesianYonedaIso0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Σ X : RingObjCat C, Σ Y : RingObjCat C, (X ≅ Y)
noncomputable abbrev JBCartesianYonedaIso0Property (x : JBCartesianYonedaIso0) : Prop := by
  rcases x with ⟨C,c,m,h,X,Y,f⟩
  exact let e := yonedaRing.mapIso f; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of internal commutative groups in a braided cartesian category -/
abbrev JBCartesianYonedaIso1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Σ X : CommGrp C, Σ Y : CommGrp C, (X ≅ Y)
noncomputable abbrev JBCartesianYonedaIso1Property (x : JBCartesianYonedaIso1) : Prop := by
  rcases x with ⟨C,c,m,h,X,Y,f⟩
  exact let e := yonedaCommGrpGrp.mapIso f; e.hom ≫ e.inv = 𝟙 _
end JBCartesianYonedaTransportModels
section JBInternalGroupEquivalencesModels
open CategoryTheory CategoryTheory.Limits
/-- a group -/
abbrev JBInternalTypeGroupComparison0 : Type _ := GrpCat.{0}
noncomputable abbrev JBInternalTypeGroupComparison0Property (x : JBInternalTypeGroupComparison0) : Prop := by
  let G := x
  exact let e := grpTypeEquivalenceGrp.counitIso.app G; e.hom ≫ e.inv = 𝟙 _
/-- a commutative group -/
abbrev JBInternalTypeGroupComparison1 : Type _ := CommGrpCat.{0}
noncomputable abbrev JBInternalTypeGroupComparison1Property (x : JBInternalTypeGroupComparison1) : Prop := by
  let G := x
  exact let e := commGrpTypeEquivalenceCommGrp.counitIso.app G; e.inv ≫ e.hom = 𝟙 _
end JBInternalGroupEquivalencesModels
section JBInternalForgetfulComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an internal monoid in types -/
abbrev JBInternalForgetIso0 : Type _ := Mon (Type 0)
noncomputable abbrev JBInternalForgetIso0Property (x : JBInternalForgetIso0) : Prop := by
  let G := x
  exact let e := monTypeEquivalenceMonForget.app G; e.hom ≫ e.inv = 𝟙 _
/-- an internal commutative monoid in types -/
abbrev JBInternalForgetIso1 : Type _ := CommMon (Type 0)
noncomputable abbrev JBInternalForgetIso1Property (x : JBInternalForgetIso1) : Prop := by
  let G := x
  exact let e := commMonTypeEquivalenceCommMonForget.app G; e.inv ≫ e.hom = 𝟙 _
/-- an internal group in types -/
abbrev JBInternalForgetIso2 : Type _ := Grp (Type 0)
noncomputable abbrev JBInternalForgetIso2Property (x : JBInternalForgetIso2) : Prop := by
  let G := x
  exact let e := grpTypeEquivalenceGrpForget.app G; e.hom ≫ e.inv = 𝟙 _
/-- an internal commutative group in types -/
abbrev JBInternalForgetIso3 : Type _ := CommGrp (Type 0)
noncomputable abbrev JBInternalForgetIso3Property (x : JBInternalForgetIso3) : Prop := by
  let G := x
  exact let e := commGrpTypeEquivalenceCommGrpForgetGrp.app G; e.inv ≫ e.hom = 𝟙 _
end JBInternalForgetfulComparisonsModels
section JBInternalGroupFunctorTransportModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of group objects in types -/
abbrev JBGrpInternalTypesForward : Type _ := Σ X : Grp (Type 0), Σ Y : Grp (Type 0), (X ≅ Y)
noncomputable abbrev JBGrpInternalTypesForwardProperty (x : JBGrpInternalTypesForward) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact let e := GrpTypeEquivalenceGrp.functor.mapIso f; e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of groups -/
abbrev JBGrpInternalTypesInverse : Type _ := Σ X : GrpCat.{0}, Σ Y : GrpCat.{0}, (X ≅ Y)
noncomputable abbrev JBGrpInternalTypesInverseProperty (x : JBGrpInternalTypesInverse) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact let e := GrpTypeEquivalenceGrp.inverse.mapIso f; e.hom ≫ e.inv = 𝟙 _
end JBInternalGroupFunctorTransportModels
section JBInternalMonoidIdentitiesModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of internal monoids -/
abbrev JBMonIdentityComposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : Mon C, Σ Y : Mon C, Mon.Hom X Y
noncomputable abbrev JBMonIdentityCompositeProperty (x : JBMonIdentityComposite) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact Mon.comp (Mon.id X) f = f
/-- a morphism of internal additive monoids -/
abbrev JBAddMonIdentityComposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : AddMon C, Σ Y : AddMon C, AddMon.Hom X Y
noncomputable abbrev JBAddMonIdentityCompositeProperty (x : JBAddMonIdentityComposite) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact AddMon.comp (AddMon.id X) f = f
/-- a morphism of internal comonoids -/
abbrev JBComonIdentityComposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : Comon C, Σ Y : Comon C, Comon.Hom X Y
noncomputable abbrev JBComonIdentityCompositeProperty (x : JBComonIdentityComposite) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact Comon.comp (Comon.id X) f = f
end JBInternalMonoidIdentitiesModels
section JBInternalAlgebraIsoLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- an isomorphism of internal monoids -/
abbrev JBMonLiftForgetComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : Mon C, Σ Y : Mon C, (X ≅ Y)
noncomputable abbrev JBMonLiftForgetComparisonProperty (x : JBMonLiftForgetComparison) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact let e := Mon.mkIso (M := X) (N := Y) ((Mon.forget C).mapIso f); e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of internal additive monoids -/
abbrev JBAddMonLiftForgetComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : AddMon C, Σ Y : AddMon C, (X ≅ Y)
noncomputable abbrev JBAddMonLiftForgetComparisonProperty (x : JBAddMonLiftForgetComparison) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact let e := AddMon.mkIso (M := X) (N := Y) ((AddMon.forget C).mapIso f); e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of internal commutative monoids -/
abbrev JBCommMonLiftForgetComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Σ X : CommMon C, Σ Y : CommMon C, (X ≅ Y)
noncomputable abbrev JBCommMonLiftForgetComparisonProperty (x : JBCommMonLiftForgetComparison) : Prop := by
  rcases x with ⟨C,c,m,h,X,Y,f⟩
  exact let e := CommMon.mkIso (M := X) (N := Y) ((CommMon.forget₂Mon C ⋙ Mon.forget C).mapIso f) (IsMonHom.one_hom f.hom.hom.hom) (IsMonHom.mul_hom f.hom.hom.hom); e.hom ≫ e.inv = 𝟙 _
end JBInternalAlgebraIsoLiftsModels
section JBInternalMonoidHomLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a structure preserving arrow of internal monoids -/
abbrev JBMonHomLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : C, Σ Y : C, Σ s : MonObj X, letI := s; Σ r : MonObj Y, letI := r; Σ f : X ⟶ Y, PLift (IsMonHom f)
noncomputable abbrev JBMonHomLiftProperty (x : JBMonHomLift) : Prop := by
  rcases x with ⟨C,c,m,X,Y,s,r,f,⟨h⟩⟩
  exact 𝟙 (Mon.mk X) ≫ Mon.ofHom f = Mon.ofHom f
/-- a structure preserving arrow of internal additive monoids -/
abbrev JBAddMonHomLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : C, Σ Y : C, Σ s : AddMonObj X, letI := s; Σ r : AddMonObj Y, letI := r; Σ f : X ⟶ Y, PLift (IsAddMonHom f)
noncomputable abbrev JBAddMonHomLiftProperty (x : JBAddMonHomLift) : Prop := by
  rcases x with ⟨C,c,m,X,Y,s,r,f,⟨h⟩⟩
  exact 𝟙 (AddMon.mk X) ≫ AddMon.ofHom f = AddMon.ofHom f
end JBInternalMonoidHomLiftsModels
section JBInternalGroupHomLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- a structure preserving arrow of internal groups -/
abbrev JBGrpHomLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ X : C, Σ Y : C, Σ s : GrpObj X, letI := s; Σ r : GrpObj Y, letI := r; Σ f : X ⟶ Y, PLift (IsMonHom f)
noncomputable abbrev JBGrpHomLiftProperty (x : JBGrpHomLift) : Prop := by
  rcases x with ⟨C,c,m,X,Y,s,r,f,⟨h⟩⟩
  exact 𝟙 (Grp.mk X) ≫ Grp.ofHom f = Grp.ofHom f
/-- a structure preserving arrow of internal additive groups -/
abbrev JBAddGrpHomLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ X : C, Σ Y : C, Σ s : AddGrpObj X, letI := s; Σ r : AddGrpObj Y, letI := r; Σ f : X ⟶ Y, PLift (IsAddMonHom f)
noncomputable abbrev JBAddGrpHomLiftProperty (x : JBAddGrpHomLift) : Prop := by
  rcases x with ⟨C,c,m,X,Y,s,r,f,⟨h⟩⟩
  exact 𝟙 (AddGrp.mk X) ≫ AddGrp.ofHom f = AddGrp.ofHom f
end JBInternalGroupHomLiftsModels
section JBStructuredArrowReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of internal additive monoids -/
abbrev JBAddMonHomReconstruction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : AddMon C, Σ Y : AddMon C, AddMon.Hom X Y
noncomputable abbrev JBAddMonHomReconstructionProperty (x : JBAddMonHomReconstruction) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact AddMon.Hom.mk' (M := X) (N := Y) f.hom = f
/-- a morphism of internal comonoids -/
abbrev JBComonHomReconstruction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ X : Comon C, Σ Y : Comon C, Comon.Hom X Y
noncomputable abbrev JBComonHomReconstructionProperty (x : JBComonHomReconstruction) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact Comon.Hom.mk' (M := X) (N := Y) f.hom = f
end JBStructuredArrowReconstructionsModels
section JBAdditiveGroupArrowReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- an internal additive group homomorphism -/
abbrev JBAddGrpRecon0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ X : AddGrp C, Σ Y : AddGrp C, (X ⟶ Y)
noncomputable abbrev JBAddGrpRecon0Property (x : JBAddGrpRecon0) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact AddGrp.homMk (A := X) (B := Y) f.hom.hom = f
/-- an internal additive group homomorphism -/
abbrev JBAddGrpRecon1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ X : AddGrp C, Σ Y : AddGrp C, (X ⟶ Y)
noncomputable abbrev JBAddGrpRecon1Property (x : JBAddGrpRecon1) : Prop := by
  rcases x with ⟨C,c,m,X,Y,f⟩
  exact AddGrp.homMk' (A := X) (B := Y) f.hom = f
end JBAdditiveGroupArrowReconstructionsModels
section JBModArrowReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of internal modules -/
abbrev JBModIdentityComposition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : C, Σ s : MonObj A, letI := s; Σ X : Mod C A, Σ Y : Mod C A, Mod.Hom X Y
noncomputable abbrev JBModIdentityCompositionProperty (x : JBModIdentityComposition) : Prop := by
  rcases x with ⟨C,c,m,A,s,X,Y,f⟩
  exact Mod.comp (Mod.id X) f = f
/-- a morphism of internal modules -/
abbrev JBModHomRecon0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : C, Σ s : MonObj A, letI := s; Σ X : Mod C A, Σ Y : Mod C A, Mod.Hom X Y
noncomputable abbrev JBModHomRecon0Property (x : JBModHomRecon0) : Prop := by
  rcases x with ⟨C,c,m,A,s,X,Y,f⟩
  exact Mod.Hom.mk' (M := X) (N := Y) f.hom = f
/-- a morphism of internal modules -/
abbrev JBModHomRecon1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : C, Σ s : MonObj A, letI := s; Σ X : Mod C A, Σ Y : Mod C A, Mod.Hom X Y
noncomputable abbrev JBModHomRecon1Property (x : JBModHomRecon1) : Prop := by
  rcases x with ⟨C,c,m,A,s,X,Y,f⟩
  exact Mod.Hom.mk'' (A := A) f.hom = f
end JBModArrowReconstructionsModels
section JBAddModArrowReconstructionsModels
open CategoryTheory CategoryTheory.Limits
/-- a morphism of internal additive modules -/
abbrev JBAddModIdentityComposition : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : C, Σ s : AddMonObj A, letI := s; Σ X : AddMod C A, Σ Y : AddMod C A, AddMod.Hom X Y
noncomputable abbrev JBAddModIdentityCompositionProperty (x : JBAddModIdentityComposition) : Prop := by
  rcases x with ⟨C,c,m,A,s,X,Y,f⟩
  exact AddMod.comp (AddMod.id X) f = f
/-- a morphism of internal additive modules -/
abbrev JBAddModHomRecon0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : C, Σ s : AddMonObj A, letI := s; Σ X : AddMod C A, Σ Y : AddMod C A, AddMod.Hom X Y
noncomputable abbrev JBAddModHomRecon0Property (x : JBAddModHomRecon0) : Prop := by
  rcases x with ⟨C,c,m,A,s,X,Y,f⟩
  exact AddMod.Hom.mk' (M := X) (N := Y) f.hom = f
/-- a morphism of internal additive modules -/
abbrev JBAddModHomRecon1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : C, Σ s : AddMonObj A, letI := s; Σ X : AddMod C A, Σ Y : AddMod C A, AddMod.Hom X Y
noncomputable abbrev JBAddModHomRecon1Property (x : JBAddModHomRecon1) : Prop := by
  rcases x with ⟨C,c,m,A,s,X,Y,f⟩
  exact AddMod.Hom.mk'' (A := A) f.hom = f
end JBAddModArrowReconstructionsModels
section JBEquivariantHomActionsModels
open CategoryTheory CategoryTheory.Limits
/-- an equivariant morphism and two generalized elements of the acting monoid and the source -/
abbrev JBEquivariantHomAction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ t : CartesianMonoidalCategory C, letI := t; Σ M : C, Σ r : MonObj M, letI := r; Σ X : C, Σ Y : C, Σ Z : C, Σ s : ModObj M X, letI := s; Σ u : ModObj M Y, letI := u; Σ f : X ⟶ Y, PLift (IsModHom M f) × (Z ⟶ M) × (Z ⟶ X)
noncomputable abbrev JBEquivariantHomActionProperty (x : JBEquivariantHomAction) : Prop := by
  rcases x with ⟨C,c,t,M,r,X,Y,Z,s,u,f,⟨h⟩,m,x⟩
  exact let g := IsModHom.mulActionHom (M := M) f Z; g (m • x) = m • g x
/-- an equivariant morphism and two generalized elements of the acting monoid and the source -/
abbrev JBAddEquivariantHomAction : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ t : CartesianMonoidalCategory C, letI := t; Σ M : C, Σ r : AddMonObj M, letI := r; Σ X : C, Σ Y : C, Σ Z : C, Σ s : AddModObj M X, letI := s; Σ u : AddModObj M Y, letI := u; Σ f : X ⟶ Y, PLift (IsAddModHom M f) × (Z ⟶ M) × (Z ⟶ X)
noncomputable abbrev JBAddEquivariantHomActionProperty (x : JBAddEquivariantHomAction) : Prop := by
  rcases x with ⟨C,c,t,M,r,X,Y,Z,s,u,f,⟨h⟩,m,x⟩
  exact let g := IsAddModHom.addActionHom (M := M) f Z; g (m +ᵥ x) = m +ᵥ g x
end JBEquivariantHomActionsModels
section JBCategoryProductConeLiftsModels
open CategoryTheory CategoryTheory.Limits
/-- two small categories -/
abbrev JBSmallCatProductLift : Type _ := Cat.{0,0} × Cat.{0,0}
noncomputable abbrev JBSmallCatProductLiftProperty (x : JBSmallCatProductLift) : Prop := by
  rcases x with ⟨X,Y⟩
  exact (Cat.isLimitProdCone X Y).lift (Cat.prodCone X Y) = 𝟙 _
/-- a terminal small category -/
abbrev JBSmallCatTerminalComparison : Type _ := Σ X : Cat.{0,0}, IsTerminal X
noncomputable abbrev JBSmallCatTerminalComparisonProperty (x : JBSmallCatTerminalComparison) : Prop := by
  rcases x with ⟨X,h⟩
  exact let e := IsTerminal.uniqueUpToIso h Cat.chosenTerminalIsTerminal; e.hom ≫ e.inv = 𝟙 _
end JBCategoryProductConeLiftsModels
section JBDiscreteMonoidalCompositionsModels
open CategoryTheory CategoryTheory.Limits
/-- two composable monoid homomorphisms -/
abbrev JBDiscreteComposition : Type _ := Σ M : Type, Σ m : Monoid M, letI := m; Σ N : Type, Σ n : Monoid N, letI := n; Σ K : Type, Σ k : Monoid K, letI := k; (M →* N) × (N →* K)
noncomputable abbrev JBDiscreteCompositionProperty (x : JBDiscreteComposition) : Prop := by
  rcases x with ⟨M,m,N,n,K,k,f,g⟩
  exact let e := Discrete.monoidalFunctorComp f g; e.hom ≫ e.inv = 𝟙 _
/-- two composable additive monoid homomorphisms -/
abbrev JBDiscreteAddComposition : Type _ := Σ M : Type, Σ m : AddMonoid M, letI := m; Σ N : Type, Σ n : AddMonoid N, letI := n; Σ K : Type, Σ k : AddMonoid K, letI := k; (M →+ N) × (N →+ K)
noncomputable abbrev JBDiscreteAddCompositionProperty (x : JBDiscreteAddComposition) : Prop := by
  rcases x with ⟨M,m,N,n,K,k,f,g⟩
  exact let e := Discrete.addMonoidalFunctorComp f g; e.hom ≫ e.inv = 𝟙 _
end JBDiscreteMonoidalCompositionsModels
section JBMonoidalCenterComparisonsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- three objects of the monoidal center -/
abbrev JBMonoidalCenterComparison0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Center C × Center C × Center C
noncomputable abbrev JBMonoidalCenterComparison0Property (x : JBMonoidalCenterComparison0) : Prop := by
  rcases x with ⟨C,c,m,X,Y,Z⟩
  exact let e := Center.associator X Y Z; e.hom ≫ e.inv = 𝟙 _
/-- an object of the monoidal center -/
abbrev JBMonoidalCenterComparison1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Center C
noncomputable abbrev JBMonoidalCenterComparison1Property (x : JBMonoidalCenterComparison1) : Prop := by
  rcases x with ⟨C,c,m,X⟩
  exact let e := Center.leftUnitor X; e.hom ≫ e.inv = 𝟙 _
/-- an object of the monoidal center -/
abbrev JBMonoidalCenterComparison2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Center C
noncomputable abbrev JBMonoidalCenterComparison2Property (x : JBMonoidalCenterComparison2) : Prop := by
  rcases x with ⟨C,c,m,X⟩
  exact let e := Center.rightUnitor X; e.inv ≫ e.hom = 𝟙 _
end JBMonoidalCenterComparisonsModels
section JBMonoidalCenterIdentitiesModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- two objects of the monoidal center -/
abbrev JBMonoidalCenterIdentity0 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Center C × Center C
noncomputable abbrev JBMonoidalCenterIdentity0Property (x : JBMonoidalCenterIdentity0) : Prop := by
  rcases x with ⟨C,c,m,X,Y⟩
  exact Center.tensorHom (𝟙 X) (𝟙 Y) = 𝟙 (Center.tensorObj X Y)
/-- two objects of the monoidal center -/
abbrev JBMonoidalCenterIdentity1 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Center C × Center C
noncomputable abbrev JBMonoidalCenterIdentity1Property (x : JBMonoidalCenterIdentity1) : Prop := by
  rcases x with ⟨C,c,m,X,Y⟩
  exact Center.whiskerLeft X (𝟙 Y) = 𝟙 (Center.tensorObj X Y)
/-- two objects of the monoidal center -/
abbrev JBMonoidalCenterIdentity2 : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Center C × Center C
noncomputable abbrev JBMonoidalCenterIdentity2Property (x : JBMonoidalCenterIdentity2) : Prop := by
  rcases x with ⟨C,c,m,X,Y⟩
  exact Center.whiskerRight (𝟙 X) Y = 𝟙 (Center.tensorObj X Y)
end JBMonoidalCenterIdentitiesModels
section JBClosedZeroComparisonsModels
open CategoryTheory CategoryTheory.Limits
/-- an object in a cartesian closed category with a zero object -/
abbrev JBClosedCategoryZeroComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : CartesianMonoidalCategory C, letI := m; Σ n : MonoidalClosed C, letI := n; PLift (HasZeroObject C) × C
noncomputable abbrev JBClosedCategoryZeroComparisonProperty (x : JBClosedCategoryZeroComparison) : Prop := by
  rcases x with ⟨C,c,m,n,⟨z⟩,X⟩
  exact let e := (equivPUnit (C := C) : C ≌ Discrete PUnit.{1}).unitIso.app X; e.hom ≫ e.inv = 𝟙 _
end JBClosedZeroComparisonsModels
section JBMonoidOppositeForgetfulModels
open CategoryTheory CategoryTheory.Limits
/-- a monoid object in a monoidal category -/
abbrev JBOppositeMonoidForgetComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Mon C
noncomputable abbrev JBOppositeMonoidForgetComparisonProperty (x : JBOppositeMonoidForgetComparison) : Prop := by
  rcases x with ⟨C,c,m,X⟩
  exact let e := (MonObj.mopEquivCompForgetIso (C := C)).app X; e.hom ≫ e.inv = 𝟙 _
end JBMonoidOppositeForgetfulModels
section JBFreeTensorNormalFormsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.FreeMonoidalCategory
/-- a tensor word on a type of generators -/
abbrev JBFreeTensorWordNormalForm : Type _ := Σ I : Type, FreeMonoidalCategory I
noncomputable abbrev JBFreeTensorWordNormalFormProperty (x : JBFreeTensorWordNormalForm) : Prop := by
  rcases x with ⟨I,X⟩
  exact let e := (fullNormalizeIso I).app X; e.hom ≫ e.inv = 𝟙 _
/-- a formal arrow between tensor words -/
abbrev JBFreeTensorWordInverse : Type _ := Σ I : Type, Σ X : FreeMonoidalCategory I, Σ Y : FreeMonoidalCategory I, FreeMonoidalCategory.Hom X Y
noncomputable abbrev JBFreeTensorWordInverseProperty (x : JBFreeTensorWordInverse) : Prop := by
  rcases x with ⟨I,X,Y,f⟩
  exact homMk f ≫ homMk (inverseAux f) = 𝟙 X
end JBFreeTensorNormalFormsModels
section JBFreeTensorEvaluationsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.FreeMonoidalCategory
/-- a formal arrow between tensor words with values assigned to the generators -/
abbrev JBFreeTensorEvaluation : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ I : Type, Σ X : FreeMonoidalCategory I, Σ Y : FreeMonoidalCategory I, (I → C) × FreeMonoidalCategory.Hom X Y
noncomputable abbrev JBFreeTensorEvaluationProperty (x : JBFreeTensorEvaluation) : Prop := by
  rcases x with ⟨C,c,m,I,X,Y,g,f⟩
  exact projectMapAux g f ≫ projectMapAux g (inverseAux f) = 𝟙 _
/-- an arrow in a free monoidal category and an assignment of values to its generators -/
abbrev JBFreeTensorProjectedMap : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ I : Type, Σ X : FreeMonoidalCategory I, Σ Y : FreeMonoidalCategory I, (I → C) × (X ⟶ Y)
noncomputable abbrev JBFreeTensorProjectedMapProperty (x : JBFreeTensorProjectedMap) : Prop := by
  rcases x with ⟨C,c,m,I,X,Y,g,f⟩
  exact projectMap g X Y f ≫ projectMap g Y X (Groupoid.inv f) = 𝟙 _
end JBFreeTensorEvaluationsModels
section JBEmptyTensorWordEvaluationModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.FreeMonoidalCategory
/-- values assigned to generators in a monoidal category and the default free word, the formal unit -/
abbrev JBFreeUnitWordNormalization : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ I : Type, (I → C)
noncomputable abbrev JBFreeUnitWordNormalizationProperty (x : JBFreeUnitWordNormalization) : Prop := by
  rcases x with ⟨C,c,m,I,g⟩
  exact let e := (project g).mapIso ((fullNormalizeIso I).app (let w := instInhabitedFreeMonoidalCategory.default (C := I); have : w = FreeMonoidalCategory.unit := rfl; w)); e.hom ≫ e.inv = 𝟙 _
end JBEmptyTensorWordEvaluationModels
section JBMonoidConeReconstructionsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a diagram of internal monoids and a limiting cone in the underlying category -/
abbrev JBMonLimitSelfLift : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ J : Type, Σ v : SmallCategory J, letI := v; Σ F : J ⥤ Mon C, Σ t : Cone (F ⋙ Mon.forget C), IsLimit t
noncomputable abbrev JBMonLimitSelfLiftProperty (x : JBMonLimitSelfLift) : Prop := by
  rcases x with ⟨C,c,m,J,v,F,t,h⟩
  exact (Mon.limitConeIsLimit F t h).lift (Mon.limitCone F t h) = 𝟙 _
/-- a diagram of internal monoids with a chosen underlying limit -/
abbrev JBMonLimitForgetIso : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ J : Type, Σ v : SmallCategory J, letI := v; Σ F : J ⥤ Mon C, Σ t : Cone (F ⋙ Mon.forget C), IsLimit t
noncomputable abbrev JBMonLimitForgetIsoProperty (x : JBMonLimitForgetIso) : Prop := by
  rcases x with ⟨C,c,m,J,v,F,t,h⟩
  exact let e := (Mon.limitConeLiftsToLimit F t h).validLift; e.hom ≫ e.inv = 𝟙 _
end JBMonoidConeReconstructionsModels
section JBBimonoidObjectReconstructionsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a bimonoid in a braided monoidal category -/
abbrev JBBimonComonComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Bimon C
noncomputable abbrev JBBimonComonComparisonProperty (x : JBBimonComonComparison) : Prop := by
  rcases x with ⟨C,c,m,h,X⟩
  exact let e := (Bimon.equivMonComon (C := C)).unitIso.app X; e.hom ≫ e.inv = 𝟙 _
/-- a bimonoid structure on an object -/
abbrev JBBimonUnderlyingObject : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Σ X : C, BimonObj X
noncomputable abbrev JBBimonUnderlyingObjectProperty (x : JBBimonUnderlyingObject) : Prop := by
  rcases x with ⟨C,c,m,h,X,r⟩
  exact (Bimon.mk' X).X = Bimon.mk'X X
end JBBimonoidObjectReconstructionsModels
section JBBimoduleIdentityMorphismsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a morphism of bimodules over two internal monoids -/
abbrev JBBimodIdentityComposite : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : Mon C, Σ B : Mon C, Σ X : Bimod A B, Σ Y : Bimod A B, Bimod.Hom X Y
noncomputable abbrev JBBimodIdentityCompositeProperty (x : JBBimodIdentityComposite) : Prop := by
  rcases x with ⟨C,c,m,A,B,X,Y,f⟩
  exact Bimod.comp (Bimod.id' X) f = f
/-- an isomorphism between bimodules over internal monoids -/
abbrev JBBimodUnderlyingComparison : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ A : Mon C, Σ B : Mon C, Σ X : Bimod A B, Σ Y : Bimod A B, (X ≅ Y)
noncomputable abbrev JBBimodUnderlyingComparisonProperty (x : JBBimodUnderlyingComparison) : Prop := by
  rcases x with ⟨C,c,m,A,B,X,Y,f⟩
  exact let e := (Bimod.forget (A := A) (B := B)).mapIso f; e.hom ≫ e.inv = 𝟙 _
end JBBimoduleIdentityMorphismsModels
section JBLaxBraidedReconstructionsModels
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
/-- a lax braided endofunctor -/
abbrev JBBraidedComponentRebuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; LaxBraidedFunctor C C
noncomputable abbrev JBBraidedComponentRebuildProperty (x : JBBraidedComponentRebuild) : Prop := by
  rcases x with ⟨C,c,m,h,F⟩
  exact let e := LaxBraidedFunctor.isoOfComponents (F := F) (G := F) (fun X => Iso.refl (F.obj X)); e.hom ≫ e.inv = 𝟙 _
/-- an isomorphism of lax braided endofunctors -/
abbrev JBBraidedForgetRebuild : Type _ := Σ C : Type, Σ c : SmallCategory C, letI := c; Σ m : MonoidalCategory C, letI := m; Σ h : BraidedCategory C, letI := h; Σ F : LaxBraidedFunctor C C, Σ G : LaxBraidedFunctor C C, (F ≅ G)
noncomputable abbrev JBBraidedForgetRebuildProperty (x : JBBraidedForgetRebuild) : Prop := by
  rcases x with ⟨C,c,m,h,F,G,f⟩
  exact let e := (LaxBraidedFunctor.fullyFaithfulForget (C := C) (D := C)).preimageIso (LaxBraidedFunctor.forget.mapIso f); e.hom ≫ e.inv = 𝟙 _
end JBLaxBraidedReconstructionsModels
/-- Ordered unit transport datum. -/
noncomputable abbrev OrderedGroupUnitDatum (X : Type) [Group X] [LinearOrder X] : Type :=
  (X ≃*o X) × Xˣ
noncomputable abbrev OrderedGroupUnitImage {X : Type} [Group X] [LinearOrder X] (x : OrderedGroupUnitDatum X) : X := (x.1.unitsCongr x.2).val
noncomputable abbrev OrderedGroupUnitDirect {X : Type} [Group X] [LinearOrder X] (x : OrderedGroupUnitDatum X) : X := x.1 x.2.val
/-- Ordered zero extension datum. -/
noncomputable abbrev OrderedZeroTransport (X : Type) [Group X] [LinearOrder X] : Type :=
  (X ≃*o X) × WithZero X
noncomputable abbrev OrderedZeroExtensionOrdered {X : Type} [Group X] [LinearOrder X] (x : OrderedZeroTransport X) : WithZero X := (OrderMonoidIso.withZero x.1) x.2
noncomputable abbrev OrderedZeroExtensionMultiplicative {X : Type} [Group X] [LinearOrder X] (x : OrderedZeroTransport X) : WithZero X := (MulEquiv.withZero x.1.toMulEquiv) x.2
/-- Nonzero value pair. -/
noncomputable abbrev OrderedNonzeroPair (X : Type) [LinearOrderedCommGroupWithZero X] : Type :=
  {x : X // x ≠ 0} × {y : X // y ≠ 0}
/-- Lexicographic value. -/
noncomputable abbrev OrderedLexValue (X : Type) [LinearOrderedCommGroupWithZero X] : Type :=
  WithZero (Lex (Xˣ × Xˣ))
noncomputable abbrev OrderedLexInclusions {X : Type} [LinearOrderedCommGroupWithZero X] (x : OrderedNonzeroPair X) : OrderedLexValue X := LinearOrderedCommGroupWithZero.inl X X x.1.val * LinearOrderedCommGroupWithZero.inr X X x.2.val
noncomputable abbrev OrderedLexValuePair {X : Type} [LinearOrderedCommGroupWithZero X] (x : OrderedNonzeroPair X) : OrderedLexValue X := ↑(toLex (Units.mk0 _ x.1.property, Units.mk0 _ x.2.property))
/-- Unit value with zero adjoined. -/
noncomputable abbrev OrderedUnitAugmentation (X : Type) [LinearOrderedCommGroupWithZero X] : Type :=
  WithZero Xˣ
noncomputable abbrev OrderUnitAugmentationValue {X : Type} [LinearOrderedCommGroupWithZero X] (x : OrderedUnitAugmentation X) : X := OrderMonoidIso.withZeroUnits x
noncomputable abbrev OrderUnitAugmentationDirect {X : Type} [LinearOrderedCommGroupWithZero X] (x : OrderedUnitAugmentation X) : X := WithZero.withZeroUnitsEquiv x
/-- Unit after adjoining zero. -/
noncomputable abbrev OrderedAugmentedUnit (X : Type) [Group X] [LinearOrder X] : Type :=
  (WithZero X)ˣ
noncomputable abbrev OrderAugmentedUnitValue {X : Type} [Group X] [LinearOrder X] (x : OrderedAugmentedUnit X) : X := OrderMonoidIso.unitsWithZero x
noncomputable abbrev OrderAugmentedUnitDirect {X : Type} [Group X] [LinearOrder X] (x : OrderedAugmentedUnit X) : X := WithZero.unitsWithZeroEquiv x
section
open CategoryTheory
/-- A nontrivial linearly ordered commutative group with finite intervals and a marked point. -/
structure AdditiveDiscretePoint where
  X : Type
  [g : AddCommGroup X]
  [o : LinearOrder X]
  [m : IsOrderedAddMonoid X]
  [f : LocallyFiniteOrder X]
  [t : Nontrivial X]
  y : X
/-- Nontrivial locally finite additive group datum. -/
noncomputable abbrev AdditiveOrderCoordinate : Type 1 :=
  AdditiveDiscretePoint
noncomputable abbrev AdditiveIntegerCoordinate (x : AdditiveOrderCoordinate) : ℝ := letI := x.g; letI := x.o; letI := x.m; letI := x.f; (LocallyFiniteOrder.orderAddMonoidHom x.X x.y)
noncomputable abbrev AdditiveIntegerEquiv (x : AdditiveOrderCoordinate) : ℝ := letI := x.g; letI := x.o; letI := x.m; letI := x.f; letI := x.t; (LocallyFiniteOrder.orderAddMonoidEquiv x.X x.y)
/-- A nontrivial linearly ordered commutative group with finite intervals and a marked point. -/
structure MultiplicativeDiscretePoint where
  X : Type
  [g : CommGroup X]
  [o : LinearOrder X]
  [m : IsOrderedMonoid X]
  [f : LocallyFiniteOrder X]
  [t : Nontrivial X]
  y : X
/-- Nontrivial locally finite multiplicative group datum. -/
noncomputable abbrev MultiplicativeOrderCoordinate : Type 1 :=
  MultiplicativeDiscretePoint
noncomputable abbrev MultiplicativeIntegerCoordinate (x : MultiplicativeOrderCoordinate) : ℝ := letI := x.g; letI := x.o; letI := x.m; letI := x.f; (Multiplicative.toAdd (LocallyFiniteOrder.orderMonoidHom x.X x.y) : ℤ)
noncomputable abbrev MultiplicativeIntegerEquiv (x : MultiplicativeOrderCoordinate) : ℝ := letI := x.g; letI := x.o; letI := x.m; letI := x.f; letI := x.t; (Multiplicative.toAdd (LocallyFiniteOrder.orderMonoidEquiv x.X x.y) : ℤ)
end
/-- Real embedding datum. -/
noncomputable abbrev RealOrderedEmbeddingPoint (X : Type) [Field X] [LinearOrder X] [IsStrictOrderedRing X] : Type :=
  (ℝ →+*o X) × ℝ
noncomputable abbrev RealResidueEmbedding {X : Type} [Field X] [LinearOrder X] [IsStrictOrderedRing X] (x : RealOrderedEmbeddingPoint X) : ArchFiniteResidueField X := ArchimedeanClass.FiniteResidueField.ofArchimedean x.1 x.2
noncomputable abbrev RealResidueDirect {X : Type} [Field X] [LinearOrder X] [IsStrictOrderedRing X] (x : RealOrderedEmbeddingPoint X) : ArchFiniteResidueField X := ArchimedeanClass.FiniteResidueField.mk (.mk _ (ArchimedeanClass.mk_map_nonneg_of_archimedean x.1 x.2))
noncomputable abbrev QuotientDoubleCoset {G : Type} [Group G] (x : DoubleCosetClass G) : Set G := DoubleCoset.quotToDoubleCoset x.1 x.2.1 x.2.2
noncomputable abbrev FiberDoubleCoset {G : Type} [Group G] (x : DoubleCosetClass G) : Set G := {g | DoubleCoset.mk x.1 x.2.1 g = x.2.2}
/-- Transfer coset datum. -/
noncomputable abbrev TransferMarkedCoset (G : Type) [Group G] : Type :=
  Σ H : Subgroup G, G × (G ⧸ H)
noncomputable abbrev TransferChosenRepresentative {G : Type} [Group G] (x : TransferMarkedCoset G) : G := ((Subgroup.transferTransversal x.1 x.2.1).2.leftQuotientEquiv x.2.2).val
noncomputable abbrev TransferOrbitRepresentative {G : Type} [Group G] (x : TransferMarkedCoset G) : G := Subgroup.transferFunction x.1 x.2.1 x.2.2
/-- Additive transversal triple. -/
noncomputable abbrev TransversalTriple (G : Type) [AddGroup G] : Type :=
  Σ H : {H : AddSubgroup G // H.FiniteIndex}, (H.1 →+ ℤ) × H.1.LeftTransversal × H.1.LeftTransversal × H.1.LeftTransversal
noncomputable abbrev AdjacentTransversalDifferences {G : Type} [AddGroup G] (x : TransversalTriple G) : ℝ := let _ := x.1.2; let f := x.2.1; let y := x.2.2; let δ := AddSubgroup.leftTransversals.diff f; (δ y.1 y.2.1 + δ y.2.1 y.2.2 : ℤ)
noncomputable abbrev OuterTransversalDifferences {G : Type} [AddGroup G] (x : TransversalTriple G) : ℝ := let _ := x.1.2; let f := x.2.1; let y := x.2.2; let δ := AddSubgroup.leftTransversals.diff f; (δ y.1 y.2.2 : ℤ)
/-- Finite group arrangement. -/
noncomputable abbrev FiniteGroupArrangement (G : Type) [Group G] [Finite G] : Type :=
  Σ n : ℕ, Fin n ↪ G
noncomputable abbrev ArrangementCombination {G : Type} [Group G] [Finite G] (x : FiniteGroupArrangement G) : Set G := by classical exact ↑(Set.powersetCard.mulActionHom_of_embedding G G x.1 x.2).val
noncomputable abbrev ArrangementSupport {G : Type} [Group G] [Finite G] (x : FiniteGroupArrangement G) : Set G := by classical exact ↑(Finset.univ.map x.2)
noncomputable abbrev ArrangementOpposite {G : Type} [Group G] [Finite G] (x : FiniteGroupArrangement G) : Set G := by classical exact (let _ := Fintype.ofFinite G; let z := Set.powersetCard.mulActionHom_of_embedding G G x.1 x.2; ↑(Set.powersetCard.mulActionHom_compl G G (Nat.sub_add_cancel (show x.1 ≤ Fintype.card G from by simpa using Fintype.card_le_of_injective x.2 x.2.injective)) z).val)
noncomputable abbrev ArrangementExcluded {G : Type} [Group G] [Finite G] (x : FiniteGroupArrangement G) : Set G := by classical exact (let _ := Fintype.ofFinite G; let z := Set.powersetCard.mulActionHom_of_embedding G G x.1 x.2; ↑(z.valᶜ))
/-- Marked multiplicative subaction embedding. -/
noncomputable abbrev MulSubactionEmbedding (G : Type) [Group G] : Type 1 :=
  Σ X : Type, Σ _inst : MulAction G X, Σ S : SubMulAction G X, Σ n : ℕ, (Fin n ↪ S) × Fin n
/-- Multiplicative subaction image. -/
noncomputable abbrev MulSubactionValue (G : Type) [Group G] : Type 1 :=
  Σ d : MulSubactionEmbedding G, d.1
noncomputable abbrev MulSubactionLifted {G : Type} [Group G] (x : MulSubactionEmbedding G) : MulSubactionValue G := letI := x.2.1; let S := x.2.2.1; let e := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨x,(Function.Injective.mulActionHom_embedding (f := S.inclusion) (Fin x.2.2.2.1) Subtype.val_injective e) i⟩
noncomputable abbrev MulSubactionDirect {G : Type} [Group G] (x : MulSubactionEmbedding G) : MulSubactionValue G := letI := x.2.1; let S := x.2.2.1; let e := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨x,S.inclusion (e i)⟩
/-- Marked additive subaction embedding. -/
noncomputable abbrev AddSubactionEmbedding (G : Type) [AddGroup G] : Type 1 :=
  Σ X : Type, Σ _inst : AddAction G X, Σ S : SubAddAction G X, Σ n : ℕ, (Fin n ↪ S) × Fin n
/-- Additive subaction image. -/
noncomputable abbrev AddSubactionValue (G : Type) [AddGroup G] : Type 1 :=
  Σ d : AddSubactionEmbedding G, d.1
noncomputable abbrev AddSubactionLifted {G : Type} [AddGroup G] (x : AddSubactionEmbedding G) : AddSubactionValue G := letI := x.2.1; let S := x.2.2.1; let e := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨x,(Function.Injective.addActionHom_embedding (f := S.inclusion) (Fin x.2.2.2.1) Subtype.val_injective e) i⟩
noncomputable abbrev AddSubactionDirect {G : Type} [AddGroup G] (x : AddSubactionEmbedding G) : AddSubactionValue G := letI := x.2.1; let S := x.2.2.1; let e := x.2.2.2.2.1; let i := x.2.2.2.2.2; ⟨x,S.inclusion (e i)⟩
/-- Wreath action datum. -/
noncomputable abbrev RegularWreathActionPoint (G D : Type) [Group G] [Group D] : Type :=
  RegularWreathProduct D G × D × G
noncomputable abbrev WreathRightProjection {D G : Type} [Group G] [Group D] (x : RegularWreathActionPoint G D) : G := RegularWreathProduct.rightHom x.1 * x.2.2
noncomputable abbrev WreathPermutationSecond {D G : Type} [Group G] [Group D] (x : RegularWreathActionPoint G D) : G := (RegularWreathProduct.toPerm D G D x.1 x.2).2
noncomputable abbrev WreathInclusionImage {D G : Type} [Group G] [Group D] (x : RegularWreathActionPoint G D) : G := RegularWreathProduct.rightHom (RegularWreathProduct.inl x.2.2 : RegularWreathProduct D G)
noncomputable abbrev WreathSecondInput {D G : Type} [Group G] [Group D] (x : RegularWreathActionPoint G D) : G := x.2.2
/-- Marked free group surjection. -/
noncomputable abbrev MarkedFreeGroupSurjection (G : Type) [Group G] : Type 1 :=
  Σ I : Type, Σ f : {f : FreeGroup I →* G // Function.Surjective f}, {s : Set (FreeGroup I) // f.val.ker = Subgroup.normalClosure s} × I
noncomputable abbrev PresentedSurjectionImage {G : Type} [Group G] (x : MarkedFreeGroupSurjection G) : G := let f := x.2.1; let r := x.2.2.1; let i := x.2.2.2; (Group.Presentation.ofFreeGroupHom f.val f.property r.val r.property).toGenerators.val i
noncomputable abbrev GeneratingSurjectionImage {G : Type} [Group G] (x : MarkedFreeGroupSurjection G) : G := let f := x.2.1; (Group.Generators.ofFreeGroupHom f.val f.property).val x.2.2.2
noncomputable abbrev FreeSurjectionImage {G : Type} [Group G] (x : MarkedFreeGroupSurjection G) : G := x.2.1.val (FreeGroup.of x.2.2.2)
/-- Cyclic scalar unit. -/
noncomputable abbrev CyclicScalarUnit (G : Type) [Group G] [IsCyclic G] : Type :=
  (ZMod (Nat.card G))ˣ
/-- Cyclic automorphism pair. -/
noncomputable abbrev CyclicAutomorphismPair (G : Type) [Group G] [IsCyclic G] : Type :=
  MulAut G × MulAut G
noncomputable abbrev CyclicUnitComposite {G : Type} [Group G] [IsCyclic G] (x : CyclicAutomorphismPair G) : CyclicScalarUnit G := IsCyclic.mulAutMulEquiv G (x.1 * x.2)
noncomputable abbrev CyclicUnitProduct {G : Type} [Group G] [IsCyclic G] (x : CyclicAutomorphismPair G) : CyclicScalarUnit G := IsCyclic.mulAutMulEquiv G x.1 * IsCyclic.mulAutMulEquiv G x.2
/-- Marked presentation assignment. -/
noncomputable abbrev MarkedPresentationAssignment (G : Type) [Group G] : Type 1 :=
  Σ I : Type, Σ r : Set (FreeGroup I), {f : I → G // ∀ w ∈ r, FreeGroup.lift f w = 1} × I
noncomputable abbrev PresentationLiftValue {G : Type} [Group G] (x : MarkedPresentationAssignment G) : G := PresentedGroup.toGroup x.2.2.1.property (PresentedGroup.of x.2.2.2)
noncomputable abbrev PresentationGivenValue {G : Type} [Group G] (x : MarkedPresentationAssignment G) : G := x.2.2.1.val x.2.2.2
section
open CategoryTheory
/-- Marked relabelling of generators. -/
noncomputable abbrev MarkedPresentationRelabelling : Type 1 :=
  Σ I J : Type, Set (FreeGroup I) × (I ≃ J) × I
/-- Presented group element. -/
noncomputable abbrev PresentedGroupPoint : Type 1 :=
  Σ I : Type, Σ r : Set (FreeGroup I), PresentedGroup r
noncomputable abbrev PresentedGeneratorTransport (x : MarkedPresentationRelabelling) : PresentedGroupPoint := let r := x.2.2.1; let e := x.2.2.2.1; let i := x.2.2.2.2; ⟨_, _, PresentedGroup.equivPresentedGroup r e (PresentedGroup.of i)⟩
noncomputable abbrev PresentedGeneratorRelabel (x : MarkedPresentationRelabelling) : PresentedGroupPoint := let r := x.2.2.1; let e := x.2.2.2.1; let i := x.2.2.2.2; ⟨_, FreeGroup.freeGroupCongr e '' r, PresentedGroup.of (e i)⟩
/-- Marked pair of presentations. -/
noncomputable abbrev PairPresentationGenerator : Type 1 :=
  Σ I J : Type, Set (FreeGroup I) × Set (FreeGroup J) × (I ⊕ J)
/-- Free product element of presented groups. -/
noncomputable abbrev PresentationProductPoint : Type 1 :=
  Σ I J : Type, Σ r : Set (FreeGroup I), Σ s : Set (FreeGroup J), Monoid.Coprod (PresentedGroup r) (PresentedGroup s)
noncomputable abbrev PresentedGeneratorProduct (x : PairPresentationGenerator) : PresentationProductPoint := let r := x.2.2.1; let t := x.2.2.2.1; let i := x.2.2.2.2; ⟨_, _, r, t, PresentedGroup.toCoprod r t i⟩
noncomputable abbrev PresentedGeneratorSide (x : PairPresentationGenerator) : PresentationProductPoint := let r := x.2.2.1; let t := x.2.2.2.1; let i := x.2.2.2.2; ⟨_, _, r, t, Sum.elim (Monoid.Coprod.inl ∘ PresentedGroup.of) (Monoid.Coprod.inr ∘ PresentedGroup.of) i⟩
end
/-- Pointed multiplicative arrangement. -/
noncomputable abbrev MulPointedArrangement (G : Type) [Group G] : Type :=
  Σ n : ℕ, (Fin n ↪ G) × Fin n
noncomputable abbrev MulCombinationAt {G : Type} [Group G] (x : MulPointedArrangement G) : Set G := by classical exact ↑(Set.powersetCard.mulActionHom_singleton G G (x.2.1 x.2.2)).val
noncomputable abbrev MulPositionSet {G : Type} [Group G] (x : MulPointedArrangement G) : Set G := by classical exact {x.2.1 x.2.2}
/-- Pointed additive arrangement. -/
noncomputable abbrev AddPointedArrangement (G : Type) [AddGroup G] : Type :=
  Σ n : ℕ, (Fin n ↪ G) × Fin n
noncomputable abbrev AddCombinationAt {G : Type} [AddGroup G] (x : AddPointedArrangement G) : Set G := by classical exact ↑(Set.powersetCard.addActionHom_singleton G G (x.2.1 x.2.2)).val
noncomputable abbrev AddPositionSet {G : Type} [AddGroup G] (x : AddPointedArrangement G) : Set G := by classical exact {x.2.1 x.2.2}
noncomputable abbrev AddTranslationCombination {G : Type} [AddGroup G] (x : AddPointedArrangement G) : Set G := by classical exact ↑(Set.powersetCard.addActionHom_of_embedding G G x.1 x.2.1).val
noncomputable abbrev AddTranslationSupport {G : Type} [AddGroup G] (x : AddPointedArrangement G) : Set G := by classical exact ↑(Finset.univ.map x.2.1)
/-- Marked multiplicative Ore map. -/
noncomputable abbrev MulMarkedOreMap (M : Type) [Monoid M] : Type 1 :=
  Σ R : Type, Σ _inst : Monoid R, Σ S : Submonoid R, Σ _ore : OreLocalization.OreSet S, Σ f : R →* M, {g : S →* Units M // ∀ s : S, f s = (g s : M)} × R × S
noncomputable abbrev MulUniversalOreValue {M : Type} [Monoid M] (x : MulMarkedOreMap M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let f := x.2.2.2.2.1; let y := x.2.2.2.2.2; let g := y.1.val; let r := y.2.1; let s := y.2.2; OreLocalization.universalMulHom f g y.1.property (OreLocalization.oreDiv r s)
noncomputable abbrev MulDirectOreValue {M : Type} [Monoid M] (x : MulMarkedOreMap M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let f := x.2.2.2.2.1; let y := x.2.2.2.2.2; let g := y.1.val; let r := y.2.1; let s := y.2.2; (((g s)⁻¹).val * f r)
/-- Marked additive Ore map. -/
noncomputable abbrev AddMarkedOreMap (M : Type) [AddMonoid M] : Type 1 :=
  Σ R : Type, Σ _inst : AddMonoid R, Σ S : AddSubmonoid R, Σ _ore : AddOreLocalization.AddOreSet S, Σ f : R →+ M, {g : S →+ AddUnits M // ∀ s : S, f s = (g s : M)} × R × S
noncomputable abbrev AddUniversalOreValue {M : Type} [AddMonoid M] (x : AddMarkedOreMap M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let f := x.2.2.2.2.1; let y := x.2.2.2.2.2; let g := y.1.val; let r := y.2.1; let s := y.2.2; AddOreLocalization.universalAddHom f g y.1.property (AddOreLocalization.oreSub r s)
noncomputable abbrev AddDirectOreValue {M : Type} [AddMonoid M] (x : AddMarkedOreMap M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let f := x.2.2.2.2.1; let y := x.2.2.2.2.2; let g := y.1.val; let r := y.2.1; let s := y.2.2; ((-g s).val + f r)
/-- Marked multiplicative unary Ore invariant. -/
noncomputable abbrev MulUnaryOreInvariant (M : Type) [Monoid M] : Type 1 :=
  Σ R : Type, Σ _inst : Monoid R, Σ S : Submonoid R, Σ _ore : OreLocalization.OreSet S, {P : R → S → M // ∀ (ri ti : R) (si : S) (hi : ti * si ∈ S), P ri si = P (ti • ri) ⟨ti * si, hi⟩} × R × S
noncomputable abbrev MulUnaryOreLift {M : Type} [Monoid M] (x : MulUnaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; OreLocalization.liftExpand f y.1.property (OreLocalization.oreDiv y.2.1 y.2.2)
noncomputable abbrev MulUnaryOreRep {M : Type} [Monoid M] (x : MulUnaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; f y.2.1 y.2.2
/-- Marked multiplicative binary Ore invariant. -/
noncomputable abbrev MulBinaryOreInvariant (M : Type) [Monoid M] : Type 1 :=
  Σ R : Type, Σ _inst : Monoid R, Σ S : Submonoid R, Σ _ore : OreLocalization.OreSet S, {P : R → S → R → S → M // ∀ (ri ti : R) (si : S) (hi : ti * si ∈ S) (rj tj : R) (sj : S) (hj : tj * sj ∈ S), P ri si rj sj = P (ti • ri) ⟨ti * si, hi⟩ (tj • rj) ⟨tj * sj, hj⟩} × R × S × R × S
noncomputable abbrev MulBinaryOreLift {M : Type} [Monoid M] (x : MulBinaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; OreLocalization.lift₂Expand f y.1.property (OreLocalization.oreDiv y.2.1 y.2.2.1) (OreLocalization.oreDiv y.2.2.2.1 y.2.2.2.2)
noncomputable abbrev MulBinaryOreRep {M : Type} [Monoid M] (x : MulBinaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; f y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2
/-- Marked additive unary Ore invariant. -/
noncomputable abbrev AddUnaryOreInvariant (M : Type) [AddMonoid M] : Type 1 :=
  Σ R : Type, Σ _inst : AddMonoid R, Σ S : AddSubmonoid R, Σ _ore : AddOreLocalization.AddOreSet S, {P : R → S → M // ∀ (ri ti : R) (si : S) (hi : ti + si ∈ S), P ri si = P (ti +ᵥ ri) ⟨ti + si, hi⟩} × R × S
noncomputable abbrev AddUnaryOreLift {M : Type} [AddMonoid M] (x : AddUnaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; AddOreLocalization.liftExpand f y.1.property (AddOreLocalization.oreSub y.2.1 y.2.2)
noncomputable abbrev AddUnaryOreRep {M : Type} [AddMonoid M] (x : AddUnaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; f y.2.1 y.2.2
/-- Marked additive binary Ore invariant. -/
noncomputable abbrev AddBinaryOreInvariant (M : Type) [AddMonoid M] : Type 1 :=
  Σ R : Type, Σ _inst : AddMonoid R, Σ S : AddSubmonoid R, Σ _ore : AddOreLocalization.AddOreSet S, {P : R → S → R → S → M // ∀ (ri ti : R) (si : S) (hi : ti + si ∈ S) (rj tj : R) (sj : S) (hj : tj + sj ∈ S), P ri si rj sj = P (ti +ᵥ ri) ⟨ti + si, hi⟩ (tj +ᵥ rj) ⟨tj + sj, hj⟩} × R × S × R × S
noncomputable abbrev AddBinaryOreLift {M : Type} [AddMonoid M] (x : AddBinaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; AddOreLocalization.lift₂Expand f y.1.property (AddOreLocalization.oreSub y.2.1 y.2.2.1) (AddOreLocalization.oreSub y.2.2.2.1 y.2.2.2.2)
noncomputable abbrev AddBinaryOreRep {M : Type} [AddMonoid M] (x : AddBinaryOreInvariant M) : M := let _inst := x.2.1; let _ore := x.2.2.2.1; let y := x.2.2.2.2; let f := y.1.val; f y.2.1 y.2.2.1 y.2.2.2.1 y.2.2.2.2
section
open CategoryTheory
/-- Dihedral element. -/
noncomputable abbrev IndexedDihedralElement : Type :=
  Σ n : ℕ, DihedralGroup n
/-- Dihedral coordinate. -/
noncomputable abbrev DihedralCoordinate : Type :=
  Σ n : ℕ, ZMod n ⊕ ZMod n
noncomputable abbrev DihedralCoordinates (x : IndexedDihedralElement) : DihedralCoordinate := ⟨x.1, DihedralGroup.equivSum x.2⟩
noncomputable abbrev DihedralReconstruction (x : DihedralCoordinate) : IndexedDihedralElement := ⟨x.1, DihedralGroup.equivSum.symm x.2⟩
/-- Commuting dihedral pair of odd rotation order. -/
noncomputable abbrev OddCommutingDihedralPair : Type :=
  Σ n : {n : ℕ // Odd n}, {p : DihedralGroup n.val × DihedralGroup n.val // Commute p.1 p.2}
/-- Dihedral pair coordinate. -/
noncomputable abbrev OddDihedralPairCoordinate : Type :=
  Σ n : {n : ℕ // Odd n}, ZMod n.val ⊕ ZMod n.val ⊕ ZMod n.val ⊕ ZMod n.val × ZMod n.val
noncomputable abbrev OddDihedralCoordinates (x : OddCommutingDihedralPair) : OddDihedralPairCoordinate := ⟨x.1, DihedralGroup.oddCommuteEquiv x.1.property x.2⟩
noncomputable abbrev OddDihedralReconstruction (x : OddDihedralPairCoordinate) : OddCommutingDihedralPair := ⟨x.1, (DihedralGroup.oddCommuteEquiv x.1.property).symm x.2⟩
end
/-- Pointed normal subgroup. -/
noncomputable abbrev MulPointedNormalSubgroup (G : Type) [Group G] : Type :=
  {N : Subgroup G // N.Normal} × G
noncomputable abbrev MulNormalCongruenceClass {G : Type} [Group G] (x : MulPointedNormalSubgroup G) : Set G := {y | Subgroup.orderIsoCon x.1 x.2 y}
noncomputable abbrev MulPointedCoset {G : Type} [Group G] (x : MulPointedNormalSubgroup G) : Set G := {y | x.2⁻¹ * y ∈ x.1.val}
/-- Pointed normal additive subgroup. -/
noncomputable abbrev AddPointedNormalSubgroup (G : Type) [AddGroup G] : Type :=
  {N : AddSubgroup G // N.Normal} × G
noncomputable abbrev AddNormalCongruenceClass {G : Type} [AddGroup G] (x : AddPointedNormalSubgroup G) : Set G := {y | AddSubgroup.orderIsoAddCon x.1 x.2 y}
noncomputable abbrev AddPointedCoset {G : Type} [AddGroup G] (x : AddPointedNormalSubgroup G) : Set G := {y | (-x.2) + y ∈ x.1.val}
section
open CategoryTheory
/-- Relation on a completion source. -/
noncomputable abbrev CompletionPairRelation : Type 1 :=
  Σ M : Type, Set (M × M)
/-- Chosen multiplicative group completion. -/
noncomputable abbrev MulCompletionFilter : Type 1 :=
  Σ M : Type, Σ _inst : CommMonoid M, Σ G : Type, Σ _g : CommGroup G, (⊤ : Submonoid M).LocalizationMap G × Submonoid G
noncomputable abbrev MulCompletionPairs (x : MulCompletionFilter) : CompletionPairRelation := let _inst := x.2.1; let _g := x.2.2.2.1; let f := x.2.2.2.2.1; let S := x.2.2.2.2.2; ⟨x.1, ↑(Submonoid.divPairs f S)⟩
noncomputable abbrev MulCompletionPreimage (x : MulCompletionFilter) : CompletionPairRelation := let _inst := x.2.1; let _g := x.2.2.2.1; let f := x.2.2.2.2.1; let S := x.2.2.2.2.2; ⟨x.1, {q | f q.1 / f q.2 ∈ S}⟩
/-- Chosen additive group completion. -/
noncomputable abbrev AddCompletionFilter : Type 1 :=
  Σ M : Type, Σ _inst : AddCommMonoid M, Σ G : Type, Σ _g : AddCommGroup G, (⊤ : AddSubmonoid M).LocalizationMap G × AddSubmonoid G
noncomputable abbrev AddCompletionPairs (x : AddCompletionFilter) : CompletionPairRelation := let _inst := x.2.1; let _g := x.2.2.2.1; let f := x.2.2.2.2.1; let S := x.2.2.2.2.2; ⟨x.1, ↑(AddSubmonoid.subPairs f S)⟩
noncomputable abbrev AddCompletionPreimage (x : AddCompletionFilter) : CompletionPairRelation := let _inst := x.2.1; let _g := x.2.2.2.1; let f := x.2.2.2.2.1; let S := x.2.2.2.2.2; ⟨x.1, {q | f q.1 - f q.2 ∈ S}⟩
end
noncomputable abbrev AbelianizationUniqueRepresentative {G : Type} [CommGroup G] (x : Abelianization G) : G := Abelianization.equivOfComm.symm x
section
open CategoryTheory CategoryTheory.Limits
/-- A map from a module sheafification over a locally bijective ring map. -/
structure AssociatedModuleMap (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  S : Xᵒᵖ ⥤ RingCat.{0}
  f : S ⟶ R.obj
  [a : HasWeakSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [i : Presheaf.IsLocallyInjective J f]
  [j : Presheaf.IsLocallySurjective J f]
  M : PresheafOfModules.{0} S
  N : SheafOfModules.{0} R
  g : (PresheafOfModules.sheafification f).obj M ⟶ N
/-- Map from a module sheafification. -/
noncomputable abbrev AssociatedModuleArrow (X : Type) [SmallCategory X] : Type 1 :=
  AssociatedModuleMap X
/-- Underlying additive presheaf map. -/
noncomputable abbrev AssociatedModuleTransformation (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : AssociatedModuleMap X, d.M.presheaf ⟶ d.N.val.presheaf
noncomputable abbrev AssociatedModuleTranspose {X : Type} [SmallCategory X] (x : AssociatedModuleArrow X) : AssociatedModuleTransformation X := letI := x.a; letI := x.b; letI := x.i; letI := x.j; ⟨x, (PresheafOfModules.toPresheaf x.S).map (PresheafOfModules.sheafificationHomEquiv x.f x.g)⟩
noncomputable abbrev AssociatedModuleCompose {X : Type} [SmallCategory X] (x : AssociatedModuleArrow X) : AssociatedModuleTransformation X := letI := x.a; letI := x.b; letI := x.i; letI := x.j; ⟨x, (PresheafOfModules.toPresheaf x.S).map (PresheafOfModules.toSheafify x.f (CategoryTheory.toSheafify x.J x.M.presheaf) ≫ (PresheafOfModules.restrictScalars x.f).map x.g.val)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A module presheaf map and a locally bijective map to a sheaf of rings. -/
structure AssociatedMapData (X : Type) [SmallCategory X] where
  J : GrothendieckTopology X
  R : Sheaf J RingCat.{0}
  S : Xᵒᵖ ⥤ RingCat.{0}
  f : S ⟶ R.obj
  [a : HasWeakSheafify J AddCommGrpCat.{0}]
  [b : J.WEqualsLocallyBijective AddCommGrpCat.{0}]
  [i : Presheaf.IsLocallyInjective J f]
  [j : Presheaf.IsLocallySurjective J f]
  M : PresheafOfModules.{0} S
  N : PresheafOfModules.{0} S
  g : M ⟶ N
/-- Module presheaf map over a ring sheafification. -/
noncomputable abbrev AssociatedMapInput (X : Type) [SmallCategory X] : Type 1 :=
  AssociatedMapData X
/-- Arrow of associated module sheaves. -/
noncomputable abbrev AssociatedMapOutput (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : AssociatedMapData X, letI := d.a; letI := d.b; letI := d.i; letI := d.j; (PresheafOfModules.sheafification d.f).obj d.M ⟶ (PresheafOfModules.sheafification d.f).obj d.N
noncomputable abbrev AssociatedMapFunctor {X : Type} [SmallCategory X] (x : AssociatedMapInput X) : AssociatedMapOutput X := letI := x.a; letI := x.b; letI := x.i; letI := x.j; ⟨x, (PresheafOfModules.sheafification x.f).map x.g⟩
noncomputable abbrev AssociatedMapInduced {X : Type} [SmallCategory X] (x : AssociatedMapInput X) : AssociatedMapOutput X := letI := x.a; letI := x.b; letI := x.i; letI := x.j; ⟨x, PresheafOfModules.sheafifyMap x.f (CategoryTheory.toSheafify x.J x.M.presheaf) (CategoryTheory.toSheafify x.J x.N.presheaf) x.g ((PresheafOfModules.toPresheaf x.S ⋙ presheafToSheaf x.J AddCommGrpCat).map x.g) (by apply CategoryTheory.toSheafify_naturality)⟩
end
section
open CategoryTheory CategoryTheory.Limits
open PresheafOfModulesOfCommRing.Monoidal
/-- Tensor naturality for two morphisms of module presheaves. -/
structure PresheafTensorSquare (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ CommRingCat.{0}
  M : PresheafOfModulesOfCommRing.{0} R
  N : PresheafOfModulesOfCommRing.{0} R
  P : PresheafOfModulesOfCommRing.{0} R
  Q : PresheafOfModulesOfCommRing.{0} R
  g : M ⟶ P
  h : N ⟶ Q
  U : Xᵒᵖ
  V : Xᵒᵖ
  f : U ⟶ V
  z : (tensorObj M N).obj U
/-- Presheaf tensor square. -/
noncomputable abbrev PresheafTensorSquareInput (X : Type) [SmallCategory X] : Type 1 :=
  PresheafTensorSquare X
/-- Section across a tensor square. -/
noncomputable abbrev PresheafTensorSquareSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafTensorSquare X, (tensorObj d.P d.Q).obj d.V
noncomputable abbrev PresheafTensorRestrictFirst {X : Type} [SmallCategory X] (x : PresheafTensorSquareInput X) : PresheafTensorSquareSection X := ⟨x,(tensorHom x.g x.h).app x.V (tensorObjMap x.M x.N x.f x.z)⟩
noncomputable abbrev PresheafTensorImageFirst {X : Type} [SmallCategory X] (x : PresheafTensorSquareInput X) : PresheafTensorSquareSection X := ⟨x,tensorObjMap x.P x.Q x.f ((tensorHom x.g x.h).app x.U x.z)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A module presheaf over a variable presheaf of rings. -/
structure YonedaResolutionData (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
/-- Module presheaf to be presented. -/
noncomputable abbrev YonedaResolutionInput (X : Type) [SmallCategory X] : Type 1 :=
  YonedaResolutionData X
/-- Map from free Yoneda relations. -/
noncomputable abbrev YonedaRelationMap (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : YonedaResolutionData X, ((kernel d.M.fromFreeYonedaCoproduct).freeYonedaCoproduct ⟶ d.M)
noncomputable abbrev YonedaRelationComposite {X : Type} [SmallCategory X] (x : YonedaResolutionInput X) : YonedaRelationMap X := ⟨x, x.M.toFreeYonedaCoproduct ≫ x.M.fromFreeYonedaCoproduct⟩
noncomputable abbrev YonedaRelationZero {X : Type} [SmallCategory X] (x : YonedaResolutionInput X) : YonedaRelationMap X := ⟨x, 0⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A rank one generator followed by a map of module presheaves. -/
structure UnitSectionDiagram (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  N : PresheafOfModules.{0} R
  f : PresheafOfModules.unit R ⟶ M
  g : M ⟶ N
  U : Xᵒᵖ
  V : Xᵒᵖ
  i : U ⟶ V
/-- Presheaf section diagram. -/
noncomputable abbrev UnitSectionInput (X : Type) [SmallCategory X] : Type 1 :=
  UnitSectionDiagram X
/-- Local value of a section diagram. -/
noncomputable abbrev UnitSectionValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : UnitSectionDiagram X, d.N.obj d.V
noncomputable abbrev UnitSectionEvaluation {X : Type} [SmallCategory X] (x : UnitSectionInput X) : UnitSectionValue X := let q := PresheafOfModules.sectionsMap x.g (PresheafOfModules.unitHomEquiv x.M x.f); ⟨x, q.eval x.V⟩
noncomputable abbrev UnitSectionComposite {X : Type} [SmallCategory X] (x : UnitSectionInput X) : UnitSectionValue X := ⟨x,(x.f ≫ x.g).app x.V (1 : x.R.obj x.V)⟩
noncomputable abbrev UnitSectionRestriction {X : Type} [SmallCategory X] (x : UnitSectionInput X) : UnitSectionValue X := let q := PresheafOfModules.sectionsMap x.g (PresheafOfModules.unitHomEquiv x.M x.f); ⟨x, (PresheafOfModules.restriction x.R x.i).app x.N (q.eval x.U)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A map out of a free presheaf and a generator. -/
structure FreePresheafDiagram (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  F : Xᵒᵖ ⥤ Type
  f : PresheafOfModules.freeObj F ⟶ M
  U : Xᵒᵖ
  z : F.obj U
/-- Marked free presheaf map. -/
noncomputable abbrev FreePresheafInput (X : Type) [SmallCategory X] : Type 1 :=
  FreePresheafDiagram X
/-- Section at a marked generator. -/
noncomputable abbrev FreePresheafSection (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : FreePresheafDiagram X, d.M.obj d.U
noncomputable abbrev FreePresheafTranspose {X : Type} [SmallCategory X] (x : FreePresheafInput X) : FreePresheafSection X := ⟨x, (PresheafOfModules.freeHomEquiv x.f).app x.U x.z⟩
noncomputable abbrev FreePresheafUnitValue {X : Type} [SmallCategory X] (x : FreePresheafInput X) : FreePresheafSection X := ⟨x,x.f.app x.U ((PresheafOfModules.freeAdjunctionUnit x.R x.F).app x.U x.z)⟩
end
section
open CategoryTheory CategoryTheory.Limits
/-- A module presheaf and a restriction along a functor. -/
structure PresheafPrecomposition (X : Type) [SmallCategory X] where
  R : Xᵒᵖ ⥤ RingCat.{0}
  M : PresheafOfModules.{0} R
  Y : Type
  [c : SmallCategory Y]
  F : Y ⥤ X
  U : Yᵒᵖ
  V : Yᵒᵖ
  i : U ⟶ V
  z : M.obj (F.op.obj U)
/-- Presheaf precomposition datum. -/
noncomputable abbrev PresheafPrecompositionInput (X : Type) [SmallCategory X] : Type 1 :=
  PresheafPrecomposition X
/-- Section after precomposition. -/
noncomputable abbrev PresheafPrecompositionValue (X : Type) [SmallCategory X] : Type 1 :=
  Σ d : PresheafPrecomposition X, letI := d.c; d.M.obj (d.F.op.obj d.V)
noncomputable abbrev ModulePrecompositionFunctor {X : Type} [SmallCategory X] (x : PresheafPrecompositionInput X) : PresheafPrecompositionValue X := letI := x.c; ⟨x, ((PresheafOfModules.pushforward₀ x.F x.R).obj x.M).map x.i x.z⟩
noncomputable abbrev ModulePrecompositionObject {X : Type} [SmallCategory X] (x : PresheafPrecompositionInput X) : PresheafPrecompositionValue X := letI := x.c; ⟨x, (PresheafOfModules.pushforward₀Obj x.F x.R x.M).map x.i x.z⟩
noncomputable abbrev ModulePrecompositionImage {X : Type} [SmallCategory X] (x : PresheafPrecompositionInput X) : PresheafPrecompositionValue X := letI := x.c; ⟨x, x.M.map (x.F.op.map x.i) x.z⟩
end
end Leanify.Types
