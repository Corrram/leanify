import Leanify.Library.TypesModel

/- The ledger treats the carrier of a bundled object as the type the article binds.
   Check the actual vocabulary constructors at the whole set of elements. -/
open Leanify.Types

example {M : Type} [Preorder M] :
    Preord.carrier (JCPreordMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [PartialOrder M] :
    PartOrd.carrier (JCPartOrdMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [PartialOrder M] :
    PartOrdEmb.carrier (JCPartOrdEmbMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [LinearOrder M] :
    LinOrd.carrier (JCLinOrdMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [Lattice M] :
    Lat.carrier (JCLatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [DistribLattice M] :
    DistLat.carrier (JCDistLatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [BooleanAlgebra M] :
    BoolAlg.carrier (JCBoolAlgMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [Order.Frame M] :
    Frm.carrier (JCFrmMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [HeytingAlgebra M] :
    HeytAlg.carrier (JCHeytAlgMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [CompleteLattice M] :
    CompleteLat.carrier (JCCompleteLatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [Mul M] :
    MagmaCat.carrier (JFMagmaCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [Add M] :
    AddMagmaCat.carrier (JFAddMagmaCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [Semigroup M] :
    Semigrp.carrier (JFSemigrpMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [AddSemigroup M] :
    AddSemigrp.carrier (JFAddSemigrpMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [AddMonoid M] :
    AddMonCat.carrier (JFAddMonCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [AddCommMonoid M] :
    AddCommMonCat.carrier (JFAddCommMonCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [CommMonoid M] :
    CommMonCat.carrier (JFCommMonCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [CommGroup M] :
    CommGrpCat.carrier (JFCommGrpCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [Semiring M] :
    SemiRingCat.carrier (JFSemiRingCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [CommSemiring M] :
    CommSemiRingCat.carrier (JFCommSemiRingCatMkOf (Set.univ : Set M)) = M := rfl

example {M : Type} [BooleanRing M] :
    BoolRing.carrier (JFBoolRingMkOf (Set.univ : Set M)) = M := rfl

example {A R : Type} [AddCommGroup A] [Ring R] [Module R A] :
    SemimoduleCat.carrier (JFSemimoduleCatMkOf (Set.univ : Set R) (Set.univ : Set A)) = A := rfl

example {A R : Type} [Ring A] [CommRing R] [Algebra R A] :
    AlgCat.carrier (JFAlgCatMkOf (Set.univ : Set R) (Set.univ : Set A)) = A := rfl

example {A R : Type} [CommRing A] [CommRing R] [Algebra R A] :
    CommAlgCat.carrier (JFCommAlgCatMkOf (Set.univ : Set R) (Set.univ : Set A)) = A := rfl

example {A R : Type} [Ring A] [CommRing R] [Bialgebra R A] :
    BialgCat.carrier (JFBialgCatMkOf (Set.univ : Set R) (Set.univ : Set A)) = A := rfl

example {A R : Type} [CommRing A] [CommRing R] [Bialgebra R A] :
    CommBialgCat.carrier (JFCommBialgCatMkOf (Set.univ : Set R) (Set.univ : Set A)) = A := rfl

example {A R : Type} [Ring A] [CommRing R] [HopfAlgebra R A] :
    HopfAlgCat.carrier (JFHopfAlgCatMkOf (Set.univ : Set R) (Set.univ : Set A)) = A := rfl

example {A R : Type} [AddCommGroup A] [Ring R] [Module R A] [Module.Finite R A] :
    FGModuleCat.carrier (FGModuleCat.of R A) = A := rfl

/- The module of values of a cocycle is the very type bound as V in the article. -/
example (K G V : Type) [CommRing K] [Group G] [AddCommGroup V] [Module K V]
    (r : G → V → V) : (JArep K r).V = V := rfl
