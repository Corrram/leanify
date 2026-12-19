import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section
open Polynomial
/-- Nonzero rational function. -/
noncomputable abbrev InvertibleRationalFunction (X : Type) [Field X] : Type :=
  {f : RatFunc X // f ≠ 0}
noncomputable abbrev InvertibleRationalInv {X : Type} [Field X] (x : InvertibleRationalFunction X) : RatFunc X := RatFunc.inv x.val
noncomputable abbrev InvertibleRationalOne {X : Type} [Field X] (x : InvertibleRationalFunction X) : RatFunc X := RatFunc.one / x.val
noncomputable abbrev InvertibleRationalNeg {X : Type} [Field X] (x : InvertibleRationalFunction X) : RatFunc X := RatFunc.neg x.val
noncomputable abbrev InvertibleRationalSub {X : Type} [Field X] (x : InvertibleRationalFunction X) : RatFunc X := RatFunc.sub RatFunc.zero x.val
end
/-- Closed galois subgroup. -/
noncomputable abbrev ClosedGaloisSubgroup (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  ClosedSubgroup (E ≃ₐ[F] E)
noncomputable abbrev ClosedCorrespondenceSubgroup {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : IntermediateField F E) : ClosedGaloisSubgroup F E := OrderDual.ofDual ((InfiniteGalois.IntermediateFieldEquivClosedSubgroup (k := F) (K := E)) x)
noncomputable abbrev ClosedCorrespondenceField {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : ClosedGaloisSubgroup F E) : IntermediateField F E := (InfiniteGalois.IntermediateFieldEquivClosedSubgroup (k := F) (K := E)).symm (OrderDual.toDual x)
noncomputable abbrev ClosedFixingInsertion {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : IntermediateField F E) : ClosedGaloisSubgroup F E := OrderDual.ofDual ((InfiniteGalois.GaloisInsertionIntermediateFieldClosedSubgroup (k := F) (K := E)).choice x ((InfiniteGalois.GaloisCoinsertionIntermediateFieldSubgroup (k := F) (K := E)).u_l_le x))
noncomputable abbrev ClosedFixedCoinsertion {E F : Type} [Field F] [Field E] [Algebra F E] [IsGalois F E] (x : ClosedGaloisSubgroup F E) : IntermediateField F E := (InfiniteGalois.GaloisCoinsertionIntermediateFieldSubgroup (k := F) (K := E)).choice (OrderDual.toDual x.1) ((InfiniteGalois.GaloisInsertionIntermediateFieldClosedSubgroup (k := F) (K := E)).le_l_u (OrderDual.toDual x))
noncomputable abbrev FiniteGaloisDoubleFixed {E F : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] (x : IntermediateField F E) : IntermediateField F E := let H := (IsGalois.galoisInsertionIntermediateFieldSubgroup (F := F) (E := E)).choice x ((IsGalois.galoisCoinsertionIntermediateFieldSubgroup (F := F) (E := E)).u_l_le x); (IsGalois.galoisCoinsertionIntermediateFieldSubgroup (F := F) (E := E)).choice H ((IsGalois.galoisInsertionIntermediateFieldSubgroup (F := F) (E := E)).le_l_u H)
noncomputable abbrev FiniteExtensionPointFrob {K : Type} [Field K] [Finite K] (x : FiniteExtensionPoint K) : FiniteExtensionPoint K := let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; let _ := x.1.property; ⟨x.1, x.2.1, FiniteField.Extension.frob K x.1.1.val (x.2.1+1) x.2.2⟩
noncomputable abbrev FiniteExtensionPointPower {K : Type} [Field K] [Finite K] (x : FiniteExtensionPoint K) : FiniteExtensionPoint K := let _ : Fact x.1.1.val.Prime := ⟨x.1.1.property⟩; let _ := x.1.property; ⟨x.1, x.2.1, x.2.2 ^ Nat.card K⟩
/-- Prime field element. -/
noncomputable abbrev PrimeFieldPoint : Type :=
  Σ p : Nat.Primes, ZMod p.val
/-- Element of a degree one Galois field. -/
noncomputable abbrev DegreeOneGaloisPoint : Type :=
  Σ p : Nat.Primes, let _ : Fact p.val.Prime := ⟨p.property⟩; GaloisField p.val 1
noncomputable abbrev PrimeFieldPointCanonical (x : PrimeFieldPoint) : DegreeOneGaloisPoint := let _ : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1, algebraMap (ZMod x.1.val) (GaloisField x.1.val 1) x.2⟩
noncomputable abbrev PrimeFieldPointInverse (x : PrimeFieldPoint) : DegreeOneGaloisPoint := let _ : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1, (GaloisField.equivZmodP x.1.val).symm x.2⟩
noncomputable abbrev PrimeFieldPointFinite (x : PrimeFieldPoint) : DegreeOneGaloisPoint := let _ : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1, GaloisField.algEquivGaloisField x.1.val 1 (K := ZMod x.1.val) (by rw [Nat.card_eq_fintype_card, ZMod.card, pow_one]) x.2⟩
noncomputable abbrev PrimeFieldPointEnumerated (x : PrimeFieldPoint) : DegreeOneGaloisPoint := let _ : Fact x.1.val.Prime := ⟨x.1.property⟩; ⟨x.1, GaloisField.algEquivGaloisFieldOfFintype x.1.val 1 (K := ZMod x.1.val) (by rw [ZMod.card, pow_one]) x.2⟩
/-- Marked extension automorphism. -/
noncomputable abbrev MarkedFiniteExtensionAut (F E : Type) [Field F] [Field E] [Algebra F E] : Type :=
  (E ≃ₐ[F] E) × E
noncomputable abbrev MarkedExtensionFrobAfter {E F : Type} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E] (x : MarkedFiniteExtensionAut F E) : E := let _ : Fact (ringChar F).Prime := ⟨CharP.char_is_prime F _⟩; let _ : NeZero (Module.finrank F E) := ⟨Module.finrank_pos.ne'⟩; let e := FiniteField.algEquivExtension F (ringChar F) (Module.finrank F E) E rfl; e.symm (FiniteField.Extension.frob F (ringChar F) (Module.finrank F E) (e (x.1 x.2)))
noncomputable abbrev MarkedExtensionFrobBefore {E F : Type} [Field F] [Finite F] [Field E] [Algebra F E] [FiniteDimensional F E] (x : MarkedFiniteExtensionAut F E) : E := x.1 (x.2 ^ Nat.card F)
/-- a monic polynomial and a factorization of specified degrees -/
abbrev JBMonicFactorizationLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ m : ℕ, Σ k : ℕ, Σ p : Polynomial.MonicDegreeEq S (m+k), {q : Polynomial.MonicDegreeEq S m × Polynomial.MonicDegreeEq S k // q.1.1 * q.2.1 = p.1}
noncomputable abbrev JBMonicFactorizationLiftProperty (x : JBMonicFactorizationLift) : Prop := by
  rcases x with ⟨R,r,S,s,a,m,k,p,x⟩
  exact let e := MvPolynomial.universalFactorizationMapLiftEquiv R S (m+k) m k rfl p; e (e.symm x) = x
/-- two prescribed factor degrees over a commutative ring -/
abbrev JBUniversalResultant : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; ℕ × ℕ
noncomputable abbrev JBUniversalResultantProperty (x : JBUniversalResultant) : Prop := by
  rcases x with ⟨R,r,m,k⟩
  exact letI := (MvPolynomial.universalFactorizationMap R (m+k) m k rfl).toAlgebra; (MvPolynomial.universalFactorizationMapPresentation R (m+k) m k rfl).jacobian = (-1) ^ (m+k) * Polynomial.resultant ((Polynomial.freeMonic R m).map Algebra.TensorProduct.includeLeftRingHom) ((Polynomial.freeMonic R k).map Algebra.TensorProduct.includeRight.toRingHom)
/-- a prime over a nonzero maximal ideal in a torsion-free Dedekind extension -/
abbrev JBPrimeIdealDivisor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ d : PLift (IsDedekindDomain S), letI := d.down; PLift (IsDomain R) × PLift (Module.IsTorsionFree R S) × (Σ p : Ideal R, PLift p.IsMaximal × PLift (p ≠ 0) × ↥(p.primesOver S))
noncomputable abbrev JBPrimeIdealDivisorProperty (x : JBPrimeIdealDivisor) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨d⟩,⟨z⟩,⟨t⟩,p,⟨h⟩,⟨k⟩,x⟩
  exact let e := IsDedekindDomain.HeightOneSpectrum.equivPrimesOver S k; e (e.symm x) = x
/-- a scalar and an element of an Ore localization -/
abbrev JBOreScaling0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ U : Submonoid R, ℕ × OreLocalization U R
noncomputable abbrev JBOreScaling0Property (x : JBOreScaling0) : Prop := by
  rcases x with ⟨R,r,U,n,x⟩
  exact OreLocalization.nsmul n x = n • x
/-- a scalar and an element of an Ore localization -/
abbrev JBOreScaling1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ U : Submonoid R, ℤ × OreLocalization U R
noncomputable abbrev JBOreScaling1Property (x : JBOreScaling1) : Prop := by
  rcases x with ⟨R,r,U,n,x⟩
  exact OreLocalization.zsmul n x = n • x
/-- a nonzero fraction over a domain -/
abbrev JBOreInverse : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Σ x : OreLocalization (nonZeroDivisors R) R, PLift (x ≠ 0)
noncomputable abbrev JBOreInverseProperty (x : JBOreInverse) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x,⟨k⟩⟩
  exact x * OreLocalization.inv x = 1
/-- two numerators for a fixed denominator system -/
abbrev JBOreNumeratorSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ _U : Submonoid R, R × R
noncomputable abbrev JBOreNumeratorSumProperty (x : JBOreNumeratorSum) : Prop := by
  rcases x with ⟨R,r,U,x,y⟩
  exact let f := OreLocalization.numeratorRingHom (S := U); f (x+y) = f x + f y
/-- a map sending every denominator to a specified unit and a numerator -/
abbrev JBOreUniversal : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ U : Submonoid R, Σ S : Type, Σ s : Ring S, letI := s; Σ f : R →+* S, Σ g : U →* Sˣ, PLift (∀ x : U, f x = g x) × R
noncomputable abbrev JBOreUniversalProperty (x : JBOreUniversal) : Prop := by
  rcases x with ⟨R,r,U,S,s,f,g,⟨h⟩,x⟩
  exact OreLocalization.universalHom f g h (OreLocalization.numeratorRingHom (S := U) x) = f x
/-- an arithmetic Frobenius at a prime ideal and an element -/
abbrev JBPrimeFrobeniusEvaluation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : S →ₐ[R] S, Σ Q : Ideal S, Σ q : PLift Q.IsPrime, letI := q.down; PLift (f.IsArithFrobAt Q) × S
noncomputable abbrev JBPrimeFrobeniusEvaluationProperty (x : JBPrimeFrobeniusEvaluation) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,Q,⟨q⟩,⟨h⟩,x⟩
  exact AlgHom.IsArithFrobAt.localize h (algebraMap S (Localization.AtPrime Q) x) = algebraMap S (Localization.AtPrime Q) (f x)
/-- a unit away from a set of height one primes in a fraction field -/
abbrev JBAllowedPoleUnit : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ h : PLift (IsFractionRing R K), letI := h.down; Σ U : Set (IsDedekindDomain.HeightOneSpectrum R), ↥(U.unit K)
noncomputable abbrev JBAllowedPoleUnitProperty (x : JBAllowedPoleUnit) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨h⟩,U,x⟩
  exact let e := Set.unitEquivUnitsInteger U K; e.symm (e x) = x
/-- a family of algebra generators and an element -/
abbrev JBPresentationSection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Algebra.Generators R S I × S
noncomputable abbrev JBPresentationSectionProperty (x : JBPresentationSection) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,P,x⟩
  exact MvPolynomial.aeval P.val (Algebra.Generators.Simps.σ P x) = x
/-- a divisor class and a divisibility preserving and reflecting bijection of divisor sets -/
abbrev JBDivisorOrderTransport : Type _ := Σ M : Type, Σ m : CommMonoidWithZero M, letI := m; Σ c : PLift (IsCancelMulZero M), letI := c.down; PLift (Subsingleton Mˣ) × (Σ u : M, Σ v : M, Σ d : {a : M // a ∣ u} ≃ {a : M // a ∣ v}, PLift (∀ x y, (d x : M) ∣ d y ↔ (x : M) ∣ (y : M)) × ↥(Set.Iic (Associates.mk u)))
noncomputable abbrev JBDivisorOrderTransportProperty (x : JBDivisorOrderTransport) : Prop := by
  rcases x with ⟨M,m,⟨c⟩,⟨s⟩,u,v,d,⟨h⟩,x⟩
  exact let e := mkFactorOrderIsoOfFactorDvdEquiv (d := d) h; e.symm (e x) = x
/-- two real arithmetic functions at a natural argument -/
abbrev JBArithmeticProduct : Type _ := ArithmeticFunction ℝ × ArithmeticFunction ℝ × ℕ
noncomputable abbrev JBArithmeticProductProperty (x : JBArithmeticProduct) : Prop := by
  rcases x with ⟨f,g,n⟩
  exact ArithmeticFunction.pmul f g n = f n * g n
/-- an arithmetic function, an argument and a positive exponent -/
abbrev JBArithmeticPositivePower : Type _ := ArithmeticFunction ℝ × ℕ × (Σ k : ℕ, PLift (0 < k))
noncomputable abbrev JBArithmeticPositivePowerProperty (x : JBArithmeticPositivePower) : Prop := by
  rcases x with ⟨f,n,k,⟨h⟩⟩
  exact ArithmeticFunction.ppow f k n = f n ^ k
/-- two arithmetic functions at an argument with nonzero divisor -/
abbrev JBArithmeticQuotient : Type _ := Σ _f : ArithmeticFunction ℝ, Σ g : ArithmeticFunction ℝ, Σ n : ℕ, PLift (g n ≠ 0)
noncomputable abbrev JBArithmeticQuotientProperty (x : JBArithmeticQuotient) : Prop := by
  rcases x with ⟨f,g,n,⟨h⟩⟩
  exact ArithmeticFunction.pdiv f g n = f n / g n
/-- an arithmetic function and an index -/
abbrev JBArithmeticCast0 : Type _ := ArithmeticFunction ℕ × ℕ
noncomputable abbrev JBArithmeticCast0Property (x : JBArithmeticCast0) : Prop := by
  rcases x with ⟨f,n⟩
  exact (ArithmeticFunction.natToArithmeticFunction f : ArithmeticFunction ℝ) n = (f n : ℝ)
/-- an arithmetic function and an index -/
abbrev JBArithmeticCast1 : Type _ := ArithmeticFunction ℤ × ℕ
noncomputable abbrev JBArithmeticCast1Property (x : JBArithmeticCast1) : Prop := by
  rcases x with ⟨f,n⟩
  exact (ArithmeticFunction.ofInt f : ArithmeticFunction ℝ) n = (f n : ℝ)
/-- a natural argument -/
abbrev JBArithmeticIdentity : Type _ := ℕ
noncomputable abbrev JBArithmeticIdentityProperty (x : JBArithmeticIdentity) : Prop := by
  let n := x
  exact ArithmeticFunction.id n = n
/-- a positive natural number -/
abbrev JBArithmeticZeta : Type _ := Σ n : ℕ, PLift (0 < n)
noncomputable abbrev JBArithmeticZetaProperty (x : JBArithmeticZeta) : Prop := by
  rcases x with ⟨n,⟨h⟩⟩
  exact ArithmeticFunction.zeta n = 1
/-- a positive natural number -/
abbrev JBArithmeticLog : Type _ := Σ n : ℕ, PLift (0 < n)
noncomputable abbrev JBArithmeticLogProperty (x : JBArithmeticLog) : Prop := by
  rcases x with ⟨n,⟨h⟩⟩
  exact ArithmeticFunction.log n = Real.log n
/-- a positive natural number -/
abbrev JBArithmeticZetaUnit : Type _ := Σ n : ℕ, PLift (0 < n)
noncomputable abbrev JBArithmeticZetaUnitProperty (x : JBArithmeticZetaUnit) : Prop := by
  rcases x with ⟨n,⟨h⟩⟩
  exact ((ArithmeticFunction.zetaUnit : (ArithmeticFunction ℤ)ˣ) : ArithmeticFunction ℤ) n = 1
/-- a function on natural numbers and a positive argument -/
abbrev JBPrimeFactorProduct : Type _ := (ℕ → ℝ) × (Σ n : ℕ, PLift (0 < n))
noncomputable abbrev JBPrimeFactorProductProperty (x : JBPrimeFactorProduct) : Prop := by
  rcases x with ⟨f,n,⟨h⟩⟩
  exact ArithmeticFunction.prodPrimeFactors f n = ∏ p ∈ n.primeFactors, f p
/-- an exponent and a positive argument -/
abbrev JBArithmeticNatPower : Type _ := ℕ × (Σ n : ℕ, PLift (0 < n))
noncomputable abbrev JBArithmeticNatPowerProperty (x : JBArithmeticNatPower) : Prop := by
  rcases x with ⟨k,n,⟨h⟩⟩
  exact ArithmeticFunction.pow k n = n ^ k
/-- a formal power series, an exponent and a base larger than one -/
abbrev JBArithmeticPowerSeries : Type _ := PowerSeries ℤ × ℕ × (Σ q : ℕ, PLift (1 < q))
noncomputable abbrev JBArithmeticPowerSeriesProperty (x : JBArithmeticPowerSeries) : Prop := by
  rcases x with ⟨f,k,q,⟨h⟩⟩
  exact ArithmeticFunction.ofPowerSeries q f (q^k) = f.coeff k
/-- a finite family of complex arithmetic functions -/
abbrev JBFiniteEulerFactors : Type _ := Σ I : Type, Σ t : Fintype I, letI := t; I → ArithmeticFunction ℂ
noncomputable abbrev JBFiniteEulerFactorsProperty (x : JBFiniteEulerFactors) : Prop := by
  rcases x with ⟨I,t,f⟩
  exact ArithmeticFunction.eulerProduct f = ∏ i, f i
/-- a complex sequence and a positive argument -/
abbrev JBArithmeticSequence : Type _ := (ℕ → ℂ) × (Σ n : ℕ, PLift (0 < n))
noncomputable abbrev JBArithmeticSequenceProperty (x : JBArithmeticSequence) : Prop := by
  rcases x with ⟨f,n,⟨h⟩⟩
  exact toArithmeticFunction f n = f n
/-- a Dirichlet character of nonzero modulus -/
abbrev JBCharacterZeta : Type _ := Σ N : ℕ, Σ h : PLift (NeZero N), letI := h.down; DirichletCharacter ℂ N
noncomputable abbrev JBCharacterZetaProperty (x : JBCharacterZeta) : Prop := by
  rcases x with ⟨N,⟨h⟩,χ⟩
  exact ArithmeticFunction.IsMultiplicative (DirichletCharacter.zetaMul χ)
/-- a weak functional equation pair and a positive argument -/
abbrev JBMellinPairInversion : Type _ := WeakFEPair ℂ × (Σ x : ℝ, PLift (0 < x))
noncomputable abbrev JBMellinPairInversionProperty (x : JBMellinPairInversion) : Prop := by
  rcases x with ⟨P,x,⟨h⟩⟩
  exact WeakFEPair.f_modif P (1 / x) = (P.ε * (↑(x ^ P.k) : ℂ)) • WeakFEPair.g_modif P x
/-- a pair and an argument away from both possible poles -/
abbrev JBMellinCorrection : Type _ := Σ P : WeakFEPair ℂ, Σ s : ℂ, PLift (s ≠ 0) × PLift (s ≠ (P.k : ℂ))
noncomputable abbrev JBMellinCorrectionProperty (x : JBMellinCorrection) : Prop := by
  rcases x with ⟨P,s,⟨h⟩,⟨k⟩⟩
  exact WeakFEPair.Λ₀ P s = WeakFEPair.Λ P s + (1/s) • P.f₀ + (P.ε / (P.k - s)) • P.g₀
/-- a weak functional equation pair and a complex argument -/
abbrev JBMellinStrong : Type _ := WeakFEPair ℂ × ℂ
noncomputable abbrev JBMellinStrongProperty (x : JBMellinStrong) : Prop := by
  rcases x with ⟨P,s⟩
  exact (WeakFEPair.toStrongFEPair P).Λ₀ ((P.k : ℂ) - s) = P.ε • P.toStrongFEPair.symm.Λ₀ s
/-- a point of the real circle and a complex argument -/
abbrev JBHurwitzEven : Type _ := UnitAddCircle × ℂ
noncomputable abbrev JBHurwitzEvenProperty (x : JBHurwitzEven) : Prop := by
  rcases x with ⟨a,s⟩
  exact let P := HurwitzZeta.hurwitzEvenFEPair a; P.Λ₀ ((P.k : ℂ) - s) = P.ε • P.symm.Λ₀ s
/-- a point of the real circle and a complex argument -/
abbrev JBHurwitzOdd : Type _ := UnitAddCircle × ℂ
noncomputable abbrev JBHurwitzOddProperty (x : JBHurwitzOdd) : Prop := by
  rcases x with ⟨a,s⟩
  exact let P := HurwitzZeta.hurwitzOddFEPair a; P.Λ₀ ((P.k : ℂ) - s) = P.ε • P.symm.Λ₀ s
/-- a point in the corresponding p-adic model -/
abbrev JBPadicValuedModel0 : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Padic p
noncomputable abbrev JBPadicValuedModel0Property (x : JBPadicValuedModel0) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact let e := Padic.withValRingEquiv (p := p); e (e.symm x) = x
/-- a point in the corresponding p-adic model -/
abbrev JBPadicValuedModel1 : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Padic p
noncomputable abbrev JBPadicValuedModel1Property (x : JBPadicValuedModel1) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact let e := Padic.withValUniformEquiv (p := p); e (e.symm x) = x
/-- a point in the corresponding p-adic model -/
abbrev JBPadicValuedModel2 : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PadicInt p
noncomputable abbrev JBPadicValuedModel2Property (x : JBPadicValuedModel2) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact let e := PadicInt.withValIntegersRingEquiv (p := p); e (e.symm x) = x
/-- a point in the corresponding p-adic model -/
abbrev JBPadicValuedModel3 : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PadicInt p
noncomputable abbrev JBPadicValuedModel3Property (x : JBPadicValuedModel3) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact let e := PadicInt.withValIntegersUniformEquiv (p := p); e (e.symm x) = x
/-- a height one prime of the integers -/
abbrev JBIntegerPrimeGenerator : Type _ := IsDedekindDomain.HeightOneSpectrum ℤ
noncomputable abbrev JBIntegerPrimeGeneratorProperty (x : JBIntegerPrimeGenerator) : Prop := by
  let v := x
  exact Nat.Prime (Rat.HeightOneSpectrum.natGenerator v)
/-- a height one prime ideal -/
abbrev JBPrimeSpectrumInteger : Type _ := IsDedekindDomain.HeightOneSpectrum ℤ
noncomputable abbrev JBPrimeSpectrumIntegerProperty (x : JBPrimeSpectrumInteger) : Prop := by
  let z := x
  exact let e := Rat.HeightOneSpectrum.primesEquiv (R := ℤ); e.symm (e z) = z
/-- a rational viewed with the valuation at the prime -/
abbrev JBIntegerValuedComparison : Type _ := Σ v : IsDedekindDomain.HeightOneSpectrum ℤ, WithVal (v.valuation ℚ)
noncomputable abbrev JBIntegerValuedComparisonProperty (x : JBIntegerValuedComparison) : Prop := by
  rcases x with ⟨v,x⟩
  exact let e := Rat.HeightOneSpectrum.withValEquiv v; e.symm (e x) = x
/-- an element at a height one prime of the integers -/
abbrev JBPrimeCompletion0 : Type _ := Σ v : IsDedekindDomain.HeightOneSpectrum ℤ, v.adicCompletion ℚ
noncomputable abbrev JBPrimeCompletion0Property (x : JBPrimeCompletion0) : Prop := by
  rcases x with ⟨v,x⟩
  exact let e := Rat.HeightOneSpectrum.adicCompletion.padicEquiv v; e.symm (e x) = x
/-- an element at a height one prime of the integers -/
abbrev JBPrimeCompletion1 : Type _ := Σ v : IsDedekindDomain.HeightOneSpectrum ℤ, v.adicCompletionIntegers ℚ
noncomputable abbrev JBPrimeCompletion1Property (x : JBPrimeCompletion1) : Prop := by
  rcases x with ⟨v,x⟩
  let localAlg : Algebra ℤ (v.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact let e := Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v; e.symm (e x) = x
/-- a nonzero p-adic integer -/
abbrev JBPadicUnitCoefficient : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ x : PadicInt p, PLift (x ≠ 0)
noncomputable abbrev JBPadicUnitCoefficientProperty (x : JBPadicUnitCoefficient) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,⟨k⟩⟩
  exact x = (PadicInt.unitCoeff k : PadicInt p) * (p : PadicInt p)^x.valuation
/-- a p-adic number of norm one -/
abbrev JBPadicNormUnit : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ x : Padic p, PLift (‖x‖ = 1)
noncomputable abbrev JBPadicNormUnitProperty (x : JBPadicNormUnit) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,⟨k⟩⟩
  exact ((PadicInt.mkUnits k : PadicInt p) : Padic p) = x
/-- a p-adic integer of norm one -/
abbrev JBPadicUnitInverse : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ x : PadicInt p, PLift (‖x‖ = 1)
noncomputable abbrev JBPadicUnitInverseProperty (x : JBPadicUnitInverse) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,⟨k⟩⟩
  exact x * PadicInt.inv x = 1
/-- a point with a specified prime -/
abbrev JBPadicCompleteInteger0 : Type _ := Σ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩; Padic p.val
noncomputable abbrev JBPadicCompleteInteger0Property (x : JBPadicCompleteInteger0) : Prop := by
  rcases x with ⟨p,x⟩
  let hp : Fact p.val.Prime := ⟨p.property⟩
  exact let e := Padic.adicCompletionEquiv ℤ p; e.symm (e x) = x
/-- a point with a specified prime -/
abbrev JBPadicCompleteInteger1 : Type _ := Σ p : Nat.Primes, letI : Fact p.val.Prime := ⟨p.property⟩; PadicInt p.val
noncomputable abbrev JBPadicCompleteInteger1Property (x : JBPadicCompleteInteger1) : Prop := by
  rcases x with ⟨p,x⟩
  let hp : Fact p.val.Prime := ⟨p.property⟩
  let localAlg : Algebra ℤ ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ) |>.symm p).adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
  exact let e := PadicInt.adicCompletionIntegersEquiv ℤ p; e.symm (e x) = x
/-- two p-adic integers -/
abbrev JBPadicIntegerEmbedding : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PadicInt p × PadicInt p
noncomputable abbrev JBPadicIntegerEmbeddingProperty (x : JBPadicIntegerEmbedding) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,y⟩
  exact let f := PadicInt.Coe.ringHom (p := p); f (x+y) = f x + f y
/-- two integers and a prime -/
abbrev JBIntegerPadicValuation : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; ℤ × ℤ
noncomputable abbrev JBIntegerPadicValuationProperty (x : JBIntegerPadicValuation) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,y⟩
  exact Int.padicValuation p (x*y) = Int.padicValuation p x * Int.padicValuation p y
/-- two p-adic numbers -/
abbrev JBFieldPadicValuation : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Padic p × Padic p
noncomputable abbrev JBFieldPadicValuationProperty (x : JBFieldPadicValuation) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,y⟩
  exact Padic.mulValuation (x*y) = Padic.mulValuation x * Padic.mulValuation y
/-- a p-adic number -/
abbrev JBAdditivePadicValuation : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Padic p
noncomputable abbrev JBAdditivePadicValuationProperty (x : JBAdditivePadicValuation) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact Padic.addValuation x = Padic.addValuationDef x
/-- a p-adic number -/
abbrev JBAdicRationalNorm : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Padic p
noncomputable abbrev JBAdicRationalNormProperty (x : JBAdicRationalNorm) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact ‖x‖ = (Padic.ratNorm x : ℝ)
/-- a rational Cauchy sequence representing a nonzero p-adic number -/
abbrev JBAdicCauchyRepresentative : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ x : PadicSeq p, PLift (Padic.mk x ≠ 0)
noncomputable abbrev JBAdicCauchyRepresentativeProperty (x : JBAdicCauchyRepresentative) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,⟨k⟩⟩
  exact (Padic.mk x).valuation = PadicSeq.valuation x
/-- a Cauchy sequence of p-adic numbers -/
abbrev JBAdicCauchySequence : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; CauSeq (Padic p) (@padicNormE p _)
noncomputable abbrev JBAdicCauchySequenceProperty (x : JBAdicCauchySequence) : Prop := by
  rcases x with ⟨p,⟨h⟩,f⟩
  exact IsCauSeq (padicNorm p) (Padic.limSeq f)
/-- a continuous self map of the p-adic integers -/
abbrev JBMahlerCoordinates : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; ContinuousMap (PadicInt p) (PadicInt p)
noncomputable abbrev JBMahlerCoordinatesProperty (x : JBMahlerCoordinates) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact let e := PadicInt.mahlerEquiv (p := p) (PadicInt p); e.symm (e x) = x
/-- a sequence of p-adic integers converging to zero -/
abbrev JBMahlerConvergence : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; {a : ℕ → PadicInt p // Filter.Tendsto a Filter.atTop (nhds 0)}
noncomputable abbrev JBMahlerConvergenceProperty (x : JBMahlerConvergence) : Prop := by
  rcases x with ⟨p,⟨h⟩,a,ha⟩
  exact HasSum (fun n ↦ PadicInt.mahlerTerm (a n) n) (PadicInt.mahlerSeries a : ContinuousMap (PadicInt p) (PadicInt p))
/-- a continuous additive character of the p-adic integers -/
abbrev JBAdicCharacterComparison0 : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; {κ : AddChar (PadicInt p) (PadicInt p) // Continuous κ}
noncomputable abbrev JBAdicCharacterComparison0Property (x : JBAdicCharacterComparison0) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact let e := PadicInt.continuousAddCharEquiv p (PadicInt p); e.symm (e x) = x
/-- a continuous additive character of the p-adic integers -/
abbrev JBAdicCharacterComparison1 : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; {κ : AddChar (PadicInt p) (PadicInt p) // Continuous κ}
noncomputable abbrev JBAdicCharacterComparison1Property (x : JBAdicCharacterComparison1) : Prop := by
  rcases x with ⟨p,⟨h⟩,x⟩
  exact let e := PadicInt.continuousAddCharEquiv_of_norm_mul p (PadicInt p); e.symm (e x) = x
/-- a topologically nilpotent p-adic integer -/
abbrev JBAdicCharacterValue : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; {r : PadicInt p // Filter.Tendsto (fun n : ℕ => r ^ n) Filter.atTop (nhds 0)}
noncomputable abbrev JBAdicCharacterValueProperty (x : JBAdicCharacterValue) : Prop := by
  rcases x with ⟨p,⟨h⟩,r,hr⟩
  exact PadicInt.addChar_of_value_at_one r hr (1 : PadicInt p) = 1 + r
/-- a prime power exponent and two p-adic integers -/
abbrev JBAdicReductionSum : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; ℕ × PadicInt p × PadicInt p
noncomputable abbrev JBAdicReductionSumProperty (x : JBAdicReductionSum) : Prop := by
  rcases x with ⟨p,⟨h⟩,n,x,y⟩
  exact let f := PadicInt.toZModHom (p ^ n) (fun x : PadicInt p => PadicInt.appr x n) (by intro z; rw [Nat.cast_pow]; exact PadicInt.appr_spec n z) (by
    intro z a b ha hb
    apply PadicInt.zmod_congr_of_sub_mem_span n z a b
    · simpa using ha
    · simpa using hb); f (x + y) = f x + f y
/-- an integer sequence with successive differences divisible by corresponding prime powers and an index -/
abbrev JBIntegralSequenceResidues : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ f : ℕ → ℤ, PLift (∀ i, (p : ℤ) ^ i ∣ f (i + 1) - f i) × ℕ
noncomputable abbrev JBIntegralSequenceResiduesProperty (x : JBIntegralSequenceResidues) : Prop := by
  rcases x with ⟨p,⟨h⟩,f,⟨hi⟩,n⟩
  exact PadicInt.toZModPow n (PadicInt.ofIntSeq f (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub f p hi)) = f n
/-- two p-adic integers -/
abbrev JBIntegralSequenceAddition : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; PadicInt p × PadicInt p
noncomputable abbrev JBIntegralSequenceAdditionProperty (x : JBIntegralSequenceAddition) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,y⟩
  exact let s := PadicInt.nthHomSeq (PadicInt.zmod_cast_comp_toZModPow (p := p)); s (x+y) ≈ s x + s y
/-- two elements of the valuation ring in the completed algebraic closure -/
abbrev JBIntegralAdicProduct : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; (PadicComplexInt p) × (PadicComplexInt p)
noncomputable abbrev JBIntegralAdicProductProperty (x : JBIntegralAdicProduct) : Prop := by
  rcases x with ⟨p,⟨h⟩,x,y⟩
  exact x.val * y.val ∈ PadicComplexInt p
/-- a level one cusp form of integral weight -/
abbrev JBDiscriminantQuotient : Type _ := Σ k : ℤ, CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k
noncomputable abbrev JBDiscriminantQuotientProperty (x : JBDiscriminantQuotient) : Prop := by
  rcases x with ⟨k,x⟩
  exact let e := CuspForm.discriminantEquiv (k := k); e.symm (e x) = x
/-- an element of the cusp form submodule -/
abbrev JBCuspFormPresentation : Type _ := Σ k : ℤ, ↥(ModularForm.cuspFormSubmodule (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k)
noncomputable abbrev JBCuspFormPresentationProperty (x : JBCuspFormPresentation) : Prop := by
  rcases x with ⟨k,x⟩
  exact let e := ModularForm.CuspForm.equivCuspFormSubmodule (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k; e (e.symm x) = x
/-- two level one cusp forms of the same weight -/
abbrev JBCuspFormSum : Type _ := Σ k : ℤ, CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k
noncomputable abbrev JBCuspFormSumProperty (x : JBCuspFormSum) : Prop := by
  rcases x with ⟨k,x,y⟩
  exact CuspForm.toModularFormₗ (x+y) = CuspForm.toModularFormₗ x + CuspForm.toModularFormₗ y
/-- a point of the upper half plane -/
abbrev JBEisensteinDiscriminant : Type _ := UpperHalfPlane
noncomputable abbrev JBEisensteinDiscriminantProperty (x : JBEisensteinDiscriminant) : Prop := by
  let z := x
  exact ModularForm.discriminant z = (ModularForm.E₄ z ^ 3 - ModularForm.E₆ z ^ 2) / 1728
/-- a level one modular form and an evaluation point -/
abbrev JBDiscriminantProduct : Type _ := Σ k : ℤ, ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range (k - 12) × UpperHalfPlane
noncomputable abbrev JBDiscriminantProductProperty (x : JBDiscriminantProduct) : Prop := by
  rcases x with ⟨k,f,z⟩
  exact CuspForm.ofMulDiscriminant (k := k) f z = CuspForm.discriminant z * f z
/-- a cusp form, a modular form and a point -/
abbrev JBCuspProduct : Type _ := Σ k : ℤ, Σ l : ℤ, CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range l × UpperHalfPlane
noncomputable abbrev JBCuspProductProperty (x : JBCuspProduct) : Prop := by
  rcases x with ⟨k,l,f,g,z⟩
  exact CuspForm.mulModularForm f g z = f z * g z
/-- a constant and a point of the upper half plane -/
abbrev JBConstantModular00 : Type _ := ℂ × UpperHalfPlane
noncomputable abbrev JBConstantModular00Property (x : JBConstantModular00) : Prop := by
  rcases x with ⟨x,z⟩
  exact ModularForm.const (Γ := (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range) x z = x
/-- a constant and a point of the upper half plane -/
abbrev JBConstantModular01 : Type _ := ℝ × UpperHalfPlane
noncomputable abbrev JBConstantModular01Property (x : JBConstantModular01) : Prop := by
  rcases x with ⟨x,z⟩
  exact ModularForm.constℝ (Γ := (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range) x z = x
/-- a constant and a point of the upper half plane -/
abbrev JBConstantModular10 : Type _ := ℂ × UpperHalfPlane
noncomputable abbrev JBConstantModular10Property (x : JBConstantModular10) : Prop := by
  rcases x with ⟨x,z⟩
  exact SlashInvariantForm.const (Γ := (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range) x z = x
/-- a constant and a point of the upper half plane -/
abbrev JBConstantModular11 : Type _ := ℝ × UpperHalfPlane
noncomputable abbrev JBConstantModular11Property (x : JBConstantModular11) : Prop := by
  rcases x with ⟨x,z⟩
  exact SlashInvariantForm.constℝ (Γ := (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range) x z = x
/-- a form of integer weight and an equal representative -/
abbrev JBRepresentativeModular0 : Type _ := Σ k : ℤ, Σ f : ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k, {g : UpperHalfPlane → ℂ // g = ⇑f}
noncomputable abbrev JBRepresentativeModular0Property (x : JBRepresentativeModular0) : Prop := by
  rcases x with ⟨k,f,g,hg⟩
  exact ModularForm.copy f g hg rfl = f
/-- a form of integer weight and an equal representative -/
abbrev JBRepresentativeModular1 : Type _ := Σ k : ℤ, Σ f : CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k, {g : UpperHalfPlane → ℂ // g = ⇑f}
noncomputable abbrev JBRepresentativeModular1Property (x : JBRepresentativeModular1) : Prop := by
  rcases x with ⟨k,f,g,hg⟩
  exact CuspForm.copy f g hg rfl = f
/-- a form of integer weight and an equal representative -/
abbrev JBRepresentativeModular2 : Type _ := Σ k : ℤ, Σ f : SlashInvariantForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k, {g : UpperHalfPlane → ℂ // g = ⇑f}
noncomputable abbrev JBRepresentativeModular2Property (x : JBRepresentativeModular2) : Prop := by
  rcases x with ⟨k,f,g,hg⟩
  exact SlashInvariantForm.copy f g hg = f
/-- a family of forms with integral weights, a finite index set and a point -/
abbrev JBModularFormWeightedProduct : Type _ := Σ k : ℕ → ℤ, ((i : ℕ) → ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range (k i)) × Finset ℕ × UpperHalfPlane
noncomputable abbrev JBModularFormWeightedProductProperty (x : JBModularFormWeightedProduct) : Prop := by
  rcases x with ⟨k,f,u,z⟩
  exact ModularForm.prod (s := u) (k := k) (∑ i ∈ u, k i) rfl f z = ∏ i ∈ u, f i z
/-- a family of forms of common weight, a finite index set and a point -/
abbrev JBModularFormFixedProduct : Type _ := Σ k : ℤ, (ℕ → ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k) × Finset ℕ × UpperHalfPlane
noncomputable abbrev JBModularFormFixedProductProperty (x : JBModularFormFixedProduct) : Prop := by
  rcases x with ⟨k,f,u,z⟩
  exact ModularForm.prodEqualWeights (s := u) f z = ∏ i ∈ u, f i z
/-- a family of forms with integral weights, a finite index set and a point -/
abbrev JBSlashInvariantFormWeightedProduct : Type _ := Σ k : ℕ → ℤ, ((i : ℕ) → SlashInvariantForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range (k i)) × Finset ℕ × UpperHalfPlane
noncomputable abbrev JBSlashInvariantFormWeightedProductProperty (x : JBSlashInvariantFormWeightedProduct) : Prop := by
  rcases x with ⟨k,f,u,z⟩
  exact SlashInvariantForm.prod (s := u) (k := k) (∑ i ∈ u, k i) rfl f z = ∏ i ∈ u, f i z
/-- a family of forms of common weight, a finite index set and a point -/
abbrev JBSlashInvariantFormFixedProduct : Type _ := Σ k : ℤ, (ℕ → SlashInvariantForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k) × Finset ℕ × UpperHalfPlane
noncomputable abbrev JBSlashInvariantFormFixedProductProperty (x : JBSlashInvariantFormFixedProduct) : Prop := by
  rcases x with ⟨k,f,u,z⟩
  exact SlashInvariantForm.prodEqualWeights (s := u) f z = ∏ i ∈ u, f i z
/-- two slash invariant forms and a point -/
abbrev JBSlashPairProduct : Type _ := Σ k : ℤ, Σ l : ℤ, SlashInvariantForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × SlashInvariantForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range l × UpperHalfPlane
noncomputable abbrev JBSlashPairProductProperty (x : JBSlashPairProduct) : Prop := by
  rcases x with ⟨k,l,f,g,z⟩
  exact SlashInvariantForm.mul f g z = f z * g z
/-- a form, a change of coordinates and a point -/
abbrev JBTranslateModularForm : Type _ := Σ k : ℤ, ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × Matrix.GeneralLinearGroup (Fin 2) ℝ × UpperHalfPlane
noncomputable abbrev JBTranslateModularFormProperty (x : JBTranslateModularForm) : Prop := by
  rcases x with ⟨k,f,g,z⟩
  exact ModularForm.translate f g z = SlashInvariantForm.translate f g z
/-- a form, a change of coordinates and a point -/
abbrev JBTranslateCuspForm : Type _ := Σ k : ℤ, CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × Matrix.GeneralLinearGroup (Fin 2) ℝ × UpperHalfPlane
noncomputable abbrev JBTranslateCuspFormProperty (x : JBTranslateCuspForm) : Prop := by
  rcases x with ⟨k,f,g,z⟩
  exact CuspForm.translate f g z = SlashInvariantForm.translate f g z
/-- a form of positive level and a point -/
abbrev JBTransferModularForm0 : Type _ := Σ N : ℕ, Σ h : PLift (NeZero N), letI := h.down; Σ k : ℤ, ModularForm (CongruenceSubgroup.Gamma N) k × UpperHalfPlane
noncomputable abbrev JBTransferModularForm0Property (x : JBTransferModularForm0) : Prop := by
  rcases x with ⟨N,⟨h⟩,k,f,z⟩
  exact ModularForm.trace (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f z = SlashInvariantForm.trace (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f z
/-- a form of positive level and a point -/
abbrev JBTransferCuspForm1 : Type _ := Σ N : ℕ, Σ h : PLift (NeZero N), letI := h.down; Σ k : ℤ, CuspForm (CongruenceSubgroup.Gamma N) k × UpperHalfPlane
noncomputable abbrev JBTransferCuspForm1Property (x : JBTransferCuspForm1) : Prop := by
  rcases x with ⟨N,⟨h⟩,k,f,z⟩
  exact CuspForm.trace (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f z = SlashInvariantForm.trace (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f z
/-- a form of positive level and a point -/
abbrev JBTransferModularForm2 : Type _ := Σ N : ℕ, Σ h : PLift (NeZero N), letI := h.down; Σ k : ℤ, ModularForm (CongruenceSubgroup.Gamma N) k × UpperHalfPlane
noncomputable abbrev JBTransferModularForm2Property (x : JBTransferModularForm2) : Prop := by
  rcases x with ⟨N,⟨h⟩,k,f,z⟩
  exact ModularForm.norm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f z = SlashInvariantForm.norm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f z
/-- a modular form of positive level -/
abbrev JBZeroModularNorm : Type _ := Σ N : ℕ, Σ h : PLift (NeZero N), letI := h.down; Σ k : ℤ, ModularForm (CongruenceSubgroup.Gamma N) k
noncomputable abbrev JBZeroModularNormProperty (x : JBZeroModularNorm) : Prop := by
  rcases x with ⟨N,⟨h⟩,k,f⟩
  exact ModularForm.norm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range f = 0 ↔ (f : UpperHalfPlane → ℂ) = 0
/-- a pair of modular forms of like weight -/
abbrev JBModularExpansionSum : Type _ := Σ k : ℤ, ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k
noncomputable abbrev JBModularExpansionSumProperty (x : JBModularExpansionSum) : Prop := by
  rcases x with ⟨k,f,g⟩
  exact let q := ModularForm.qExpansionAddHom one_pos one_mem_strictPeriods_SL k; q (f+g) = q f + q g
/-- a level one modular form with zero constant term and a point -/
abbrev JBCuspByConstant : Type _ := Σ k : ℤ, {f : ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k // (UpperHalfPlane.qExpansion 1 f).coeff 0 = 0} × UpperHalfPlane
noncomputable abbrev JBCuspByConstantProperty (x : JBCuspByConstant) : Prop := by
  rcases x with ⟨k,⟨f,h⟩,z⟩
  exact ModularForm.toCuspForm f h z = f z
/-- two equal weights, a form and an evaluation point -/
abbrev JBWeightTransferModularForm : Type _ := Σ k : ℤ, Σ l : ℤ, PLift (k = l) × ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × UpperHalfPlane
noncomputable abbrev JBWeightTransferModularFormProperty (x : JBWeightTransferModularForm) : Prop := by
  rcases x with ⟨k,l,⟨h⟩,f,z⟩
  exact ModularForm.mcast h f rfl z = f z
/-- two equal weights, a form and an evaluation point -/
abbrev JBWeightTransferCuspForm : Type _ := Σ k : ℤ, Σ l : ℤ, PLift (k = l) × CuspForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × UpperHalfPlane
noncomputable abbrev JBWeightTransferCuspFormProperty (x : JBWeightTransferCuspForm) : Prop := by
  rcases x with ⟨k,l,⟨h⟩,f,z⟩
  exact CuspForm.mcast h f rfl z = f z
/-- a cusp orbit of an arithmetic group -/
abbrev JBCuspOrbitRepresentative : Type _ := Σ G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ), PLift G.IsArithmetic × CuspOrbits G
noncomputable abbrev JBCuspOrbitRepresentativeProperty (x : JBCuspOrbitRepresentative) : Prop := by
  rcases x with ⟨G,⟨h⟩,x⟩
  exact ∃ c, cosetToCuspOrbit G c = x
/-- a positive level, weight at least three, residue data and a point -/
abbrev JBEisensteinValue : Type _ := Σ N : ℕ, Σ h : PLift (NeZero N), letI := h.down; Σ k : ℤ, PLift (3 ≤ k) × (Fin 2 → ZMod N) × UpperHalfPlane
noncomputable abbrev JBEisensteinValueProperty (x : JBEisensteinValue) : Prop := by
  rcases x with ⟨N,⟨h⟩,k,⟨hk⟩,a,z⟩
  exact ModularForm.eisensteinSeriesMF hk a z = SlashInvariantForm.Simps.coe (Γ := CongruenceSubgroup.Gamma N) (k := k) (EisensteinSeries.eisensteinSeriesSIF a k) z
/-- a level one modular form and a point -/
abbrev JBSerreDerivative : Type _ := Σ k : ℤ, ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × UpperHalfPlane
noncomputable abbrev JBSerreDerivativeProperty (x : JBSerreDerivative) : Prop := by
  rcases x with ⟨k,f,z⟩
  exact Derivative.serreDerivativeMF k f le_rfl z = Derivative.serreDerivative k f z
/-- a positive weight form and a positive real argument -/
abbrev JBFunctionalPair : Type _ := Σ k : ℤ, PLift (0 < k) × ModularForm (Matrix.SpecialLinearGroup.mapGL (n := Fin 2) (R := ℤ) ℝ).range k × {t : ℝ // 0 < t}
noncomputable abbrev JBFunctionalPairProperty (x : JBFunctionalPair) : Prop := by
  rcases x with ⟨k,⟨hk⟩,f,t⟩
  exact (ModularForm.weakFEPair hk f).f t.val = f (UpperHalfPlane.ofComplex (Complex.I * t.val))
/-- a field isomorphism and an integral element -/
abbrev JBIntegralFieldIsomorphism : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; (R ≃+* S) × NumberField.RingOfIntegers R
noncomputable abbrev JBIntegralFieldIsomorphismProperty (x : JBIntegralFieldIsomorphism) : Prop := by
  rcases x with ⟨R,r,S,s,f,x⟩
  exact let e := NumberField.RingOfIntegers.mapRingEquiv f; e.symm (e x) = x
/-- a field map and an integral element -/
abbrev JBIntegralFieldMap : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; (R →+* S) × NumberField.RingOfIntegers R
noncomputable abbrev JBIntegralFieldMapProperty (x : JBIntegralFieldMap) : Prop := by
  rcases x with ⟨R,r,S,s,f,x⟩
  exact (NumberField.RingOfIntegers.mapRingHom f x).val = f x.val
/-- an integral rational number -/
abbrev JBIntegralRationalComparison : Type _ := NumberField.RingOfIntegers ℚ
noncomputable abbrev JBIntegralRationalComparisonProperty (x : JBIntegralRationalComparison) : Prop := by
  let x0 := x
  exact let e := Rat.ringOfIntegersEquiv; e.symm (e x0) = x0
/-- a field extension isomorphism and an integral element -/
abbrev JBIntegralAlgebraIsomorphism : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ K : Type, Σ k : Field K, letI := k; Σ u : Algebra K R, letI := u; Σ v : Algebra K S, letI := v; (R ≃ₐ[K] S) × NumberField.RingOfIntegers R
noncomputable abbrev JBIntegralAlgebraIsomorphismProperty (x : JBIntegralAlgebraIsomorphism) : Prop := by
  rcases x with ⟨R,r,S,s,K,k,u,v,f,x⟩
  exact let e := NumberField.RingOfIntegers.mapAlgEquiv f; e.symm (e x) = x
/-- a field extension map and an integral element -/
abbrev JBIntegralAlgebraMap : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ K : Type, Σ k : Field K, letI := k; Σ u : Algebra K R, letI := u; Σ v : Algebra K S, letI := v; (R →ₐ[K] S) × NumberField.RingOfIntegers R
noncomputable abbrev JBIntegralAlgebraMapProperty (x : JBIntegralAlgebraMap) : Prop := by
  rcases x with ⟨R,r,S,s,K,k,u,v,f,x⟩
  exact (NumberField.RingOfIntegers.mapAlgHom f x).val = f x.val
/-- an integral valued map on natural numbers and an argument -/
abbrev JBIntegralRestriction0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ f : ℕ → R, PLift (∀ x, IsIntegral ℤ (f x)) × ℕ
noncomputable abbrev JBIntegralRestriction0Property (x : JBIntegralRestriction0) : Prop := by
  rcases x with ⟨R,r,f,⟨h⟩,x⟩
  exact (NumberField.RingOfIntegers.restrict f h x).val = f x
/-- an integral valued map on natural numbers and an argument -/
abbrev JBIntegralRestriction1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ f : ℕ →+ R, PLift (∀ x, IsIntegral ℤ (f x)) × ℕ
noncomputable abbrev JBIntegralRestriction1Property (x : JBIntegralRestriction1) : Prop := by
  rcases x with ⟨R,r,f,⟨h⟩,x⟩
  exact (NumberField.RingOfIntegers.restrict_addMonoidHom f h x).val = f x
/-- an integral valued map on natural numbers and an argument -/
abbrev JBIntegralRestriction2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ f : ℕ →* R, PLift (∀ x, IsIntegral ℤ (f x)) × ℕ
noncomputable abbrev JBIntegralRestriction2Property (x : JBIntegralRestriction2) : Prop := by
  rcases x with ⟨R,r,f,⟨h⟩,x⟩
  exact (NumberField.RingOfIntegers.restrict_monoidHom f h x).val = f x
/-- an integer in a number field -/
abbrev JBNumberFieldIntegerCoordinates : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.RingOfIntegers R
noncomputable abbrev JBNumberFieldIntegerCoordinatesProperty (x : JBNumberFieldIntegerCoordinates) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := (NumberField.RingOfIntegers.basis R).repr; e.symm (e x) = x
/-- an integral closure and an algebraic integer -/
abbrev JBIntegerClosureModel : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ A : Type, Σ m : CommRing A, letI := m; Σ u : Algebra A R, letI := u; PLift (IsIntegralClosure A ℤ R) × NumberField.RingOfIntegers R
noncomputable abbrev JBIntegerClosureModelProperty (x : JBIntegerClosureModel) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,A,m,u,⟨h⟩,x⟩
  exact let e := NumberField.RingOfIntegers.equiv (K := R) A; e.symm (e x) = x
/-- two elements of a completion at an infinite place -/
abbrev JBLocalAdeleRing0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, (v.Completion) × (v.Completion)
noncomputable abbrev JBLocalAdeleRing0Property (x : JBLocalAdeleRing0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.AdeleRing.ofCompletion (NumberField.RingOfIntegers R) R v; f (x*y) = f x * f y
/-- two units of a completion at an infinite place -/
abbrev JBLocalIdeleGroup0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, (v.Completion)ˣ × (v.Completion)ˣ
noncomputable abbrev JBLocalIdeleGroup0Property (x : JBLocalIdeleGroup0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.IdeleGroup.ofCompletion (NumberField.RingOfIntegers R) R v; f (x*y) = f x * f y
/-- two units of a completion at an infinite place -/
abbrev JBLocalIdeleClassGroup0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, (v.Completion)ˣ × (v.Completion)ˣ
noncomputable abbrev JBLocalIdeleClassGroup0Property (x : JBLocalIdeleClassGroup0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.IdeleClassGroup.ofCompletion (NumberField.RingOfIntegers R) R v; f (x*y) = f x * f y
/-- two elements of a completion at an infinite place -/
abbrev JBLocalInfiniteAdeleRing0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, (v.Completion) × (v.Completion)
noncomputable abbrev JBLocalInfiniteAdeleRing0Property (x : JBLocalInfiniteAdeleRing0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.InfiniteAdeleRing.ofCompletion v; f (x*y) = f x * f y
/-- two elements of a completion at a finite place -/
abbrev JBLocalAdeleRing1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers R), (v.adicCompletion R) × (v.adicCompletion R)
noncomputable abbrev JBLocalAdeleRing1Property (x : JBLocalAdeleRing1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.AdeleRing.ofAdicCompletion (NumberField.RingOfIntegers R) R v; f (x*y) = f x * f y
/-- two units of a completion at a finite place -/
abbrev JBLocalIdeleGroup1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers R), (v.adicCompletion R)ˣ × (v.adicCompletion R)ˣ
noncomputable abbrev JBLocalIdeleGroup1Property (x : JBLocalIdeleGroup1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.IdeleGroup.ofAdicCompletion (NumberField.RingOfIntegers R) R v; f (x*y) = f x * f y
/-- two units of a completion at a finite place -/
abbrev JBLocalIdeleClassGroup1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers R), (v.adicCompletion R)ˣ × (v.adicCompletion R)ˣ
noncomputable abbrev JBLocalIdeleClassGroup1Property (x : JBLocalIdeleClassGroup1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.IdeleClassGroup.ofAdicCompletion (NumberField.RingOfIntegers R) R v; f (x*y) = f x * f y
/-- an archimedean adele -/
abbrev JBInfiniteAdeleCoordinates : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.InfiniteAdeleRing R
noncomputable abbrev JBInfiniteAdeleCoordinatesProperty (x : JBInfiniteAdeleCoordinates) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace R; e.symm (e x) = x
/-- a finite place of a number field -/
abbrev JBFinitePrimeCorrespondence : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.FinitePlace R
noncomputable abbrev JBFinitePrimeCorrespondenceProperty (x : JBFinitePrimeCorrespondence) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.FinitePlace.equivHeightOneSpectrum (K := R); e.symm (e x) = x
/-- a nonzero element of a number field -/
abbrev JBPrincipalIdele : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Rˣ
noncomputable abbrev JBPrincipalIdeleProperty (x : JBPrincipalIdele) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact NumberField.IdeleGroup.unitEmbedding (NumberField.RingOfIntegers R) R x ∈ NumberField.IdeleGroup.principalSubgroup (NumberField.RingOfIntegers R) R
/-- an element of the completion at an infinite place -/
abbrev JBInfinitePlaceModel0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, v.Completion
noncomputable abbrev JBInfinitePlaceModel0Property (x : JBInfinitePlaceModel0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x⟩
  exact let e := NumberField.InfinitePlace.Completion.equivCompletion v; e.symm (e x) = x
/-- an element of the completion at an infinite place -/
abbrev JBInfinitePlaceModel1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, v.Completion
noncomputable abbrev JBInfinitePlaceModel1Property (x : JBInfinitePlaceModel1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x⟩
  exact let e := NumberField.InfinitePlace.Completion.equiv v; e.symm (e x) = x
/-- an element of the completion at an infinite place -/
abbrev JBInfinitePlaceModel2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, v.Completion
noncomputable abbrev JBInfinitePlaceModel2Property (x : JBInfinitePlaceModel2) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x⟩
  exact let e := NumberField.InfinitePlace.Completion.isometryEquivCompletion v; e.symm (e x) = x
/-- an element of the completion at a real place -/
abbrev JBArchimedeanReal0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, PLift v.IsReal × v.Completion
noncomputable abbrev JBArchimedeanReal0Property (x : JBArchimedeanReal0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact let e := NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv; e.symm (e x) = x
/-- an element of the completion at a real place -/
abbrev JBArchimedeanReal1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, PLift v.IsReal × v.Completion
noncomputable abbrev JBArchimedeanReal1Property (x : JBArchimedeanReal1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact let e := NumberField.InfinitePlace.Completion.isometryEquivRealOfIsReal hv; e.symm (e x) = x
/-- two elements in a real completion -/
abbrev JBPlaceSumReal : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, PLift v.IsReal × v.Completion × v.Completion
noncomputable abbrev JBPlaceSumRealProperty (x : JBPlaceSumReal) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,⟨hv⟩,x,y⟩
  exact let f := NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv; f (x+y) = f x + f y
/-- an element of the completion at a complex place -/
abbrev JBArchimedeanComplex0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, PLift v.IsComplex × v.Completion
noncomputable abbrev JBArchimedeanComplex0Property (x : JBArchimedeanComplex0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact let e := NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv; e.symm (e x) = x
/-- an element of the completion at a complex place -/
abbrev JBArchimedeanComplex1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, PLift v.IsComplex × v.Completion
noncomputable abbrev JBArchimedeanComplex1Property (x : JBArchimedeanComplex1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,⟨hv⟩,x⟩
  exact let e := NumberField.InfinitePlace.Completion.isometryEquivComplexOfIsComplex hv; e.symm (e x) = x
/-- two elements in an archimedean completion -/
abbrev JBPlaceSumComplex : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ v : NumberField.InfinitePlace R, v.Completion × v.Completion
noncomputable abbrev JBPlaceSumComplexProperty (x : JBPlaceSumComplex) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,v,x,y⟩
  exact let f := NumberField.InfinitePlace.Completion.extensionEmbedding v; f (x+y) = f x + f y
/-- a real place of a number field -/
abbrev JBArchRealEmbeddings : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; {v : NumberField.InfinitePlace R // v.IsReal}
noncomputable abbrev JBArchRealEmbeddingsProperty (x : JBArchRealEmbeddings) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := NumberField.InfinitePlace.mkReal (K := R); e (e.symm x) = x
/-- a nonreal embedding of a number field -/
abbrev JBArchComplexPlaces : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; {f : R →+* ℂ // ¬NumberField.ComplexEmbedding.IsReal f}
noncomputable abbrev JBArchComplexPlacesProperty (x : JBArchComplexPlaces) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,f⟩
  exact (NumberField.InfinitePlace.mkComplex f).val = NumberField.InfinitePlace.mk f.val
/-- an infinite place of the base of a Galois extension -/
abbrev JBArchGaloisOrbits : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ g : PLift (IsGalois R S), letI := g.down; NumberField.InfinitePlace R
noncomputable abbrev JBArchGaloisOrbitsProperty (x : JBArchGaloisOrbits) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨g⟩,x⟩
  exact let e := NumberField.InfinitePlace.orbitRelEquiv (k := R) (K := S); e (e.symm x) = x
/-- a vector in the archimedean embedding space -/
abbrev JBEmbeddingCoordinates0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; ((R →+* ℂ) → ℂ)
noncomputable abbrev JBEmbeddingCoordinates0Property (x : JBEmbeddingCoordinates0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := (NumberField.canonicalEmbedding.latticeBasis R).repr; e.symm (e x) = x
/-- a vector in the archimedean embedding space -/
abbrev JBEmbeddingCoordinates1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.mixedSpace R
noncomputable abbrev JBEmbeddingCoordinates1Property (x : JBEmbeddingCoordinates1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := (NumberField.mixedEmbedding.stdBasis R).repr; e.symm (e x) = x
/-- a vector in the archimedean embedding space -/
abbrev JBEmbeddingCoordinates2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; NumberField.mixedEmbedding.mixedSpace R
noncomputable abbrev JBEmbeddingCoordinates2Property (x : JBEmbeddingCoordinates2) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,x⟩
  exact let e := (NumberField.mixedEmbedding.latticeBasis R).repr; e.symm (e x) = x
/-- a fractional ideal and a vector in its coordinate space -/
abbrev JBFractionalIdealCoordinates0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; Σ I : FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers R)) R, ↥I
noncomputable abbrev JBFractionalIdealCoordinates0Property (x : JBFractionalIdealCoordinates0) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,I,x⟩
  exact let e := (NumberField.fractionalIdealBasis R I).repr; e.symm (e x) = x
/-- a fractional ideal and a vector in its coordinate space -/
abbrev JBFractionalIdealCoordinates1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers R)) R)ˣ × R
noncomputable abbrev JBFractionalIdealCoordinates1Property (x : JBFractionalIdealCoordinates1) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,I,x⟩
  exact let e := (NumberField.basisOfFractionalIdeal R I).repr; e.symm (e x) = x
/-- a fractional ideal and a vector in its coordinate space -/
abbrev JBFractionalIdealCoordinates2 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ a : PLift (NumberField R), letI := a.down; (FractionalIdeal (nonZeroDivisors (NumberField.RingOfIntegers R)) R)ˣ × NumberField.mixedEmbedding.mixedSpace R
noncomputable abbrev JBFractionalIdealCoordinates2Property (x : JBFractionalIdealCoordinates2) : Prop := by
  rcases x with ⟨R,r,⟨a⟩,I,x⟩
  exact let e := (NumberField.mixedEmbedding.fractionalIdealLatticeBasis R I).repr; e.symm (e x) = x
/-- Hahn base coordinate. -/
noncomputable abbrev HahnBaseCoordinate (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type 1 :=
  Σ d : HahnSeedData X, letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; (HahnEmbedding.ArchimedeanStrata.baseDomain d.seed.toArchimedeanStrata) × FiniteArchimedeanClass X
/-- Hahn seed scalar. -/
noncomputable abbrev HahnSeedScalar (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type 1 :=
  Σ d : HahnSeedData X, d.R
noncomputable abbrev HahnBaseDirect {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnBaseCoordinate X) : HahnSeedScalar X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; ⟨d, HahnEmbedding.Seed.hahnCoeff d.seed x.2.1 x.2.2⟩
noncomputable abbrev HahnBaseSeries {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnBaseCoordinate X) : HahnSeedScalar X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; ⟨d, (ofLex ((HahnEmbedding.Seed.baseEmbedding d.seed).toFun x.2.1)).coeff x.2.2⟩
noncomputable abbrev HahnBaseStratum {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnBaseCoordinate X) : HahnSeedScalar X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; ⟨d, HahnEmbedding.Seed.coeff' d.seed x.2.2 (DirectSum.decompose (HahnEmbedding.ArchimedeanStrata.stratum' d.seed.toArchimedeanStrata) x.2.1 x.2.2)⟩
/-- Hahn extension datum. -/
noncomputable abbrev HahnExtensionInput (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type 1 :=
  Σ d : HahnSeedData X, letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; PLift (IsOrderedAddMonoid d.R ∧ Archimedean d.R) × (Σ f : HahnEmbedding.Partial d.seed, {y : X // y ∉ f.val.domain})
noncomputable abbrev HahnExtensionDomain {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnExtensionInput X) : Set X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; letI := x.2.1.down.left; letI := x.2.1.down.right; let f := x.2.2.1; let y := x.2.2.2; ((HahnEmbedding.Partial.extend f y.property).val.domain : Set X)
noncomputable abbrev HahnExtensionMap {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnExtensionInput X) : Set X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; letI := x.2.1.down.left; letI := x.2.1.down.right; let f := x.2.2.1; let y := x.2.2.2; ((HahnEmbedding.Partial.extendFun f y.property).domain : Set X)
/-- Hahn seed series. -/
noncomputable abbrev HahnSeedSeries (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type 1 :=
  Σ d : HahnSeedData X, letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; Lex (HahnSeries (FiniteArchimedeanClass X) d.R)
noncomputable abbrev HahnExtensionEval {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnExtensionInput X) : HahnSeedSeries X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; letI := x.2.1.down.left; letI := x.2.1.down.right; let f := x.2.2.1; let y := x.2.2.2; ⟨d, HahnEmbedding.Partial.eval f y.val⟩
noncomputable abbrev HahnExtensionCoeff {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnExtensionInput X) : HahnSeedSeries X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; letI := x.2.1.down.left; letI := x.2.1.down.right; let f := x.2.2.1; let y := x.2.2.2; ⟨d, toLex { coeff := HahnEmbedding.Partial.evalCoeff f y.val, isPWO_support' := (f.isWF_support_evalCoeff y.val).isPWO }⟩
/-- Directed hahn system. -/
noncomputable abbrev HahnDirectedSystem (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type 1 :=
  Σ d : HahnSeedData X, letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; PLift (IsOrderedAddMonoid d.R) × {c : Set (HahnEmbedding.Partial d.seed) // c.Nonempty ∧ DirectedOn (· ≤ ·) c}
noncomputable abbrev HahnDirectedDomain {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnDirectedSystem X) : Set X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; letI := x.2.1.down; let c := x.2.2; ((HahnEmbedding.Partial.sSup c.property.left c.property.right).val.domain : Set X)
noncomputable abbrev HahnDirectedMap {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnDirectedSystem X) : Set X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; letI := x.2.1.down; let c := x.2.2; ((HahnEmbedding.Partial.sSupFun c.property.right).domain : Set X)
/-- Marked partial hahn embedding. -/
noncomputable abbrev HahnKnownPoint (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type 1 :=
  Σ d : HahnSeedData X, letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; Σ f : HahnEmbedding.Partial d.seed, f.val.domain
noncomputable abbrev HahnKnownOrder {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnKnownPoint X) : Set X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; {z | ∃ h : z ∈ x.2.1.val.domain, (HahnEmbedding.Partial.toOrderAddMonoidHom x.2.1) ⟨z,h⟩ = (HahnEmbedding.Partial.toOrderAddMonoidHom x.2.1) x.2.2}
noncomputable abbrev HahnKnownLinear {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : HahnKnownPoint X) : Set X := let d := x.1; letI := d.ringK; letI := d.orderK; letI := d.ordRing; letI := d.arch; letI := d.moduleX; letI := d.ordered; letI := d.addR; letI := d.orderR; letI := d.moduleR; {z | ∃ h : z ∈ x.2.1.val.domain, (x.2.1.val.toFun) ⟨z,h⟩ = (x.2.1.val.toFun) x.2.2}
/-- Positive linear endomorphism. -/
noncomputable abbrev MonotoneLinearEnd (R M : Type) [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module R M] : Type :=
  PositiveLinearMap R M M
noncomputable abbrev PositiveMapEvaluation {M R : Type} [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module R M] (f : MonotoneLinearEnd R M) (x : M) : M := f x
noncomputable abbrev PositiveMapFromCone {M R : Type} [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module R M] (f : MonotoneLinearEnd R M) : MonotoneLinearEnd R M := PositiveLinearMap.mk₀ f.toLinearMap (fun x hx => by simpa using f.monotone hx)
noncomputable abbrev PositiveMapSquare {M R : Type} [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module R M] (f : MonotoneLinearEnd R M) : MonotoneLinearEnd R M := PositiveLinearMap.comp f f
noncomputable abbrev PositiveMapId {M R : Type} [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module R M] (f : MonotoneLinearEnd R M) : MonotoneLinearEnd R M := PositiveLinearMap.comp f (PositiveLinearMap.id R M)
noncomputable abbrev PositiveMapOrder {M R : Type} [Ring R] [AddCommGroup M] [LinearOrder M] [IsOrderedAddMonoid M] [Module R M] (f : MonotoneLinearEnd R M) : M → M := (PositiveLinearMap.toOrderHom f).comp f.toOrderHom
/-- Nonnegative cone member. -/
noncomputable abbrev NonnegativeFieldMember (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Type :=
  Nonneg K
/-- Nonnegative cone unit. -/
noncomputable abbrev NonnegativeFieldUnit (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K] : Type :=
  (Nonneg K)ˣ
noncomputable abbrev NonnegativePartValue {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) : NonnegativeFieldMember K := Nonneg.toNonneg x
noncomputable abbrev NonnegativeConeAdd {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : NonnegativeFieldMember K) : K := Nonneg.coeAddMonoidHom x
noncomputable abbrev NonnegativeConeRing {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : NonnegativeFieldMember K) : K := Nonneg.coeRingHom x
noncomputable abbrev NonnegativeUnitValue {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : NonnegativeFieldUnit K) : K := (Nonneg.unitsEquivPos K x).val
noncomputable abbrev NonnegativeUnitMember {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : NonnegativeFieldUnit K) : NonnegativeFieldMember K := x.val
noncomputable abbrev RingConeTranslate {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) : Set K := {y | y - x ∈ RingCone.nonneg K}
noncomputable abbrev RingConeAddTranslate {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x : K) : Set K := {y | y - x ∈ RingCone.toAddGroupCone (RingCone.nonneg K)}
noncomputable abbrev AddConeTranslate {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) : Set X := {y | y - x ∈ AddGroupCone.nonneg X}
noncomputable abbrev MulConeTranslate {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : X) : Set X := {y | y / x ∈ GroupCone.oneLE X}
noncomputable abbrev MulConeUpperRay {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : X) : Set X := Set.Ici x
noncomputable abbrev AddConeUpperRay {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : X) : Set X := Set.Ici x
/-- Nonempty archimedean upper set. -/
noncomputable abbrev MulNonemptyArchUpper (X : Type) [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] : Type :=
  {s : UpperSet (MulArchimedeanClass X) // s ≠ ⊤}
noncomputable abbrev MulArchSemigroup {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulNonemptyArchUpper X) : Set X := (MulArchimedeanClass.subsemigroup x.val : Set X)
noncomputable abbrev MulArchGroup {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulNonemptyArchUpper X) : Set X := (MulArchimedeanClass.subgroup x.val : Set X)
/-- Finite class upper set. -/
noncomputable abbrev MulFiniteArchUpper (X : Type) [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] : Type :=
  UpperSet (FiniteMulArchimedeanClass X)
noncomputable abbrev MulArchFinite {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulFiniteArchUpper X) : Set X := (FiniteMulArchimedeanClass.subgroup x : Set X)
noncomputable abbrev MulArchExtend {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulFiniteArchUpper X) : Set X := (MulArchimedeanClass.subsemigroup (FiniteMulArchimedeanClass.toUpperSetMulArchimedeanClass x) : Set X)
/-- Nonempty additive archimedean upper set. -/
noncomputable abbrev AddNonemptyArchUpper (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type :=
  {s : UpperSet (ArchimedeanClass X) // s ≠ ⊤}
noncomputable abbrev AddArchSemigroup {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddNonemptyArchUpper X) : Set X := (ArchimedeanClass.subsemigroup x.val : Set X)
noncomputable abbrev AddArchGroup {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddNonemptyArchUpper X) : Set X := (ArchimedeanClass.addSubgroup x.val : Set X)
/-- Finite additive class upper set. -/
noncomputable abbrev AddFiniteArchUpper (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type :=
  UpperSet (FiniteArchimedeanClass X)
noncomputable abbrev AddArchFinite {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddFiniteArchUpper X) : Set X := (FiniteArchimedeanClass.addSubgroup x : Set X)
noncomputable abbrev AddArchExtend {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddFiniteArchUpper X) : Set X := (ArchimedeanClass.subsemigroup (FiniteArchimedeanClass.toUpperSetAddArchimedeanClass x) : Set X)
/-- Marked monotone multiplicative endomorphism. -/
noncomputable abbrev MulMarkedArchEndomorphism (X : Type) [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] : Type :=
  OrderMonoidHom X X × X
noncomputable abbrev MulArchImage {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulMarkedArchEndomorphism X) : Set X := {y | MulArchimedeanClass.mk y = MulArchimedeanClass.mk (x.1 x.2)}
noncomputable abbrev MulArchInduced {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulMarkedArchEndomorphism X) : Set X := {y | MulArchimedeanClass.mk y = MulArchimedeanClass.orderHom x.1 (MulArchimedeanClass.mk x.2)}
noncomputable abbrev MulArchOrdered {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulMarkedArchEndomorphism X) : Set X := {y | MulArchimedeanClass.mk y = MulArchimedeanClass.mk (MulArchimedeanOrder.val (MulArchimedeanOrder.orderHom x.1 (MulArchimedeanOrder.of x.2)))}
noncomputable abbrev MulArchTop {X : Type} [CommGroup X] [LinearOrder X] [IsOrderedCommGroupOf X] (x : MulMarkedArchEndomorphism X) : Set X := {y | (FiniteMulArchimedeanClass.withTopOrderIso X).symm (MulArchimedeanClass.mk y) = (FiniteMulArchimedeanClass.withTopOrderIso X).symm (MulArchimedeanClass.mk (x.1 x.2))}
/-- Marked monotone additive endomorphism. -/
noncomputable abbrev AddMarkedArchEndomorphism (X : Type) [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] : Type :=
  OrderAddMonoidHom X X × X
noncomputable abbrev AddArchImage {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddMarkedArchEndomorphism X) : Set X := {y | ArchimedeanClass.mk y = ArchimedeanClass.mk (x.1 x.2)}
noncomputable abbrev AddArchInduced {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddMarkedArchEndomorphism X) : Set X := {y | ArchimedeanClass.mk y = ArchimedeanClass.orderHom x.1 (ArchimedeanClass.mk x.2)}
noncomputable abbrev AddArchOrdered {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddMarkedArchEndomorphism X) : Set X := {y | ArchimedeanClass.mk y = ArchimedeanClass.mk (ArchimedeanOrder.val (ArchimedeanOrder.orderHom x.1 (ArchimedeanOrder.of x.2)))}
noncomputable abbrev AddArchTop {X : Type} [AddCommGroup X] [LinearOrder X] [IsOrderedAddMonoid X] (x : AddMarkedArchEndomorphism X) : Set X := {y | (FiniteArchimedeanClass.withTopOrderIso X).symm (ArchimedeanClass.mk y) = (FiniteArchimedeanClass.withTopOrderIso X).symm (ArchimedeanClass.mk (x.1 x.2))}
/-- Vertex composition input. -/
noncomputable abbrev DoubleVertexInput (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ Γ Δ : PartOrd.{0}, Σ N : ModuleCat.{0} R, HVertexOperator Γ R N M × HVertexOperator Δ R M N × Γ × Δ × M
noncomputable abbrev DoubleVertexCompose {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : DoubleVertexInput R M) : M := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let i := x.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.1; let m := x.2.2.2.2.2.2.2; HVertexOperator.coeff (HVertexOperator.comp f g) (toLex (j,i)) m
noncomputable abbrev DoubleVertexIterated {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : DoubleVertexInput R M) : M := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let i := x.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.1; let m := x.2.2.2.2.2.2.2; ((HVertexOperator.compHahnSeries f g m).coeff j).coeff i
noncomputable abbrev DoubleVertexSeparate {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : DoubleVertexInput R M) : M := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let i := x.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.1; let m := x.2.2.2.2.2.2.2; f.coeff i (g.coeff j m)
noncomputable abbrev DoubleVertexRecover {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : DoubleVertexInput R M) : M := let f := x.2.2.2.1; let g := x.2.2.2.2.1; let i := x.2.2.2.2.2.1; let j := x.2.2.2.2.2.2.1; let m := x.2.2.2.2.2.2.2; (HVertexOperator.of_coeff f.coeff f.coeff_isPWOsupport).coeff i (g.coeff j m)
/-- Vertex mode input. -/
noncomputable abbrev NormalizedVertexInput (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  VertexOperator R M × ℤ × M
noncomputable abbrev VertexInputMode {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : NormalizedVertexInput R M) : M := VertexOperator.ncoeff x.1 x.2.1 x.2.2
noncomputable abbrev VertexInputShift {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : NormalizedVertexInput R M) : M := HVertexOperator.coeff x.1 (-x.2.1 - 1) x.2.2
/-- Vertex coefficient datum. -/
noncomputable abbrev VertexModeCoefficients (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  {f : ℤ → Module.End R M // ∀ x, BddBelow (Function.support fun i => f i x)} × ℤ × M
noncomputable abbrev VertexInputGiven {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : VertexModeCoefficients R M) : M := x.1.val (-x.2.1 - 1) x.2.2
noncomputable abbrev VertexInputFromData {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : VertexModeCoefficients R M) : M := VertexOperator.ncoeff (VertexOperator.of_coeff x.1.val x.1.property) x.2.1 x.2.2
/-- Marked cokernel generator. -/
noncomputable abbrev PresentedCokernelGenerator (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : CokernelLiftData R M, d.pres.G
/-- Presented cokernel class. -/
noncomputable abbrev PresentedCokernelClass (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : CokernelLiftData R M, letI := d.addN; letI := d.modN; M ⧸ LinearMap.range d.map
noncomputable abbrev PresentedCokerGenerator {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : PresentedCokernelGenerator R M) : PresentedCokernelClass R M := let d := x.1; letI := d.addN; letI := d.modN; ⟨d, (Module.Presentation.cokernel d.pres d.lifts d.spans).var x.2⟩
noncomputable abbrev PresentedCokerSolution {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : PresentedCokernelGenerator R M) : PresentedCokernelClass R M := let d := x.1; letI := d.addN; letI := d.modN; ⟨d, (Module.Presentation.cokernelSolution d.pres d.lifts).var x.2⟩
noncomputable abbrev PresentedCokerQuotient {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : PresentedCokernelGenerator R M) : PresentedCokernelClass R M := let d := x.1; letI := d.addN; letI := d.modN; ⟨d, (LinearMap.range d.map).mkQ (d.pres.var x.2)⟩
/-- Presented exact sequence. -/
noncomputable abbrev ExactCokernelComparison (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ d : CokernelLiftData R M, letI := d.addN; letI := d.modN; Σ N : ModuleCat.{0} R, {g : M →ₗ[R] N // Function.Exact d.map g ∧ Function.Surjective g}
noncomputable abbrev PresentedCokerRelations {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ExactCokernelComparison R M) : ModuleRelationsData R := let d := x.1; letI := d.addN; letI := d.modN; Module.Presentation.cokernelRelations d.pres d.lifts
noncomputable abbrev PresentedExactRelations {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ExactCokernelComparison R M) : ModuleRelationsData R := let d := x.1; letI := d.addN; letI := d.modN; (Module.Presentation.ofExact d.pres d.lifts x.2.2.property.1 x.2.2.property.2 d.spans).toRelations
/-- Placed module generator. -/
noncomputable abbrev PlacedModuleGenerator (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ p : ModulePresentationData R M, Σ I : Type, I × p.G
noncomputable abbrev PlacementFinsupp {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : PlacedModuleGenerator R M) : M := let p := x.1; let I := x.2.1; letI := Classical.typeDecidableEq I; let i := x.2.2.1; let g := x.2.2.2; letI := Classical.typeDecidableEq M; (Module.Presentation.finsupp p I).var ⟨i,g⟩ i
noncomputable abbrev PlacementDirectSum {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : PlacedModuleGenerator R M) : M := let p := x.1; let I := x.2.1; letI := Classical.typeDecidableEq I; let i := x.2.2.1; let g := x.2.2.2; (Module.Presentation.directSum (fun _ : I => p)).var ⟨i,g⟩ i
noncomputable abbrev PlacementSingle {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : PlacedModuleGenerator R M) : M := let p := x.1; let I := x.2.1; letI := Classical.typeDecidableEq I; let i := x.2.2.1; let g := x.2.2.2; Finsupp.single i (p.var g) i
/-- Marked generator assignment. -/
noncomputable abbrev MarkedFreeAssignment (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ I : Type, I × (I → M)
noncomputable abbrev FreeAssignmentValue {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : MarkedFreeAssignment R M) : M := x.2.2 x.2.1
noncomputable abbrev FreeAssignmentCore {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : MarkedFreeAssignment R M) : M := let p : Module.Presentation.{0,0} R (x.1 →₀ R) := Module.presentationFinsupp R x.1; let y : p.toRelations.Solution M := { var := x.2.2, linearCombination_var_relation := fun i => PEmpty.elim i }; letI : IsEmpty p.R := ⟨fun i => PEmpty.elim i⟩; (Module.Relations.solutionFinsupp.isPresentationCore p.toRelations).desc y ((Module.Relations.solutionFinsupp p.toRelations).var x.2.1)
noncomputable abbrev FreeAssignmentDesc {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : MarkedFreeAssignment R M) : M := let p : Module.Presentation.{0,0} R (x.1 →₀ R) := Module.presentationFinsupp R x.1; let y : p.toRelations.Solution M := { var := x.2.2, linearCombination_var_relation := fun i => PEmpty.elim i }; p.toIsPresentation.desc y (p.var x.2.1)
/-- Marked tautological solution. -/
noncomputable abbrev MarkedModuleSolution (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  (Module.Presentation.tautologicalRelations R M).Solution M × M
noncomputable abbrev MarkedTautologicalSolution {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : MarkedModuleSolution R M) : M := x.1.var x.2
noncomputable abbrev MarkedTautologicalMap {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : MarkedModuleSolution R M) : M := Module.Presentation.tautologicalRelationsSolutionEquiv x.1 x.2
noncomputable abbrev MarkedTautologicalDesc {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : MarkedModuleSolution R M) : M := (Module.Presentation.tautologicalSolutionIsPresentationCore R M).desc x.1 x.2
/-- Scaled presentation generator. -/
noncomputable abbrev ScalarPresentedGenerator (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ p : ModulePresentationData R M, R × p.G
noncomputable abbrev MarkedPresentationScale {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ScalarPresentedGenerator R M) : M := x.2.1 • x.1.var x.2.2
noncomputable abbrev MarkedPresentationTransfer {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ScalarPresentedGenerator R M) : M := (Module.Presentation.tautological R M).var (x.2.1 • x.1.var x.2.2)
noncomputable abbrev MarkedPresentationTensor {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ScalarPresentedGenerator R M) : M := TensorProduct.lid R M ((Module.Presentation.tensor (Module.Presentation.tautological R R) x.1).var (x.2.1,x.2.2))
/-- Module localization lift input. -/
noncomputable abbrev ModuleLiftFraction (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ S : Submonoid R, PLift (∀ s : S, IsUnit (algebraMap R (Module.End R M) s)) × (Σ N : ModuleCat.{0} R, (N →ₗ[R] M) × N × S)
noncomputable abbrev ModuleLiftLinear {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLiftFraction R M) : M := let S := x.1; let h := x.2.1.down; let g := x.2.2.2.1; let m := x.2.2.2.2.1; let z := x.2.2.2.2.2; LocalizedModule.lift S g h (LocalizedModule.mk m z)
noncomputable abbrev ModuleLiftFunction {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLiftFraction R M) : M := let S := x.1; let h := x.2.1.down; let g := x.2.2.2.1; let m := x.2.2.2.2.1; let z := x.2.2.2.2.2; LocalizedModule.lift' S g h (LocalizedModule.mk m z)
noncomputable abbrev ModuleLiftUnit {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLiftFraction R M) : M := let h := x.2.1.down; let g := x.2.2.2.1; let m := x.2.2.2.2.1; let z := x.2.2.2.2.2; (h z).unit⁻¹.val (g m)
noncomputable abbrev ModuleLiftDivide {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleLiftFraction R M) : M := let S := x.1; let h := x.2.1.down; let g := x.2.2.2.1; let m := x.2.2.2.2.1; let z := x.2.2.2.2.2; LocalizedModule.lift S g h (LocalizedModule.divBy z (LocalizedModule.mk m (1 : S)))
/-- Submodule saturation datum. -/
noncomputable abbrev ModuleSaturationInput (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Submonoid R × Submodule R M
noncomputable abbrev SaturationCarrier {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleSaturationInput R M) : Set M := let S := x.1; let U := x.2; let f := LocalizedModule.mkLinearMap S M; {m | f m ∈ Submodule.localized S U}
noncomputable abbrev SaturationFrame {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleSaturationInput R M) : Set M := let S := x.1; let U := x.2; let f := LocalizedModule.mkLinearMap S M; {m | f m ∈ Submodule.localized'FrameHom (Localization S) S f U}
noncomputable abbrev SaturationRestrict {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleSaturationInput R M) : Set M := let S := x.1; let U := x.2; let f := LocalizedModule.mkLinearMap S M; {m | f m ∈ Submodule.localized₀FrameHom S f U}
/-- Compatible fraction assignment. -/
noncomputable abbrev ModuleFractionAssignment (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Σ S : Submonoid R, {f : M × S → M // ∀ p q, p ≈ q → f p = f q} × M × S
noncomputable abbrev ModuleFractionDirect {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleFractionAssignment R M) : M := let f := x.2.1; let z := x.2.2; f.val z
noncomputable abbrev ModuleFractionDescend {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleFractionAssignment R M) : M := let f := x.2.1; let z := x.2.2; LocalizedModule.liftOn (LocalizedModule.mk z.1 z.2) f.val f.property
/-- Submodule localization input. -/
noncomputable abbrev SubmoduleLocalizationInput (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Σ _ : Submonoid R, Σ U : Submodule R M, U
/-- Localized submodule element. -/
noncomputable abbrev SubmoduleCanonicalFraction (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Σ S : Submonoid R, Σ U : Submodule R M, LocalizedModule S U
noncomputable abbrev LocalizedSubDirect {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SubmoduleLocalizationInput R M) : SubmoduleCanonicalFraction R M := let S := x.1; let U := x.2.1; let z := x.2.2; ⟨S, U, LocalizedModule.mkLinearMap S U z⟩
noncomputable abbrev LocalizedSubTransfer {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SubmoduleLocalizationInput R M) : SubmoduleCanonicalFraction R M := let S := x.1; let U := x.2.1; let z := x.2.2; ⟨S, U, Submodule.localizedEquiv S U (Submodule.toLocalized S U z)⟩
/-- Quotient module localization input. -/
noncomputable abbrev QuotientLocalizationInput (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Σ _ : Submonoid R, Σ U : Submodule R M, (M ⧸ U)
/-- Localized quotient module element. -/
noncomputable abbrev QuotientCanonicalFraction (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  Σ S : Submonoid R, Σ U : Submodule R M, LocalizedModule S (M ⧸ U)
noncomputable abbrev LocalizedQuotDirect {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : QuotientLocalizationInput R M) : QuotientCanonicalFraction R M := let S := x.1; let U := x.2.1; let z := x.2.2; ⟨S, U, LocalizedModule.mkLinearMap S (M ⧸ U) z⟩
noncomputable abbrev LocalizedQuotTransfer {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : QuotientLocalizationInput R M) : QuotientCanonicalFraction R M := let S := x.1; let U := x.2.1; let z := x.2.2; ⟨S, U, localizedQuotientEquiv S U (Submodule.toLocalizedQuotient S U z)⟩
/-- Scalar one unit. -/
noncomputable abbrev ScalarOneUnit (R A : Type) [CommRing R] [NonUnitalRing A] [Module R A] [JANonUnitalAlgebra R A] : Type :=
  ↥(Unitization.unitsFstOne R A)
noncomputable abbrev ScalarOneComponent {A R : Type} [CommRing R] [NonUnitalRing A] [Module R A] [JANonUnitalAlgebra R A] (x : ScalarOneUnit R A) : A := x.val.val.snd
noncomputable abbrev ScalarOneRegular {A R : Type} [CommRing R] [NonUnitalRing A] [Module R A] [JANonUnitalAlgebra R A] (x : ScalarOneUnit R A) : A := PreQuasiregular.equiv.symm (Unitization.unitsFstOne_mulEquiv_quasiregular R x).val
noncomputable abbrev ScalarOneInverse {A R : Type} [CommRing R] [NonUnitalRing A] [Module R A] [JANonUnitalAlgebra R A] (x : ScalarOneUnit R A) : A := PreQuasiregular.equiv.symm (Unitization.unitsFstOne_mulEquiv_quasiregular R x).inv
noncomputable abbrev ScalarOneInv {A R : Type} [CommRing R] [NonUnitalRing A] [Module R A] [JANonUnitalAlgebra R A] (x : ScalarOneUnit R A) : A := x.val.inv.snd
/-- Star field unitization input. -/
noncomputable abbrev ProperStarUnitization (R A : Type) [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] : Type :=
  Σ S : NonUnitalStarSubalgebra R A, {_x : Unitization R S // IsField R ∧ (1 : A) ∉ S}
noncomputable abbrev ProperUnitizationStar {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : ProperStarUnitization R A) : A := NonUnitalStarSubalgebra.unitization x.1 x.2.val
noncomputable abbrev ProperUnitizationOrdinary {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : ProperStarUnitization R A) : A := NonUnitalSubalgebra.unitization x.1 x.2.val
noncomputable abbrev ProperUnitizationAdjoin {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : ProperStarUnitization R A) : A := letI := x.2.property.1.toField; (NonUnitalSubalgebra.unitizationAlgEquiv x.1 x.2.property.2 x.2.val).val
noncomputable abbrev ProperUnitizationStarAdjoin {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : ProperStarUnitization R A) : A := letI := x.2.property.1.toField; (NonUnitalStarSubalgebra.unitizationStarAlgEquiv x.1 x.2.property.2 x.2.val).val
/-- Marked star endomorphism. -/
noncomputable abbrev MarkedNonunitalStarEnd (R A : Type) [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] : Type :=
  NonUnitalStarAlgHom R A A × A
noncomputable abbrev MarkedStarEndDirect {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : MarkedNonunitalStarEnd R A) : A := x.1 x.2
noncomputable abbrev MarkedStarEndLift {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : MarkedNonunitalStarEnd R A) : A := (Unitization.starMap x.1 (Unitization.inr x.2)).snd
noncomputable abbrev MarkedStarEndRange {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : MarkedNonunitalStarEnd R A) : A := (Unitization.inrRangeEquiv R A (x.1 x.2)).val.snd
/-- Subring unitization input. -/
noncomputable abbrev IntegralUnitizationInput (R : Type) [Ring R] : Type :=
  Σ S : NonUnitalSubring R, Unitization ℕ S
noncomputable abbrev NaturalUnitizationValue {R : Type} [Ring R] (x : IntegralUnitizationInput R) : R := NonUnitalSubsemiring.unitization x.1 x.2
noncomputable abbrev IntegralUnitizationValue {R : Type} [Ring R] (x : IntegralUnitizationInput R) : R := NonUnitalSubring.unitization x.1 (Unitization.mk ((x.2.fst : ℤ),x.2.snd))
/-- Unitization lift input. -/
noncomputable abbrev AlgebraUnitizationTest (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  (A →ₙₐ[R] A) × Unitization R A
noncomputable abbrev UnitizationInputLift {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : AlgebraUnitizationTest R A) : A := NonUnitalAlgHom.toAlgHom x.1 x.2
noncomputable abbrev UnitizationInputSum {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : AlgebraUnitizationTest R A) : A := algebraMap R A x.2.fst + x.1 x.2.snd
noncomputable abbrev UnitizationInputUniversal {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : AlgebraUnitizationTest R A) : A := Unitization.lift x.1 x.2
/-- Restricted scalar input. -/
noncomputable abbrev RestrictionScalarInput (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type 1 :=
  RestrictionPoint R A × R
noncomputable abbrev RestrictionScalarDirect {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : RestrictionScalarInput R A) : RestrictionPoint R A := let d := x.1.1; letI := d.add; letI := d.modM; ⟨d, x.2 • x.1.2⟩
noncomputable abbrev RestrictionScalarImage {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : RestrictionScalarInput R A) : RestrictionPoint R A := let d := x.1.1; letI := d.add; letI := d.modM; ⟨d, let e := RestrictScalars.addEquiv R A d.M; e.symm (algebraMap R A x.2 • e x.1.2)⟩
/-- Submodule restriction datum. -/
noncomputable abbrev ScalarTowerSubmodule (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type 1 :=
  Σ M : ModuleCat.{0} A, Submodule A M × M
noncomputable abbrev ScalarTransporterAction {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : ScalarTowerSubmodule R A) : Set A := {a | a • x.2.2 ∈ Submodule.toSubMulAction x.2.1}
noncomputable abbrev ScalarTransporterLattice {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : ScalarTowerSubmodule R A) : Set A := letI := Module.compHom x.1 (algebraMap R A); letI : IsScalarTower R A x.1 := ⟨fun r a m => by rw [Algebra.smul_def]; exact mul_smul (algebraMap R A r) a m⟩; {a | a • x.2.2 ∈ Submodule.restrictScalarsLatticeHom R A x.1 x.2.1}
/-- a Laurent series in the complete valued field -/
abbrev JBLaurentUniformModels : Type _ := Σ K : Type, Σ k : Field K, letI := k; LaurentSeries K
noncomputable abbrev JBLaurentUniformModelsProperty (x : JBLaurentUniformModels) : Prop := by
  rcases x with ⟨K,k,x⟩
  let _ : UniformSpace (LaurentSeries.LaurentSeriesPkg K).space := inferInstanceAs (UniformSpace (LaurentSeries K))
  exact let e := AbstractCompletion.compareEquiv (LaurentSeries.ratfuncAdicComplPkg (K := K)) (LaurentSeries.LaurentSeriesPkg K); e (e.symm x) = x
/-- two completed rational functions -/
abbrev JBLaurentUniformSum : Type _ := Σ K : Type, Σ k : Field K, letI := k; (LaurentSeries.ratfuncAdicComplPkg (K := K)).space × (LaurentSeries.ratfuncAdicComplPkg (K := K)).space
noncomputable abbrev JBLaurentUniformSumProperty (x : JBLaurentUniformSum) : Prop := by
  rcases x with ⟨K,k,x,y⟩
  exact let f := LaurentSeries.extensionAsRingHom K (LaurentSeries.continuous_coe' K); f (x+y) = f x + f y
/-- a Cauchy filter of Laurent series -/
abbrev JBLaurentCauchy : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ F : Filter (LaurentSeries K), PLift (Cauchy F)
noncomputable abbrev JBLaurentCauchyProperty (x : JBLaurentCauchy) : Prop := by
  rcases x with ⟨K,k,F,⟨h⟩⟩
  exact F ≤ nhds (LaurentSeries.Cauchy.limit h)
/-- an element of a monoid algebra over extended coefficients -/
abbrev JBTensorMonoid0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ M : Type, Σ m : CommMonoid M, letI := m; MonoidAlgebra (TensorProduct R S T) M
noncomputable abbrev JBTensorMonoid0Property (x : JBTensorMonoid0) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,M,m,x⟩
  exact let e := MonoidAlgebra.lTensorAlgEquiv R S T (M := M); e (e.symm x) = x
/-- an element of a monoid algebra over extended coefficients -/
abbrev JBTensorMonoid1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ M : Type, Σ m : CommMonoid M, letI := m; MonoidAlgebra (TensorProduct R S T) M
noncomputable abbrev JBTensorMonoid1Property (x : JBTensorMonoid1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,M,m,x⟩
  exact let e := MonoidAlgebra.rTensorEquivAlgEquiv R R S T (M := M); e (e.symm x) = x
/-- an element of a monoid algebra over extended coefficients -/
abbrev JBTensorMonoid2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ M : Type, Σ m : CommMonoid M, letI := m; MonoidAlgebra S M
noncomputable abbrev JBTensorMonoid2Property (x : JBTensorMonoid2) : Prop := by
  rcases x with ⟨R,r,S,s,a,M,m,x⟩
  exact let e := MonoidAlgebra.scalarTensorEquiv R S (M := M); e (e.symm x) = x
/-- an element of a additive monoid algebra over extended coefficients -/
abbrev JBTensorAddMonoid0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ M : Type, Σ m : AddCommMonoid M, letI := m; AddMonoidAlgebra (TensorProduct R S T) M
noncomputable abbrev JBTensorAddMonoid0Property (x : JBTensorAddMonoid0) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,M,m,x⟩
  exact let e := AddMonoidAlgebra.lTensorAlgEquiv R S T (M := M); e (e.symm x) = x
/-- an element of a additive monoid algebra over extended coefficients -/
abbrev JBTensorAddMonoid1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ M : Type, Σ m : AddCommMonoid M, letI := m; AddMonoidAlgebra (TensorProduct R S T) M
noncomputable abbrev JBTensorAddMonoid1Property (x : JBTensorAddMonoid1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,M,m,x⟩
  exact let e := AddMonoidAlgebra.rTensorEquivAlgEquiv R R S T (M := M); e (e.symm x) = x
/-- an element of a additive monoid algebra over extended coefficients -/
abbrev JBTensorAddMonoid2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ M : Type, Σ m : AddCommMonoid M, letI := m; AddMonoidAlgebra S M
noncomputable abbrev JBTensorAddMonoid2Property (x : JBTensorAddMonoid2) : Prop := by
  rcases x with ⟨R,r,S,s,a,M,m,x⟩
  exact let e := AddMonoidAlgebra.scalarTensorEquiv R S (M := M); e (e.symm x) = x
/-- an element of the algebra of a product of commutative monoids -/
abbrev JBProductTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : CommMonoid M, letI := m; Σ N : Type, Σ n : CommMonoid N, letI := n; MonoidAlgebra R (M × N)
noncomputable abbrev JBProductTensorProperty (x : JBProductTensor) : Prop := by
  rcases x with ⟨R,r,M,m,N,n,x⟩
  exact let e := MonoidAlgebra.tensorEquiv R (M := M) (N := N); e (e.symm x) = x
/-- two elements with tensor coefficients -/
abbrev JBInvTensorSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ M : Type, Σ m : CommMonoid M, letI := m; MonoidAlgebra (TensorProduct R S T) M × MonoidAlgebra (TensorProduct R S T) M
noncomputable abbrev JBInvTensorSumProperty (x : JBInvTensorSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,M,m,x,y⟩
  exact let f := MonoidAlgebra.rTensorEquivAlgEquiv.invFun (R := R) (S := R) (A := S) (B := T) (M := M); f (x+y) = f x + f y
/-- an element of the algebra of a product of commutative monoids -/
abbrev JBProductAddTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommMonoid M, letI := m; Σ N : Type, Σ n : AddCommMonoid N, letI := n; AddMonoidAlgebra R (M × N)
noncomputable abbrev JBProductAddTensorProperty (x : JBProductAddTensor) : Prop := by
  rcases x with ⟨R,r,M,m,N,n,x⟩
  exact let e := AddMonoidAlgebra.tensorEquiv R (M := M) (N := N); e (e.symm x) = x
/-- two elements with tensor coefficients -/
abbrev JBInvAddTensorSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ M : Type, Σ m : AddCommMonoid M, letI := m; AddMonoidAlgebra (TensorProduct R S T) M × AddMonoidAlgebra (TensorProduct R S T) M
noncomputable abbrev JBInvAddTensorSumProperty (x : JBInvAddTensorSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,M,m,x,y⟩
  exact let f := AddMonoidAlgebra.rTensorEquivAlgEquiv.invFun (R := R) (S := R) (A := S) (B := T) (M := M); f (x+y) = f x + f y
/-- an element compared with a direct limit over finitely generated submodules -/
abbrev JBFiniteModuleColimit0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; M
noncomputable abbrev JBFiniteModuleColimit0Property (x : JBFiniteModuleColimit0) : Prop := by
  rcases x with ⟨R,r,M,m,a,x⟩
  classical
  exact let e := Submodule.FG.directLimit R M; e (e.symm x) = x
/-- an element compared with a direct limit over finitely generated submodules -/
abbrev JBFiniteModuleColimit1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; TensorProduct R M N
noncomputable abbrev JBFiniteModuleColimit1Property (x : JBFiniteModuleColimit1) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,x⟩
  classical
  exact let e := Submodule.FG.rTensor.directLimit R M N; e (e.symm x) = x
/-- an element compared with a direct limit over finitely generated submodules -/
abbrev JBFiniteModuleColimit2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; TensorProduct R M N
noncomputable abbrev JBFiniteModuleColimit2Property (x : JBFiniteModuleColimit2) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,x⟩
  classical
  exact let e := Submodule.FG.lTensor.directLimit R M N; e (e.symm x) = x
/-- two base elements in a commutative algebra extension -/
abbrev JBPushoutEqualizerSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; R × R
noncomputable abbrev JBPushoutEqualizerSumProperty (x : JBPushoutEqualizerSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,y⟩
  exact let f := Algebra.codRestrictEqLocusPushoutCocone R S; f (x+y) = f x + f y
/-- a class modulo the square of an ideal -/
abbrev JBIdealConormal : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, I.Cotangent
noncomputable abbrev JBIdealConormalProperty (x : JBIdealConormal) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact let e := Ideal.cotangentEquivIdeal I; e.symm (e x) = x
/-- an element of the cotangent module and an equality of ideals -/
abbrev JBIdealConormalTransport : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ J : Ideal R, PLift (I = J) × I.Cotangent
noncomputable abbrev JBIdealConormalTransportProperty (x : JBIdealConormalTransport) : Prop := by
  rcases x with ⟨R,r,I,J,⟨h⟩,x⟩
  exact let e := Ideal.Cotangent.equivOfEq I J h; e.symm (e x) = x
/-- two cotangent classes -/
abbrev JBIdealConormalSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, I.Cotangent × I.Cotangent
noncomputable abbrev JBIdealConormalSumProperty (x : JBIdealConormalSum) : Prop := by
  rcases x with ⟨R,r,I,x,y⟩
  exact let f := Ideal.cotangentToQuotientSquare I; f (x+y) = f x + f y
/-- a tensor in the flat base change of a cotangent module -/
abbrev JBConormalFlatChange : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ I : Ideal S, PLift (Module.Flat R T) × TensorProduct R T I.Cotangent
noncomputable abbrev JBConormalFlatChangeProperty (x : JBConormalFlatChange) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,I,⟨h⟩,x⟩
  exact let e := Ideal.tensorCotangentEquiv R T I; e.symm (e x) = x
/-- two tensors in the base change of a cotangent module -/
abbrev JBConormalTensorSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ I : Ideal S, TensorProduct R T I.Cotangent × TensorProduct R T I.Cotangent
noncomputable abbrev JBConormalTensorSumProperty (x : JBConormalTensorSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,I,x,y⟩
  exact let f := Ideal.tensorCotangentHom R T I; f (x+y) = f x + f y
/-- two cotangent classes and a compatible algebra map -/
abbrev JBConormalIdealSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ I : Ideal S, Σ J : Ideal T, Σ f : S →ₐ[R] T, PLift (I ≤ J.comap f) × I.Cotangent × I.Cotangent
noncomputable abbrev JBConormalIdealSumProperty (x : JBConormalIdealSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,I,J,f,⟨h⟩,x,y⟩
  exact let f := Ideal.mapCotangent I J f h; f (x+y) = f x + f y
/-- an associate class in a domain -/
abbrev JBPrincipalAssociate0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Associates R
noncomputable abbrev JBPrincipalAssociate0Property (x : JBPrincipalAssociate0) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := Ideal.associatesEquivIsPrincipal R; e.symm (e x) = x
/-- an associate class in a domain -/
abbrev JBPrincipalAssociate1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Associates R
noncomputable abbrev JBPrincipalAssociate1Property (x : JBPrincipalAssociate1) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := Ideal.associatesMulEquivIsPrincipal R; e.symm (e x) = x
/-- an associate class in a domain -/
abbrev JBPrincipalAssociate2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Associates ↥(nonZeroDivisors R)
noncomputable abbrev JBPrincipalAssociate2Property (x : JBPrincipalAssociate2) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := Ideal.associatesNonZeroDivisorsEquivIsPrincipal R; e.symm (e x) = x
/-- an associate class in a domain -/
abbrev JBPrincipalAssociate3 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ h : PLift (IsDomain R), letI := h.down; Associates ↥(nonZeroDivisors R)
noncomputable abbrev JBPrincipalAssociate3Property (x : JBPrincipalAssociate3) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := Ideal.associatesNonZeroDivisorsMulEquivIsPrincipal R; e.symm (e x) = x
/-- a pair of ideals -/
abbrev JBIdealRadicalIntersection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Ideal R × Ideal R
noncomputable abbrev JBIdealRadicalIntersectionProperty (x : JBIdealRadicalIntersection) : Prop := by
  rcases x with ⟨R,r,I,J⟩
  exact Ideal.radicalInfTopHom (R := R) (I ⊓ J) = I.radical ⊓ J.radical
/-- an ideal and a ring element -/
abbrev JBIdealCongruenceTest : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Ideal R × R
noncomputable abbrev JBIdealCongruenceTestProperty (x : JBIdealCongruenceTest) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact Ideal.Quotient.ringCon I x x
/-- an ideal in the target of a ring surjection -/
abbrev JBIdealInsertion : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ f : R →+* S, PLift (Function.Surjective f) × Ideal S
noncomputable abbrev JBIdealInsertionProperty (x : JBIdealInsertion) : Prop := by
  rcases x with ⟨R,r,S,s,f,⟨h⟩,I⟩
  exact (I.comap f).map f = I
/-- a map vanishing on products in the ideal and an element of the ideal -/
abbrev JBIdealCotangentLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ f : ↥I →ₗ[R] R, PLift (∀ x y : I, f (x*y) = 0) × ↥I
noncomputable abbrev JBIdealCotangentLiftProperty (x : JBIdealCotangentLift) : Prop := by
  rcases x with ⟨R,r,I,f,⟨h⟩,x⟩
  exact Ideal.Cotangent.lift f h (I.toCotangent x) = f x
/-- an element of a free ring on at most one generator -/
abbrev JBFreeSmallRing0 : Type _ := FreeCommRing PEmpty.{1}
noncomputable abbrev JBFreeSmallRing0Property (x : JBFreeSmallRing0) : Prop := by
  let z := x
  exact let e := freeCommRingPEmptyEquivInt.{0}; e.symm (e z) = z
/-- an element of a free ring on at most one generator -/
abbrev JBFreeSmallRing1 : Type _ := FreeCommRing PUnit.{1}
noncomputable abbrev JBFreeSmallRing1Property (x : JBFreeSmallRing1) : Prop := by
  let z := x
  exact let e := freeCommRingPUnitEquivPolynomialInt.{0}; e.symm (e z) = z
/-- an element of a free ring on at most one generator -/
abbrev JBFreeSmallRing2 : Type _ := FreeRing PEmpty.{1}
noncomputable abbrev JBFreeSmallRing2Property (x : JBFreeSmallRing2) : Prop := by
  let z := x
  exact let e := freeRingPEmptyEquivInt.{0}; e.symm (e z) = z
/-- an element of a free ring on at most one generator -/
abbrev JBFreeSmallRing3 : Type _ := FreeRing PUnit.{1}
noncomputable abbrev JBFreeSmallRing3Property (x : JBFreeSmallRing3) : Prop := by
  let z := x
  exact let e := freeRingPUnitEquivPolynomialInt.{0}; e.symm (e z) = z
/-- an element of a free commutative ring -/
abbrev JBFreePolynomialComparison : Type _ := Σ A : Type, FreeCommRing A
noncomputable abbrev JBFreePolynomialComparisonProperty (x : JBFreePolynomialComparison) : Prop := by
  rcases x with ⟨A,x⟩
  exact let e := freeCommRingEquivMvPolynomialInt A; e.symm (e x) = x
/-- an element of a free ring on a subsingleton -/
abbrev JBFreeSubsingletonComparison : Type _ := Σ A : Type, PLift (Subsingleton A) × FreeRing A
noncomputable abbrev JBFreeSubsingletonComparisonProperty (x : JBFreeSubsingletonComparison) : Prop := by
  rcases x with ⟨A,⟨h⟩,x⟩
  exact let e := FreeRing.subsingletonEquivFreeCommRing A; e.symm (e x) = x
/-- a function on generators and a generator -/
abbrev JBFreeVariableMap : Type _ := Σ A : Type, Σ B : Type, (A → B) × A
noncomputable abbrev JBFreeVariableMapProperty (x : JBFreeVariableMap) : Prop := by
  rcases x with ⟨A,B,f,x⟩
  exact FreeCommRing.map f (FreeCommRing.of x) = FreeCommRing.of (f x)
/-- a generator of the free ring -/
abbrev JBFreeCommMap0 : Type _ := Σ A : Type, A
noncomputable abbrev JBFreeCommMap0Property (x : JBFreeCommMap0) : Prop := by
  rcases x with ⟨A,x⟩
  exact FreeRing.castFreeCommRing (FreeRing.of x) = FreeCommRing.of x
/-- a generator of the free ring -/
abbrev JBFreeCommMap1 : Type _ := Σ A : Type, A
noncomputable abbrev JBFreeCommMap1Property (x : JBFreeCommMap1) : Prop := by
  rcases x with ⟨A,x⟩
  exact FreeRing.toFreeCommRing (FreeRing.of x) = FreeCommRing.of x
/-- a generator of the free ring -/
abbrev JBFreeCommMap2 : Type _ := Σ A : Type, A
noncomputable abbrev JBFreeCommMap2Property (x : JBFreeCommMap2) : Prop := by
  rcases x with ⟨A,x⟩
  exact FreeRing.coeRingHom A (FreeRing.of x) = FreeCommRing.of x
/-- a retained variable and a subset of variables -/
abbrev JBFreeVariableRestriction : Type _ := Σ A : Type, Σ s : Set A, ↥s
noncomputable abbrev JBFreeVariableRestrictionProperty (x : JBFreeVariableRestriction) : Prop := by
  rcases x with ⟨A,s,x⟩
  classical
  exact FreeCommRing.restriction s (FreeCommRing.of x.val) = FreeCommRing.of x
/-- a power basis of a commutative algebra -/
abbrev JBPowerBasisPolynomial : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PowerBasis R S
noncomputable abbrev JBPowerBasisPolynomialProperty (x : JBPowerBasisPolynomial) : Prop := by
  rcases x with ⟨R,r,S,s,a,P⟩
  exact Polynomial.aeval P.gen (PowerBasis.minpolyGen P) = 0
/-- a power basis and an algebra isomorphism -/
abbrev JBPowerBasisGenerator : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; PowerBasis R S × (S ≃ₐ[R] T)
noncomputable abbrev JBPowerBasisGeneratorProperty (x : JBPowerBasisGenerator) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,P,e⟩
  exact (PowerBasis.map P e).gen = e P.gen
/-- a power basis and a root of its minimal polynomial in the target -/
abbrev JBPowerBasisLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ P : PowerBasis R S, Σ x : T, PLift (Polynomial.aeval x (minpoly R P.gen) = 0)
noncomputable abbrev JBPowerBasisLiftProperty (x : JBPowerBasisLift) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,P,x,⟨h⟩⟩
  exact PowerBasis.lift P x h P.gen = x
/-- two power bases with compatible equations -/
abbrev JBPowerBasisGenEquiv0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ P : PowerBasis R S, Σ Q : PowerBasis R T, PLift (Polynomial.aeval P.gen (minpoly R Q.gen) = 0) × PLift (Polynomial.aeval Q.gen (minpoly R P.gen) = 0)
noncomputable abbrev JBPowerBasisGenEquiv0Property (x : JBPowerBasisGenEquiv0) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,P,Q,⟨h⟩,⟨k⟩⟩
  exact PowerBasis.equivOfRoot P Q h k P.gen = Q.gen
/-- two power bases with compatible equations -/
abbrev JBPowerBasisGenEquiv1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ P : PowerBasis R S, Σ Q : PowerBasis R T, PLift (minpoly R P.gen = minpoly R Q.gen)
noncomputable abbrev JBPowerBasisGenEquiv1Property (x : JBPowerBasisGenEquiv1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,P,Q,⟨h⟩⟩
  exact PowerBasis.equivOfMinpoly P Q h P.gen = Q.gen
/-- a module equivalence and a class modulo a scalar -/
abbrev JBScalarQuotientTransport : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; Σ u : R, (M ≃ₗ[R] N) × QuotSMulTop u M
noncomputable abbrev JBScalarQuotientTransportProperty (x : JBScalarQuotientTransport) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,u,f,x⟩
  exact let e := QuotSMulTop.congr u f; e.symm (e x) = x
/-- a module map and two quotient classes -/
abbrev JBScalarQuotientSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; Σ u : R, (M →ₗ[R] N) × QuotSMulTop u M × QuotSMulTop u M
noncomputable abbrev JBScalarQuotientSumProperty (x : JBScalarQuotientSum) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,u,f,x,y⟩
  exact let f := QuotSMulTop.map u f; f (x+y) = f x + f y
/-- a tensor class modulo a scalar -/
abbrev JBScalarQuotientTensor0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; Σ u : R, QuotSMulTop u (TensorProduct R M N)
noncomputable abbrev JBScalarQuotientTensor0Property (x : JBScalarQuotientTensor0) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,u,x⟩
  exact let e := QuotSMulTop.tensorQuotSMulTopEquivQuotSMulTop u M N; e (e.symm x) = x
/-- a tensor class modulo a scalar -/
abbrev JBScalarQuotientTensor1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; Σ u : R, QuotSMulTop u (TensorProduct R M N)
noncomputable abbrev JBScalarQuotientTensor1Property (x : JBScalarQuotientTensor1) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,u,x⟩
  exact let e := QuotSMulTop.quotSMulTopTensorEquivQuotSMulTop u N M; e (e.symm x) = x
/-- a tensor over an algebra with a reduced module -/
abbrev JBScalarQuotientChange : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ S : Type, Σ s : CommRing S, letI := s; Σ b : Algebra R S, letI := b; Σ u : R, TensorProduct R S (QuotSMulTop u M)
noncomputable abbrev JBScalarQuotientChangeProperty (x : JBScalarQuotientChange) : Prop := by
  rcases x with ⟨R,r,M,m,a,S,s,b,u,x⟩
  exact let e := QuotSMulTop.algebraMapTensorEquivTensorQuotSMulTop u M S; e (e.symm x) = x
/-- a polynomial law and a tensor over the base ring -/
abbrev JBLawTensorEvaluation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; PolynomialLaw R M N × TensorProduct R R M
noncomputable abbrev JBLawTensorEvaluationProperty (x : JBLawTensorEvaluation) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,f,x⟩
  exact PolynomialLaw.toFun R f x = f.toFun' R x
/-- two composable polynomial laws and a tensor -/
abbrev JBLawComposition : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; PolynomialLaw R M N × PolynomialLaw R N N × TensorProduct R R M
noncomputable abbrev JBLawCompositionProperty (x : JBLawComposition) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,f,g,x⟩
  exact (PolynomialLaw.comp g f).toFun' R x = g.toFun' R (f.toFun' R x)
/-- two polynomial laws between modules -/
abbrev JBLawGroundSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; PolynomialLaw R M N × PolynomialLaw R M N
noncomputable abbrev JBLawGroundSumProperty (x : JBLawGroundSum) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,x,y⟩
  exact let f := (PolynomialLaw.lground : (PolynomialLaw R M N) →ₗ[R] (M → N)); f (x+y) = f x + f y
/-- polynomial law arithmetic at a tensor -/
abbrev JBPolyLawArith0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; PolynomialLaw R M N × PolynomialLaw R M N × TensorProduct R R M
noncomputable abbrev JBPolyLawArith0Property (x : JBPolyLawArith0) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,f,g,x⟩
  exact (PolynomialLaw.add f g).toFun' R x = f.toFun' R x + g.toFun' R x
/-- polynomial law arithmetic at a tensor -/
abbrev JBPolyLawArith1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; PolynomialLaw R M N × TensorProduct R R M
noncomputable abbrev JBPolyLawArith1Property (x : JBPolyLawArith1) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,f,x⟩
  exact (PolynomialLaw.neg f).toFun' R x = -(f.toFun' R x)
/-- polynomial law arithmetic at a tensor -/
abbrev JBPolyLawArith2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ N : Type, Σ n : AddCommGroup N, letI := n; Σ b : Module R N, letI := b; PolynomialLaw R M N × R × TensorProduct R R M
noncomputable abbrev JBPolyLawArith2Property (x : JBPolyLawArith2) : Prop := by
  rcases x with ⟨R,r,M,m,a,N,n,b,f,c,x⟩
  exact (PolynomialLaw.smul c f).toFun' R x = c • f.toFun' R x
/-- an element of a commutative ring -/
abbrev JBInvolutionIdentity : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; R
noncomputable abbrev JBInvolutionIdentityProperty (x : JBInvolutionIdentity) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact (RingInvo.id R x).unop = x
/-- a ring involution and a point -/
abbrev JBInvolutionTransport0 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; RingInvo R × R
noncomputable abbrev JBInvolutionTransport0Property (x : JBInvolutionTransport0) : Prop := by
  rcases x with ⟨R,r,f,x⟩
  exact let g := RingInvoClass.toRingInvo f; (g (g x).unop).unop = x
/-- a ring involution and a point -/
abbrev JBInvolutionTransport1 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ f : R →+* Rᵐᵒᵖ, PLift (∀ x, (f (f x).unop).unop = x) × R
noncomputable abbrev JBInvolutionTransport1Property (x : JBInvolutionTransport1) : Prop := by
  rcases x with ⟨R,r,f,⟨h⟩,x⟩
  exact let g := RingInvo.mk' f h; (g (g x).unop).unop = x
/-- a module compared through an equivalence of module categories -/
abbrev JBMoritaUnit0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; ModuleCat.{0} S
noncomputable abbrev JBMoritaUnit0Property (x : JBMoritaUnit0) : Prop := by
  rcases x with ⟨R,r,S,s,a,X⟩
  exact let u := (MoritaEquivalence.refl R S).eqv.unitIso.app X; CategoryTheory.CategoryStruct.comp u.hom u.inv = CategoryTheory.CategoryStruct.id X
/-- a module compared through an equivalence of module categories -/
abbrev JBMoritaUnit1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; (S ≃ₐ[R] T) × ModuleCat.{0} S
noncomputable abbrev JBMoritaUnit1Property (x : JBMoritaUnit1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,e,X⟩
  exact let u := (MoritaEquivalence.ofAlgEquiv e).eqv.unitIso.app X; CategoryTheory.CategoryStruct.comp u.hom u.inv = CategoryTheory.CategoryStruct.id X
/-- a module compared through an equivalence of module categories -/
abbrev JBMoritaUnit2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; MoritaEquivalence R S T × MoritaEquivalence R T S × ModuleCat.{0} S
noncomputable abbrev JBMoritaUnit2Property (x : JBMoritaUnit2) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,e,d,X⟩
  exact let u := (MoritaEquivalence.trans R e d).eqv.unitIso.app X; CategoryTheory.CategoryStruct.comp u.hom u.inv = CategoryTheory.CategoryStruct.id X
/-- an associate class in a unique factorization domain -/
abbrev JBFactorMultisetProduct : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDomain R), letI := d.down; Σ u : PLift (UniqueFactorizationMonoid R), letI := u.down; Associates R
noncomputable abbrev JBFactorMultisetProductProperty (x : JBFactorMultisetProduct) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,⟨u⟩,x⟩
  exact Associates.FactorSet.prod (Associates.factors x) = x
/-- a nonzero representative in a unique factorization domain -/
abbrev JBRepresentativeFactors : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDomain R), letI := d.down; Σ u : PLift (UniqueFactorizationMonoid R), letI := u.down; Σ x : R, PLift (x ≠ 0)
noncomputable abbrev JBRepresentativeFactorsProperty (x : JBRepresentativeFactors) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,⟨u⟩,x,⟨h⟩⟩
  exact Associates.factors (Associates.mk x) = Associates.factors' x
/-- two nonzero associate classes and an irreducible factor -/
abbrev JBFactorMultiplicitySum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDomain R), letI := d.down; Σ u : PLift (UniqueFactorizationMonoid R), letI := u.down; Σ p : Associates R, Σ x : Associates R, Σ y : Associates R, PLift (Irreducible p) × PLift (x ≠ 0) × PLift (y ≠ 0)
noncomputable abbrev JBFactorMultiplicitySumProperty (x : JBFactorMultiplicitySum) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,⟨u⟩,p,x,y,⟨h⟩,⟨i⟩,⟨j⟩⟩
  classical
  exact Associates.count p (x*y).factors = Associates.count p x.factors + Associates.count p y.factors
/-- an element of a finitely generated module -/
abbrev JBFiniteModuleRepr0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; PLift (Module.Finite R M) × M
noncomputable abbrev JBFiniteModuleRepr0Property (x : JBFiniteModuleRepr0) : Prop := by
  rcases x with ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact let e := Module.Finite.reprEquiv R M; e (e.symm x) = x
/-- an element of a finitely generated module -/
abbrev JBFiniteModuleRepr1 : Type _ := Σ R : Type, Σ r : CommSemiring R, letI := r; Σ M : Type, Σ m : AddCommMonoid M, letI := m; Σ a : Module R M, letI := a; PLift (Module.Finite R M) × M
noncomputable abbrev JBFiniteModuleRepr1Property (x : JBFiniteModuleRepr1) : Prop := by
  rcases x with ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact let e := Module.Finite.reprEquivₛ R M; e (e.symm x) = x
/-- a substructure closed under the relevant ring operations -/
abbrev JBNonunitalClosure0 : Type _ := Σ R : Type, Σ r : NonUnitalNonAssocRing R, letI := r; NonUnitalSubring R
noncomputable abbrev JBNonunitalClosure0Property (x : JBNonunitalClosure0) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact NonUnitalSubring.closure (x : Set R) = x
/-- a substructure closed under the relevant ring operations -/
abbrev JBNonunitalClosure1 : Type _ := Σ R : Type, Σ r : NonUnitalNonAssocSemiring R, letI := r; NonUnitalSubsemiring R
noncomputable abbrev JBNonunitalClosure1Property (x : JBNonunitalClosure1) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact NonUnitalSubsemiring.closure (x : Set R) = x
/-- a derivation of an algebra, a polynomial and an index -/
abbrev JBCoefficientDerivation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Derivation R S S × Polynomial S × ℕ
noncomputable abbrev JBCoefficientDerivationProperty (x : JBCoefficientDerivation) : Prop := by
  rcases x with ⟨R,r,S,s,a,d,f,n⟩
  exact (Derivation.mapCoeffs d f).coeff n = d (f.coeff n)
/-- a derivation of an algebra -/
abbrev JBVariableDerivation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Derivation R S S
noncomputable abbrev JBVariableDerivationProperty (x : JBVariableDerivation) : Prop := by
  rcases x with ⟨R,r,S,s,a,d⟩
  exact Derivation.mapCoeffs d Polynomial.X = 0
/-- a ring homomorphism in prime characteristic with perfect source -/
abbrev JBPerfectionRingLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ i : PLift (CharP R p), letI := i.down; Σ j : PLift (CharP S p), letI := j.down; PLift (PerfectRing R p) × (R →+* S)
noncomputable abbrev JBPerfectionRingLiftProperty (x : JBPerfectionRingLift) : Prop := by
  rcases x with ⟨R,r,S,s,p,⟨h⟩,⟨i⟩,⟨j⟩,⟨d⟩,x⟩
  exact let e := Perfection.lift p R S; e.symm (e x) = x
/-- a ring map, an element of the perfection and a coefficient index -/
abbrev JBPerfectionRingMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ i : PLift (CharP R p), letI := i.down; Σ j : PLift (CharP S p), letI := j.down; (R →+* S) × Perfection R p × ℕ
noncomputable abbrev JBPerfectionRingMapProperty (x : JBPerfectionRingMap) : Prop := by
  rcases x with ⟨R,r,S,s,p,⟨h⟩,⟨i⟩,⟨j⟩,f,x,n⟩
  exact Perfection.coeff S p n (Perfection.map p f x) = f (Perfection.coeff R p n x)
/-- a perfect ring with a perfection map and an element -/
abbrev JBPerfectionRingModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ i : PLift (CharP R p), letI := i.down; Σ j : PLift (CharP S p), letI := j.down; Σ d : PLift (PerfectRing R p), letI := d.down; Σ f : R →+* S, PLift (PerfectionMap p f) × R
noncomputable abbrev JBPerfectionRingModelProperty (x : JBPerfectionRingModel) : Prop := by
  rcases x with ⟨R,r,S,s,p,⟨h⟩,⟨i⟩,⟨j⟩,⟨d⟩,f,⟨m⟩,x⟩
  exact let e := PerfectionMap.equiv m; e.symm (e x) = x
/-- a monoid homomorphism with bijective power map on the source -/
abbrev JBPerfectionMonoidLift : Type _ := Σ M : Type, Σ m : CommMonoid M, letI := m; Σ N : Type, Σ n : CommMonoid N, letI := n; Σ p : ℕ, PLift (PerfectRing M p) × (M →* N)
noncomputable abbrev JBPerfectionMonoidLiftProperty (x : JBPerfectionMonoidLift) : Prop := by
  rcases x with ⟨M,m,N,n,p,⟨h⟩,x⟩
  exact let e := Perfection.liftMonoidHom p M N; e.symm (e x) = x
/-- a monoid map and two elements of the perfection -/
abbrev JBPerfectionMonoidProduct : Type _ := Σ M : Type, Σ m : CommMonoid M, letI := m; Σ N : Type, Σ n : CommMonoid N, letI := n; Σ p : ℕ, (M →* N) × Perfection M p × Perfection M p
noncomputable abbrev JBPerfectionMonoidProductProperty (x : JBPerfectionMonoidProduct) : Prop := by
  rcases x with ⟨M,m,N,n,p,f,x,y⟩
  exact let g := Perfection.mapMonoidHom p f; g (x*y) = g x * g y
/-- a compatible sequence in the perfection of a quotient of a complete ring -/
abbrev JBPerfectionAdicQuotient : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ c : PLift (CharP (R ⧸ I) p), letI := c.down; PLift (IsAdicComplete I R) × Perfection (R ⧸ I) p
noncomputable abbrev JBPerfectionAdicQuotientProperty (x : JBPerfectionAdicQuotient) : Prop := by
  rcases x with ⟨R,r,I,p,⟨h⟩,⟨c⟩,⟨d⟩,x⟩
  exact let e := Perfection.quotientMulEquiv p I; e (e.symm x) = x
/-- an element of the perfection of the residue ring -/
abbrev JBTeichReduction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ c : PLift (CharP (R ⧸ I) p), letI := c.down; PLift (IsAdicComplete I R) × Perfection (R ⧸ I) p
noncomputable abbrev JBTeichReductionProperty (x : JBTeichReduction) : Prop := by
  rcases x with ⟨R,r,I,p,⟨h⟩,⟨c⟩,⟨d⟩,x⟩
  exact Ideal.Quotient.mk I (Perfection.teichmullerFun x) = Perfection.coeff _ p 0 x
/-- a compatible sequence and an approximation index -/
abbrev JBTeichStages : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ c : PLift (CharP (R ⧸ I) p), letI := c.down; PLift (IsAdicComplete I R) × Perfection (R ⧸ I) p × ℕ
noncomputable abbrev JBTeichStagesProperty (x : JBTeichStages) : Prop := by
  rcases x with ⟨R,r,I,p,⟨h⟩,⟨c⟩,⟨d⟩,x,n⟩
  exact (Perfection.teichmullerCauchy x).val n = Perfection.teichmullerAux x n
/-- two elements of the pretilt of a complete ring -/
abbrev JBUntiltProduct : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ u : PLift (Fact (¬ IsUnit (p : R))), letI := u.down; PLift (IsAdicComplete (Ideal.span ({(p : R)} : Set R)) R) × PreTilt R p × PreTilt R p
noncomputable abbrev JBUntiltProductProperty (x : JBUntiltProduct) : Prop := by
  rcases x with ⟨R,r,p,⟨h⟩,⟨u⟩,⟨d⟩,x,y⟩
  exact PreTilt.untilt (x*y) = PreTilt.untilt x * PreTilt.untilt y
/-- an element of the pretilt of a complete ring -/
abbrev JBUntiltReduction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ p : ℕ, Σ h : PLift (Fact p.Prime), letI := h.down; Σ u : PLift (Fact (¬ IsUnit (p : R))), letI := u.down; PLift (IsAdicComplete (Ideal.span ({(p : R)} : Set R)) R) × PreTilt R p
noncomputable abbrev JBUntiltReductionProperty (x : JBUntiltReduction) : Prop := by
  rcases x with ⟨R,r,p,⟨h⟩,⟨u⟩,⟨d⟩,x⟩
  exact Ideal.Quotient.mk (Ideal.span ({(p : R)} : Set R)) (PreTilt.untilt x) = PreTilt.coeff 0 x
/-- two residue classes in a ring of integers -/
abbrev JBResidualValuation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ v : Valuation K NNReal, Σ p : ℕ, PLift (v.Integers R) × ModP R p × ModP R p
noncomputable abbrev JBResidualValuationProperty (x : JBResidualValuation) : Prop := by
  rcases x with ⟨R,r,K,k,a,v,p,⟨h⟩,x,y⟩
  exact ModP.preVal K v R p (x+y) ≤ max (ModP.preVal K v R p x) (ModP.preVal K v R p y)
/-- two elements of the pretilt of a ring of integers -/
abbrev JBPretiltValuation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ v : Valuation K NNReal, Σ p : ℕ, PLift (v.Integers R) × (Σ d : PLift (Fact p.Prime), letI := d.down; Σ u : PLift (Fact (¬ IsUnit (p : R))), letI := u.down; PreTilt R p × PreTilt R p)
noncomputable abbrev JBPretiltValuationProperty (x : JBPretiltValuation) : Prop := by
  rcases x with ⟨R,r,K,k,a,v,p,⟨h⟩,⟨d⟩,⟨u⟩,x,y⟩
  exact (PreTilt.val K v R h p) (x*y) = PreTilt.valAux K v R p x * PreTilt.valAux K v R p y
/-- a map to a divided power ideal, a degree and a vector -/
abbrev JBDividedGeneratorLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ S : Type, Σ s : CommRing S, letI := s; Σ b : Algebra R S, letI := b; Σ I : Ideal S, Σ _h : DividedPowers I, Σ g : M →ₗ[R] S, PLift (∀ m, g m ∈ I) × ℕ × M
noncomputable abbrev JBDividedGeneratorLiftProperty (x : JBDividedGeneratorLift) : Prop := by
  rcases x with ⟨R,r,M,m,a,S,s,b,I,h,g,⟨j⟩,n,x⟩
  exact DividedPowerAlgebra.lift h g j (DividedPowerAlgebra.dp R n x) = h.dpow n (g x)
/-- a linear map into a divided power ideal and a vector -/
abbrev JBDividedLinearLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ S : Type, Σ s : CommRing S, letI := s; Σ b : Algebra R S, letI := b; Σ I : Ideal S, Σ _h : DividedPowers I, Σ g : M →ₗ[R] S, PLift (∀ m, g m ∈ I) × M
noncomputable abbrev JBDividedLinearLiftProperty (x : JBDividedLinearLift) : Prop := by
  rcases x with ⟨R,r,M,m,a,S,s,b,I,h,g,⟨j⟩,x⟩
  exact DividedPowerAlgebra.lift h g j (DividedPowerAlgebra.embed R M x) = g x
/-- a generator specified by a module element and a degree -/
abbrev JBDividedUniversalGenerator : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; ℕ × M
noncomputable abbrev JBDividedUniversalGeneratorProperty (x : JBDividedUniversalGenerator) : Prop := by
  rcases x with ⟨R,r,M,m,a,n,x⟩
  exact DividedPowerAlgebra.lift' (R := R) (f := fun z : ℕ × M => DividedPowerAlgebra.dp R z.1 z.2) (fun _ => DividedPowerAlgebra.dp_zero) (fun _ _ _ => DividedPowerAlgebra.dp_smul) (fun _ _ _ => DividedPowerAlgebra.dp_mul) (fun _ _ _ => DividedPowerAlgebra.dp_add) (DividedPowerAlgebra.dp R n x) = DividedPowerAlgebra.dp R n x
/-- a filtration and a module-valued polynomial -/
abbrev JBFiltrationReesMembership : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ I : Ideal R, I.Filtration M × PolynomialModule R M
noncomputable abbrev JBFiltrationReesMembershipProperty (x : JBFiltrationReesMembership) : Prop := by
  rcases x with ⟨R,r,M,m,a,I,F,f⟩
  exact f ∈ Ideal.Filtration.submodule F ↔ ∀ i, f.coeff i ∈ F.N i
/-- two filtrations for the same ideal -/
abbrev JBReesIntersection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ I : Ideal R, I.Filtration M × I.Filtration M
noncomputable abbrev JBReesIntersectionProperty (x : JBReesIntersection) : Prop := by
  rcases x with ⟨R,r,M,m,a,I,F,G⟩
  exact Ideal.Filtration.submoduleInfHom (I := I) (M := M) (F ⊓ G) = F.submodule ⊓ G.submodule
/-- a submodule and an index -/
abbrev JBReesTrivial : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ _I : Ideal R, Submodule R M × ℕ
noncomputable abbrev JBReesTrivialProperty (x : JBReesTrivial) : Prop := by
  rcases x with ⟨R,r,M,m,a,I,N,n⟩
  exact (Ideal.trivialFiltration I N).N n = N
/-- a prime point of an Artinian ring -/
abbrev JBArtinianPrimePoint : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PLift (IsArtinianRing R) × PrimeSpectrum R
noncomputable abbrev JBArtinianPrimePointProperty (x : JBArtinianPrimePoint) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,x⟩
  exact let e := IsArtinianRing.primeSpectrumEquivMaximalSpectrum (R := R); e.symm (e x) = x
/-- a point of the maximal spectrum -/
abbrev JBMaximalPrimePoint : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; MaximalSpectrum R
noncomputable abbrev JBMaximalPrimePointProperty (x : JBMaximalPrimePoint) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact (MaximalSpectrum.toPrimeSpectrum x).asIdeal = x.asIdeal
/-- a one dimensional formal group -/
abbrev JBFormalAxis0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; FormalGroup R
noncomputable abbrev JBFormalAxis0Property (x : JBFormalAxis0) : Prop := by
  rcases x with ⟨R,r,F⟩
  exact FormalGroup.Xzero F = PowerSeries.X
/-- a one dimensional formal group -/
abbrev JBFormalAxis1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; FormalGroup R
noncomputable abbrev JBFormalAxis1Property (x : JBFormalAxis1) : Prop := by
  rcases x with ⟨R,r,F⟩
  exact FormalGroup.zeroX F = PowerSeries.X
/-- a formal group and a change of coefficients -/
abbrev JBFormalGroupCoefficients : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; FormalGroup R × (R →+* S)
noncomputable abbrev JBFormalGroupCoefficientsProperty (x : JBFormalGroupCoefficients) : Prop := by
  rcases x with ⟨R,r,S,s,F,f⟩
  exact (FormalGroup.map F f).toPowerSeries = MvPowerSeries.map f F.toPowerSeries
/-- a formal series in finitely many variables -/
abbrev JBPowerSeriesAdicModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, PLift (Finite I) × MvPowerSeries I R
noncomputable abbrev JBPowerSeriesAdicModelProperty (x : JBPowerSeriesAdicModel) : Prop := by
  rcases x with ⟨R,r,I,⟨h⟩,x⟩
  exact let e := MvPowerSeries.toAdicCompletionAlgEquiv I R; e.symm (e x) = x
/-- a formal series in finitely many variables -/
abbrev JBPowerSeriesAdicInverse : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, PLift (Finite I) × MvPowerSeries I R
noncomputable abbrev JBPowerSeriesAdicInverseProperty (x : JBPowerSeriesAdicInverse) : Prop := by
  rcases x with ⟨R,r,I,⟨h⟩,x⟩
  exact MvPowerSeries.toAdicCompletionInv I R (MvPowerSeries.toAdicCompletion I R x) = x
/-- a coefficient viewed in the residue field of a power series ring -/
abbrev JBPowerSeriesResidue : Type _ := Σ K : Type, Σ k : Field K, letI := k; K
noncomputable abbrev JBPowerSeriesResidueProperty (x : JBPowerSeriesResidue) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := PowerSeries.residueFieldOfPowerSeries (k := K); e (e.symm x) = x
/-- a coefficient ideal, a multiindex bound and a formal series -/
abbrev JBSeriesBasisMember : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, TwoSidedIdeal R × (I →₀ ℕ) × MvPowerSeries I R
noncomputable abbrev JBSeriesBasisMemberProperty (x : JBSeriesBasisMember) : Prop := by
  rcases x with ⟨R,r,I,J,d,x⟩
  exact x ∈ MvPowerSeries.LinearTopology.basis I R (J,d) ↔ ∀ e ≤ d, x.coeff e ∈ J
/-- two families of elements of an algebra -/
abbrev JBIndexedTensorMultiply : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, (I → S) × (I → S)
noncomputable abbrev JBIndexedTensorMultiplyProperty (x : JBIndexedTensorMultiply) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,x,y⟩
  exact PiTensorProduct.mul (PiTensorProduct.tprod R x) (PiTensorProduct.tprod R y) = PiTensorProduct.tprod R (x*y)
/-- two families of algebra elements -/
abbrev JBIndexedTensorMonoid : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, (I → S) × (I → S)
noncomputable abbrev JBIndexedTensorMonoidProperty (x : JBIndexedTensorMonoid) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,x,y⟩
  exact let f := PiTensorProduct.tprodMonoidHom (R := R) (A := fun _ : I => S); f (x*y) = f x * f y
/-- an index and two elements of the algebra -/
abbrev JBIndexedTensorSingle : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, I × S × S
noncomputable abbrev JBIndexedTensorSingleProperty (x : JBIndexedTensorSingle) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,i,x,y⟩
  classical
  exact let f := PiTensorProduct.singleAlgHom (R := R) (A := fun _ : I => S) i; f (x+y) = f x + f y
/-- a finite family of elements of a commutative ring -/
abbrev JBIndexedBaseTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, Σ t : Fintype I, letI := t; I → R
noncomputable abbrev JBIndexedBaseTensorProperty (x : JBIndexedBaseTensor) : Prop := by
  rcases x with ⟨R,r,I,t,x⟩
  exact PiTensorProduct.constantBaseRingEquiv I R (PiTensorProduct.tprod R x) = ∏ i, x i
/-- a unital multiplicative multilinear map and a family of inputs -/
abbrev JBIndexedAlgebraLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ f : MultilinearMap R (fun _ : I => S) S, PLift (f 1 = 1) × PLift (∀ x y, f (x*y) = f x * f y) × (I → S)
noncomputable abbrev JBIndexedAlgebraLiftProperty (x : JBIndexedAlgebraLift) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,f,⟨h⟩,⟨k⟩,x⟩
  exact PiTensorProduct.liftAlgHom f h k (PiTensorProduct.tprod R x) = f x
/-- an element of a ring with a complete family of central orthogonal idempotents -/
abbrev JBCornerDecomposition0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, Σ t : Fintype I, letI := t; Σ f : I → R, PLift (CompleteOrthogonalIdempotents f) × R
noncomputable abbrev JBCornerDecomposition0Property (x : JBCornerDecomposition0) : Prop := by
  rcases x with ⟨R,r,I,t,f,⟨h⟩,x⟩
  exact let e := CompleteOrthogonalIdempotents.ringEquivOfComm h; e.symm (e x) = x
/-- an element of a ring with a complete family of central orthogonal idempotents -/
abbrev JBCornerDecomposition1 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ I : Type, Σ t : Fintype I, letI := t; Σ f : I → R, PLift (CompleteOrthogonalIdempotents f) × PLift (∀ i, IsMulCentral (f i)) × R
noncomputable abbrev JBCornerDecomposition1Property (x : JBCornerDecomposition1) : Prop := by
  rcases x with ⟨R,r,I,t,f,⟨h⟩,⟨c⟩,x⟩
  exact let e := CompleteOrthogonalIdempotents.ringEquivOfIsMulCentral h c; e.symm (e x) = x
/-- an element of an invertible module -/
abbrev JBPicardModuleRepresentation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; PLift (Module.Invertible R M) × M
noncomputable abbrev JBPicardModuleRepresentationProperty (x : JBPicardModuleRepresentation) : Prop := by
  rcases x with ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact let e := CommRing.Pic.mk.linearEquiv R M; e (e.symm x) = x
/-- an element of an invertible submodule -/
abbrev JBPicardUnitRepresentation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (FaithfulSMul R S) × (Σ I : (Submodule R S)ˣ, ↥(I : Submodule R S))
noncomputable abbrev JBPicardUnitRepresentationProperty (x : JBPicardUnitRepresentation) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨h⟩,I,x⟩
  exact let e := Submodule.unitsToPicEquiv I; e (e.symm x) = x
/-- two ideals and an ambient algebra -/
abbrev JBFracIdealProduct0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ _U : Submonoid R, Ideal R × Ideal R
noncomputable abbrev JBFracIdealProduct0Property (x : JBFracIdealProduct0) : Prop := by
  rcases x with ⟨R,r,S,s,a,U,I,J⟩
  exact let f := FractionalIdeal.coeIdealHom U S; f (I*J) = f I * f J
/-- two ideals and an ambient algebra -/
abbrev JBFracIdealProduct1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ U : Submonoid R, FractionalIdeal U S × FractionalIdeal U S
noncomputable abbrev JBFracIdealProduct1Property (x : JBFracIdealProduct1) : Prop := by
  rcases x with ⟨R,r,S,s,a,U,I,J⟩
  exact let f := FractionalIdeal.coeSubmoduleHom U S; f (I*J) = f I * f J
/-- an invertible fractional ideal in a localization -/
abbrev JBFractionalIdealUnit : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ U : Submonoid R, PLift (IsLocalization U S) × (FractionalIdeal U S)ˣ
noncomputable abbrev JBFractionalIdealUnitProperty (x : JBFractionalIdealUnit) : Prop := by
  rcases x with ⟨R,r,S,s,a,U,⟨h⟩,x⟩
  exact let e := FractionalIdeal.unitsMulEquivSubmodule (S := U) (P := S); e.symm (e x) = x
/-- an element of a fractional ideal in a faithful localization -/
abbrev JBFractionalIdealNum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ U : Submonoid R, PLift (IsLocalization U S) × PLift (FaithfulSMul R S) × (Σ I : FractionalIdeal U S, ↥I)
noncomputable abbrev JBFractionalIdealNumProperty (x : JBFractionalIdealNum) : Prop := by
  rcases x with ⟨R,r,S,s,a,U,⟨h⟩,⟨k⟩,I,x⟩
  exact let e := FractionalIdeal.equivNumOfIsLocalization I; e.symm (e x) = x
/-- a class of fractional ideals and a choice of fraction field -/
abbrev JBClassGroupFractionField : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ d : PLift (IsDomain R), letI := d.down; PLift (IsFractionRing R K) × ClassGroup R
noncomputable abbrev JBClassGroupFractionFieldProperty (x : JBClassGroupFractionField) : Prop := by
  rcases x with ⟨R,r,K,k,a,⟨d⟩,⟨h⟩,x⟩
  exact let e := ClassGroup.equiv (R := R) K; e.symm (e x) = x
/-- a finite family of fractions -/
abbrev JBFiniteFractionalSpan : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ d : PLift (IsDomain R), letI := d.down; PLift (IsFractionRing R K) × (Σ I : Type, Finset I × (I → K))
noncomputable abbrev JBFiniteFractionalSpanProperty (x : JBFiniteFractionalSpan) : Prop := by
  rcases x with ⟨R,r,K,k,a,⟨d⟩,⟨h⟩,I,u,f⟩
  exact (FractionalIdeal.spanFinset R u f : Submodule R K) = Submodule.span R (f '' (u : Set I))
/-- an algebraically independent family and a polynomial in one extra variable -/
abbrev JBIndependentPolynomialCoordinates : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ x : I → S, PLift (AlgebraicIndependent R x) × MvPolynomial (Option I) R
noncomputable abbrev JBIndependentPolynomialCoordinatesProperty (x : JBIndependentPolynomialCoordinates) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,z,⟨h⟩,x⟩
  exact let e := AlgebraicIndependent.mvPolynomialOptionEquivPolynomialAdjoin h; e.symm (e x) = x
/-- an algebraically independent family and a rational function -/
abbrev JBIndependentRationalCoordinates : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ x : I → S, PLift (AlgebraicIndependent R x) × FractionRing (MvPolynomial I R)
noncomputable abbrev JBIndependentRationalCoordinatesProperty (x : JBIndependentRationalCoordinates) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,z,⟨h⟩,x⟩
  exact let e := AlgebraicIndependent.aevalEquivField h; e.symm (e x) = x
/-- an element of a singly generated algebra over a field -/
abbrev JBFieldGeneratorAdjoin : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ z : S, ↥(Algebra.adjoin R ({z} : Set S))
noncomputable abbrev JBFieldGeneratorAdjoinProperty (x : JBFieldGeneratorAdjoin) : Prop := by
  rcases x with ⟨R,r,S,s,a,z,x⟩
  exact let e := AlgEquiv.adjoinSingletonEquivAdjoinRootMinpoly R z; e.symm (e x) = x
/-- an integral element in a localization -/
abbrev JBAdjoinedIntegralElement : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ U : Submonoid R, PLift (IsLocalization U S) × (Σ x : S, PLift (IsIntegral R x))
noncomputable abbrev JBAdjoinedIntegralElementProperty (x : JBAdjoinedIntegralElement) : Prop := by
  rcases x with ⟨R,r,S,s,a,U,⟨h⟩,x,⟨k⟩⟩
  exact x ∈ FractionalIdeal.adjoinIntegral U x k
/-- a homomorphism of commutative rings -/
abbrev JBCategoricalFlatness : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; (R →+* S)
noncomputable abbrev JBCategoricalFlatnessProperty (x : JBCategoricalFlatness) : Prop := by
  rcases x with ⟨R,r,S,s,f⟩
  exact CommRingCat.flat (CommRingCat.ofHom f) ↔ f.Flat
/-- a prime of the base of a finite flat algebra -/
abbrev JBFiniteFlatRank : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (Module.Flat R S) × PLift (Module.Finite R S) × PrimeSpectrum R
noncomputable abbrev JBFiniteFlatRankProperty (x : JBFiniteFlatRank) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨h⟩,⟨k⟩,x⟩
  exact RingHom.finrank (algebraMap R S) x = Module.rankAtStalk (R := R) S x
/-- a submodule of a module -/
abbrev JBInvariantCarrier : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Submodule R M
noncomputable abbrev JBInvariantCarrierProperty (x : JBInvariantCarrier) : Prop := by
  rcases x with ⟨R,r,M,m,a,N⟩
  exact N ∈ fullyInvariantSubmodule R M ↔ N.IsFullyInvariant
/-- a set of isotypic components of a semisimple module -/
abbrev JBIsotypicSet : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; PLift (IsSemisimpleModule R M) × Set (isotypicComponents R M)
noncomputable abbrev JBIsotypicSetProperty (x : JBIsotypicSet) : Prop := by
  rcases x with ⟨R,r,M,m,a,⟨h⟩,x⟩
  exact (OrderIso.setIsotypicComponents (R := R) (M := M)).symm (OrderIso.setIsotypicComponents (R := R) (M := M) x) = x
/-- a two-sided ideal of a ring -/
abbrev JBTwoSidedJacobson : Type _ := Σ R : Type, Σ r : Ring R, letI := r; TwoSidedIdeal R
noncomputable abbrev JBTwoSidedJacobsonProperty (x : JBTwoSidedJacobson) : Prop := by
  rcases x with ⟨R,r,I⟩
  exact (TwoSidedIdeal.jacobson I).asIdeal = I.asIdeal.jacobson
/-- an additive homomorphism over a coefficient domain -/
abbrev JBAdditiveBialgComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : AddCommGroup G, letI := g; Σ H : Type, Σ k : AddCommGroup H, letI := k; PLift (IsDomain R) × (G →+ H)
noncomputable abbrev JBAdditiveBialgComparisonProperty (x : JBAdditiveBialgComparison) : Prop := by
  rcases x with ⟨R,r,G,g,H,k,⟨h⟩,x⟩
  exact let e := AddMonoidAlgebra.mapDomainBialgHomEquiv (R := R) (G := G) (H := H); e.symm (e x) = x
/-- an element of an additive group algebra -/
abbrev JBAdditiveBialgTransport : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ G : Type, Σ g : AddCommGroup G, letI := g; AddMonoidAlgebra R G
noncomputable abbrev JBAdditiveBialgTransportProperty (x : JBAdditiveBialgTransport) : Prop := by
  rcases x with ⟨R,r,G,g,x⟩
  exact let e := AddMonoidAlgebra.toMultiplicativeBialgEquiv R R G; e.symm (e x) = x
/-- a positive degree and a finite set of variables -/
abbrev JBPartitionPolynomial0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, Σ t : Fintype I, letI := t; Σ d : DecidableEq I, letI := d; Σ n : ℕ, PLift (n ≠ 0)
noncomputable abbrev JBPartitionPolynomial0Property (x : JBPartitionPolynomial0) : Prop := by
  rcases x with ⟨R,r,I,t,d,n,⟨h⟩⟩
  exact MvPolynomial.esymmPart I R (.indiscrete n) = MvPolynomial.esymm I R n
/-- a positive degree and a finite set of variables -/
abbrev JBPartitionPolynomial1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, Σ t : Fintype I, letI := t; Σ d : DecidableEq I, letI := d; Σ n : ℕ, PLift (n ≠ 0)
noncomputable abbrev JBPartitionPolynomial1Property (x : JBPartitionPolynomial1) : Prop := by
  rcases x with ⟨R,r,I,t,d,n,⟨h⟩⟩
  exact MvPolynomial.hsymmPart I R (.indiscrete n) = MvPolynomial.hsymm I R n
/-- a positive degree and a finite set of variables -/
abbrev JBPartitionPolynomial2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, Σ t : Fintype I, letI := t; Σ d : DecidableEq I, letI := d; Σ n : ℕ, PLift (n ≠ 0)
noncomputable abbrev JBPartitionPolynomial2Property (x : JBPartitionPolynomial2) : Prop := by
  rcases x with ⟨R,r,I,t,d,n,⟨h⟩⟩
  exact MvPolynomial.psumPart I R (.indiscrete n) = MvPolynomial.psum I R n
/-- a partition and a finite set of variables -/
abbrev JBMonomialSymmetry : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, Σ t : Fintype I, letI := t; Σ d : DecidableEq I, letI := d; Σ n : ℕ, Nat.Partition n
noncomputable abbrev JBMonomialSymmetryProperty (x : JBMonomialSymmetry) : Prop := by
  rcases x with ⟨R,r,I,t,d,n,μ⟩
  exact MvPolynomial.IsSymmetric (MvPolynomial.msymm I R μ)
/-- two group-like elements of a Hopf algebra -/
abbrev JBGroupLikeUnitProduct : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : Type, Σ s : Ring A, letI := s; Σ b : HopfAlgebra R A, letI := b; GroupLike R A × GroupLike R A
noncomputable abbrev JBGroupLikeUnitProductProperty (x : JBGroupLikeUnitProduct) : Prop := by
  rcases x with ⟨R,r,A,s,b,x,y⟩
  exact GroupLike.toUnits R (x*y) = GroupLike.toUnits R x * GroupLike.toUnits R y
/-- two elements of a bialgebra -/
abbrev JBBialgebraCounitSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : Type, Σ s : Ring A, letI := s; Σ b : Bialgebra R A, letI := b; A × A
noncomputable abbrev JBBialgebraCounitSumProperty (x : JBBialgebraCounitSum) : Prop := by
  rcases x with ⟨R,r,A,s,b,x,y⟩
  exact let f := Bialgebra.counitBialgHom R A; f (x+y) = f x + f y
/-- a support bound and an assignment of coefficient and variable values -/
abbrev JBGenericVariableAssignment : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, Σ J : Type, Σ t : DecidableEq J, letI := t; Σ d : DecidableEq R, letI := d; Σ m : I → Finset (J →₀ ℕ), (((Σ i : I, ↥(m i)) ⊕ J) → R) × I
noncomputable abbrev JBGenericVariableAssignmentProperty (x : JBGenericVariableAssignment) : Prop := by
  rcases x with ⟨R,r,I,J,t,d,m,f,i⟩
  exact FreeCommRing.lift f (FirstOrder.Ring.genericPolyMap m i) = MvPolynomial.eval (f ∘ Sum.inr) (((FirstOrder.Ring.mvPolynomialSupportLEEquiv m).symm (f ∘ Sum.inl)).1 i)
/-- a family of coordinates in a field -/
abbrev JBAffineSpectrumPoint : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ I : Type, I → K
noncomputable abbrev JBAffineSpectrumPointProperty (x : JBAffineSpectrumPoint) : Prop := by
  rcases x with ⟨K,k,I,x⟩
  exact (MvPolynomial.pointToPoint (k := K) x).asIdeal = MvPolynomial.vanishingIdeal K ({x} : Set (I → K))
/-- a degree over a domain of characteristic different from two -/
abbrev JBChebyshevDegree : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PLift (IsDomain R) × PLift (NeZero (2 : R)) × ℕ
noncomputable abbrev JBChebyshevDegreeProperty (x : JBChebyshevDegree) : Prop := by
  rcases x with ⟨R,r,⟨h⟩,⟨k⟩,n⟩
  exact ((Polynomial.Chebyshev.chebyshevTsequence R) n).degree = (n : WithBot ℕ)
/-- a class modulo a nonempty list of scalars -/
abbrev JBListQuotientInner : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ u : R, Σ l : List R, M ⧸ (Ideal.ofList (u :: l) • ⊤ : Submodule R M)
noncomputable abbrev JBListQuotientInnerProperty (x : JBListQuotientInner) : Prop := by
  rcases x with ⟨R,r,M,m,a,u,l,x⟩
  exact let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M u l; e.symm (e x) = x
/-- a class modulo a nonempty list of scalars -/
abbrev JBListQuotientOuter : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Type, Σ m : AddCommGroup M, letI := m; Σ a : Module R M, letI := a; Σ u : R, Σ l : List R, M ⧸ (Ideal.ofList (u :: l) • ⊤ : Submodule R M)
noncomputable abbrev JBListQuotientOuterProperty (x : JBListQuotientOuter) : Prop := by
  rcases x with ⟨R,r,M,m,a,u,l,x⟩
  exact let e := Submodule.quotOfListConsSMulTopEquivQuotSMulTopOuter M u l; e.symm (e x) = x
/-- an integral element of a field extension -/
abbrev JBIntegralPowerBasis : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ x : S, PLift (IsIntegral R x)
noncomputable abbrev JBIntegralPowerBasisProperty (x : JBIntegralPowerBasis) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,⟨h⟩⟩
  exact ((Algebra.adjoin.powerBasis h).gen : S) = x
/-- an integral element generating the extension -/
abbrev JBIntegralTopPowerBasis : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ x : S, PLift (IsIntegral R x) × PLift (Algebra.adjoin R ({x} : Set S) = ⊤)
noncomputable abbrev JBIntegralTopPowerBasisProperty (x : JBIntegralTopPowerBasis) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,⟨h⟩,⟨k⟩⟩
  exact (PowerBasis.ofAdjoinEqTop h k).gen = x
/-- an element of a localization at one element -/
abbrev JBAwayPolynomialPresentation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ u : R, PLift (IsLocalization.Away u S) × S
noncomputable abbrev JBAwayPolynomialPresentationProperty (x : JBAwayPolynomialPresentation) : Prop := by
  rcases x with ⟨R,r,S,s,a,u,⟨h⟩,x⟩
  exact let e := IsLocalization.Away.mvPolynomialQuotientEquiv S u; e (e.symm x) = x
/-- a character of a finite split algebra over a field -/
abbrev JBSplitAlgebraPoint : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (Algebra.IsFiniteSplit R S) × (S →ₐ[R] R)
noncomputable abbrev JBSplitAlgebraPointProperty (x : JBSplitAlgebraPoint) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨h⟩,x⟩
  exact let e := Algebra.IsFiniteSplit.algHomEquivPrimeSpectrum R S; e.symm (e x) = x
/-- Marked stage symmetry. -/
noncomputable abbrev ModuleStageSymmetry (R : Type) [Ring R] (I : Type) [Preorder I] : Type 1 :=
  Σ d : ModuleDiagram R I, letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; {e : ∀ i, d.F i ≃ₗ[R] d.F i // ∀ i j h, (e j).toLinearMap.comp (d.map i j h) = (d.map i j h).comp (e i).toLinearMap} × Module.DirectLimit d.F d.map
noncomputable abbrev ModuleStageSymmetryOf {I R : Type} [Ring R] [Preorder I] (d : ModuleDiagram R I) (x : ModuleStageSymmetry R I) : Prop := x.1 = d
noncomputable abbrev ModuleSymmetryMap {I R : Type} [Ring R] [Preorder I] (x : ModuleStageSymmetry R I) : ModuleDiagramLimit R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; ⟨d, Module.DirectLimit.map (f := d.map) (f' := d.map) (fun i => (x.2.1.val i).toLinearMap) x.2.1.property x.2.2⟩
noncomputable abbrev ModuleSymmetryTransport {I R : Type} [Ring R] [Preorder I] (x : ModuleStageSymmetry R I) : ModuleDiagramLimit R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; ⟨d, Module.DirectLimit.congr (f := d.map) (f' := d.map) x.2.1.val x.2.1.property x.2.2⟩
/-- Marked stage symmetry. -/
noncomputable abbrev RingStageSymmetry (I : Type) [Preorder I] : Type 1 :=
  Σ d : RingDiagram I, letI := d.str0; letI := Classical.typeDecidableEq I; {e : ∀ i, d.F i ≃+* d.F i // ∀ i j h, (e j).toRingHom.comp (d.map i j h) = (d.map i j h).comp (e i).toRingHom} × Ring.DirectLimit d.F (fun i j h => d.map i j h)
noncomputable abbrev RingStageSymmetryOf {I : Type} [Preorder I] (d : RingDiagram I) (x : RingStageSymmetry I) : Prop := x.1 = d
noncomputable abbrev RingSymmetryMap {I : Type} [Preorder I] (x : RingStageSymmetry I) : RingDiagramLimit I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; ⟨d, Ring.DirectLimit.map (f := d.map) (f' := d.map) (fun i => (x.2.1.val i).toRingHom) x.2.1.property x.2.2⟩
noncomputable abbrev RingSymmetryTransport {I : Type} [Preorder I] (x : RingStageSymmetry I) : RingDiagramLimit I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; ⟨d, Ring.DirectLimit.congr (f := d.map) (f' := d.map) x.2.1.val x.2.1.property x.2.2⟩
/-- Marked stage symmetry. -/
noncomputable abbrev GroupStageSymmetry (I : Type) [Preorder I] : Type 1 :=
  Σ d : GroupDiagram I, letI := d.str0; letI := Classical.typeDecidableEq I; {e : ∀ i, d.F i ≃+ d.F i // ∀ i j h, (e j).toAddMonoidHom.comp (d.map i j h) = (d.map i j h).comp (e i).toAddMonoidHom} × AddCommGroup.DirectLimit d.F d.map
noncomputable abbrev GroupStageSymmetryOf {I : Type} [Preorder I] (d : GroupDiagram I) (x : GroupStageSymmetry I) : Prop := x.1 = d
noncomputable abbrev GroupSymmetryMap {I : Type} [Preorder I] (x : GroupStageSymmetry I) : GroupDiagramLimit I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; ⟨d, AddCommGroup.DirectLimit.map (f := d.map) (f' := d.map) (fun i => (x.2.1.val i).toAddMonoidHom) x.2.1.property x.2.2⟩
noncomputable abbrev GroupSymmetryTransport {I : Type} [Preorder I] (x : GroupStageSymmetry I) : GroupDiagramLimit I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; ⟨d, AddCommGroup.DirectLimit.congr (f := d.map) (f' := d.map) x.2.1.val x.2.1.property x.2.2⟩
/-- Stage equivalence class. -/
noncomputable abbrev ModuleStageClass (R : Type) [Ring R] (I : Type) [Preorder I] : Type 1 :=
  Σ d : ModuleDiagram R I, letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; DirectLimit d.F d.map
noncomputable abbrev ModuleStageClassOf {I R : Type} [Ring R] [Preorder I] (d : ModuleDiagram R I) (x : ModuleStageClass R I) : Prop := x.1 = d
noncomputable abbrev ModuleStageCanonical {I R : Type} [Ring R] [Preorder I] (x : ModuleDiagramLimit R I) : ModuleStageClass R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, (Module.DirectLimit.linearEquiv d.F d.map) x.2⟩
noncomputable abbrev ModuleStageInduced {I R : Type} [Ring R] [Preorder I] (x : ModuleDiagramLimit R I) : ModuleStageClass R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, Module.DirectLimit.lift R I d.F d.map (DirectLimit.Module.of R I d.F d.map) (fun _ _ _ _ => .symm <| DirectLimit.eq_of_le ..) x.2⟩
noncomputable abbrev ModuleStageClassCanonical {I R : Type} [Ring R] [Preorder I] (x : ModuleStageClass R I) : ModuleDiagramLimit R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, (Module.DirectLimit.linearEquiv d.F d.map).symm x.2⟩
noncomputable abbrev ModuleStageClassInduced {I R : Type} [Ring R] [Preorder I] (x : ModuleStageClass R I) : ModuleDiagramLimit R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, DirectLimit.Module.lift R I d.F d.map (Module.DirectLimit.of R I d.F d.map) (fun _ _ _ _ => Module.DirectLimit.of_f ..) x.2⟩
/-- Stage equivalence class. -/
noncomputable abbrev RingStageClass (I : Type) [Preorder I] : Type 1 :=
  Σ d : RingDiagram I, letI := d.str0; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; DirectLimit d.F d.map
noncomputable abbrev RingStageClassOf {I : Type} [Preorder I] (d : RingDiagram I) (x : RingStageClass I) : Prop := x.1 = d
noncomputable abbrev RingStageCanonical {I : Type} [Preorder I] (x : RingDiagramLimit I) : RingStageClass I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, (Ring.DirectLimit.ringEquiv d.F d.map) x.2⟩
noncomputable abbrev RingStageInduced {I : Type} [Preorder I] (x : RingDiagramLimit I) : RingStageClass I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, Ring.DirectLimit.lift d.F (fun i j h => d.map i j h) _ (DirectLimit.Ring.of d.F d.map) (fun _ _ _ _ => .symm <| DirectLimit.eq_of_le ..) x.2⟩
noncomputable abbrev RingStageClassCanonical {I : Type} [Preorder I] (x : RingStageClass I) : RingDiagramLimit I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, (Ring.DirectLimit.ringEquiv d.F d.map).symm x.2⟩
noncomputable abbrev RingStageClassInduced {I : Type} [Preorder I] (x : RingStageClass I) : RingDiagramLimit I := let d := x.1; letI := d.str0; letI := Classical.typeDecidableEq I; letI := d.directed; letI := d.inhabited; letI := d.coherent; ⟨d, DirectLimit.Ring.lift d.F d.map _ (Ring.DirectLimit.of d.F (fun i j h => d.map i j h)) (fun _ _ _ _ => Ring.DirectLimit.of_f ..) x.2⟩
/-- Character pullback input. -/
noncomputable abbrev ModuleCharacterInput (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type 1 :=
  Σ N : ModuleCat.{0} R, (M →ₗ[R] N) × CharacterModule N
noncomputable abbrev ModuleCharacterPullback {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleCharacterInput R M) : CharacterModuleData M := CharacterModule.dual x.2.1 x.2.2
noncomputable abbrev ModuleCharacterComposite {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : ModuleCharacterInput R M) : CharacterModuleData M := AddMonoidHom.comp x.2.2 x.2.1.toAddMonoidHom
/-- Pointed additive cocone. -/
noncomputable abbrev GroupCoconeInput (A : Type) [AddCommGroup A] : Type 1 :=
  Σ I : Preord.{0}, Σ d : GroupDiagram I, letI := d.str0; {g : ∀ i, d.F i →+ A // ∀ i j h x, g j (d.map i j h x) = g i x} × (Σ i, d.F i)
noncomputable abbrev GroupCoconeValue {A : Type} [AddCommGroup A] (x : GroupCoconeInput A) : A := let d := x.2.1; letI := d.str0; let g := x.2.2.1; let z := x.2.2.2; g.val z.1 z.2
noncomputable abbrev GroupCoconeLift {A : Type} [AddCommGroup A] (x : GroupCoconeInput A) : A := let d := x.2.1; letI := d.str0; let g := x.2.2.1; let z := x.2.2.2; letI := Classical.typeDecidableEq x.1; AddCommGroup.DirectLimit.lift d.F d.map A g.val g.property (AddCommGroup.DirectLimit.of d.F d.map z.1 z.2)
/-- Nonunital star ring endomorphism. -/
noncomputable abbrev StarEndWithoutUnit (R : Type) [Ring R] [StarRing R] : Type :=
  NonUnitalStarRingHom R R
noncomputable abbrev StarEndForgetUnit {R : Type} [Ring R] [StarRing R] (f : ChosenStarRingAuto R) : StarEndWithoutUnit R := StarRingEquiv.toNonUnitalStarRingHom f
noncomputable abbrev StarEndSquare {R : Type} [Ring R] [StarRing R] (f : StarEndWithoutUnit R) : StarEndWithoutUnit R := NonUnitalStarRingHom.comp f f
noncomputable abbrev StarEndAutoSquare {R : Type} [Ring R] [StarRing R] (f : ChosenStarRingAuto R) : ChosenStarRingAuto R := StarRingEquiv.trans f f
noncomputable abbrev StarEndReverse {R : Type} [Ring R] [StarRing R] (f : ChosenStarRingAuto R) : ChosenStarRingAuto R := f.symm
noncomputable abbrev StarEndInversePair {R : Type} [Ring R] [StarRing R] (f : ChosenStarRingAuto R) : ChosenStarRingAuto R := StarRingEquiv.ofStarRingHom f.toNonUnitalStarRingHom f.symm.toNonUnitalStarRingHom f.symm_apply_apply f.apply_symm_apply
noncomputable abbrev StarEndRecover {R : Type} [Ring R] [StarRing R] (f : ChosenStarRingAuto R) : ChosenStarRingAuto R := StarRingEquiv.ofBijective f.toNonUnitalStarRingHom f.bijective
noncomputable abbrev StarEndAfterId {R : Type} [Ring R] [StarRing R] (f : ChosenStarRingAuto R) : ChosenStarRingAuto R := StarRingEquiv.trans StarRingEquiv.refl f
noncomputable abbrev StarEndAfterNonId {R : Type} [Ring R] [StarRing R] (f : StarEndWithoutUnit R) : StarEndWithoutUnit R := NonUnitalStarRingHom.comp f (NonUnitalStarRingHom.id R)
/-- Star monoid automorphism. -/
noncomputable abbrev StarMonoidSymmetry (M : Type) [Monoid M] [StarMul M] : Type :=
  StarMulEquiv M M
/-- Unitary monoid element. -/
noncomputable abbrev StarMonoidUnitary (M : Type) [Monoid M] [StarMul M] : Type :=
  unitary M
noncomputable abbrev StarSymmetrySquare {M : Type} [Monoid M] [StarMul M] (f : StarMonoidSymmetry M) : StarMonoidSymmetry M := StarMulEquiv.trans f f
noncomputable abbrev StarSymmetryId {M : Type} [Monoid M] [StarMul M] (f : StarMonoidSymmetry M) : StarMonoidSymmetry M := StarMulEquiv.trans (StarMulEquiv.refl M) f
noncomputable abbrev StarSymmetryRecover {M : Type} [Monoid M] [StarMul M] (f : StarMonoidSymmetry M) : StarMonoidSymmetry M := StarMulEquiv.ofBijective (StarMulEquiv.toStarMonoidHom f) f.bijective
noncomputable abbrev StarSymmetryPair {M : Type} [Monoid M] [StarMul M] (f : StarMonoidSymmetry M) : StarMonoidSymmetry M := StarMulEquiv.ofStarMonoidHom f.toStarMonoidHom f.symm.toStarMonoidHom (by ext x; exact f.symm_apply_apply x) (by ext x; exact f.apply_symm_apply x)
noncomputable abbrev StarSymmetryUnitary {M : Type} [Monoid M] [StarMul M] (f : StarMonoidSymmetry M) (x : StarMonoidUnitary M) : StarMonoidUnitary M := Unitary.mapEquiv f x
noncomputable abbrev StarSymmetryIterated {M : Type} [Monoid M] [StarMul M] (f : StarMonoidSymmetry M) (x : StarMonoidUnitary M) : StarMonoidUnitary M := Unitary.mapEquiv f (Unitary.mapEquiv f x)
/-- Nested star subalgebra pair. -/
noncomputable abbrev StarSubalgebraAtOne (R A : Type) [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] : Type :=
  Σ S : StarSubalgebra R A, {T : NonUnitalStarSubalgebra R A // S.toNonUnitalStarSubalgebra ≤ T}
noncomputable abbrev StarSubalgebraUnderlying {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : StarSubalgebraAtOne R A) : ChosenNonUnitalStarSubalgebra R A := x.2.val
noncomputable abbrev StarSubalgebraRestore {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : StarSubalgebraAtOne R A) : ChosenNonUnitalStarSubalgebra R A := (NonUnitalStarSubalgebra.toStarSubalgebra x.2.val (x.2.property x.1.one_mem')).toNonUnitalStarSubalgebra
noncomputable abbrev StarSubalgebraClosure {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : StarSubalgebraAtOne R A) : ChosenNonUnitalStarSubalgebra R A := NonUnitalSubalgebra.toNonUnitalStarSubalgebra x.2.val.toNonUnitalSubalgebra (fun _ hx => x.2.val.star_mem' hx)
noncomputable abbrev StarSubalgebraInner {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : StarSubalgebraAtOne R A) : ChosenNonUnitalStarSubalgebra R A := StarSubalgebra.toNonUnitalStarSubalgebra x.1
noncomputable abbrev StarSubalgebraConvert {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : StarSubalgebraAtOne R A) : ChosenNonUnitalStarSubalgebra R A := NonUnitalStarSubalgebra.ofClass x.1
/-- Paired star preimage problem. -/
noncomputable abbrev ParallelStarInputs (R A : Type) [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] : Type :=
  (NonUnitalStarAlgHom R A A × NonUnitalStarSubalgebra R A) × (NonUnitalStarAlgHom R A A × NonUnitalStarSubalgebra R A)
noncomputable abbrev ParallelStarPullback {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : ParallelStarInputs R A) : ChosenNonUnitalStarSubalgebra R A := NonUnitalStarSubalgebra.comap (NonUnitalStarAlgHom.prod x.1.1 x.2.1) (NonUnitalStarSubalgebra.prod x.1.2 x.2.2)
noncomputable abbrev ParallelStarIntersection {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : ParallelStarInputs R A) : ChosenNonUnitalStarSubalgebra R A := (NonUnitalStarSubalgebra.comap x.1.1 x.1.2) ⊓ (NonUnitalStarSubalgebra.comap x.2.1 x.2.2)
/-- Restricted star endomorphism pair. -/
noncomputable abbrev RestrictedStarPair (R A : Type) [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] : Type :=
  Σ S : NonUnitalStarSubalgebra R A, {f : NonUnitalStarAlgHom R A A // ∀ x, f x ∈ S} × {g : NonUnitalStarAlgHom R A A // ∀ x, g x ∈ S}
noncomputable abbrev ParallelStarEqualizer {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : RestrictedStarPair R A) : ChosenNonUnitalStarSubalgebra R A := NonUnitalStarAlgHom.equalizer x.2.1.val x.2.2.val
noncomputable abbrev ParallelStarRestricted {A R : Type} [CommRing R] [StarRing R] [Ring A] [StarRing A] [Algebra R A] [JAStarAlgebra R A] (x : RestrictedStarPair R A) : ChosenNonUnitalStarSubalgebra R A := NonUnitalStarAlgHom.equalizer (NonUnitalStarAlgHom.codRestrict x.2.1.val x.1 x.2.1.property) (NonUnitalStarAlgHom.codRestrict x.2.2.val x.1 x.2.2.property)
/-- Additive word substitution. -/
noncomputable abbrev AddMagmaSubstitution (M : Type) [AddSemigroup M] : Type :=
  (M → M) × FreeAddMagma M
noncomputable abbrev AddMagmaBefore {M : Type} [AddSemigroup M] (x : AddMagmaSubstitution M) : FreeAddSemigroup M := FreeAddMagma.toFreeAddSemigroup (FreeAddMagma.map x.1 x.2)
noncomputable abbrev AddMagmaAfter {M : Type} [AddSemigroup M] (x : AddMagmaSubstitution M) : FreeAddSemigroup M := FreeAddSemigroup.map x.1 (FreeAddMagma.toFreeAddSemigroup x.2)
noncomputable abbrev AddMagmaQuot {M : Type} [AddSemigroup M] (x : AddMagmaSubstitution M) : FreeAddSemigroup M := FreeAddMagmaAssocQuotientEquiv M (AddMagma.FreeAddSemigroup.map (FreeAddMagma.map x.1) (AddMagma.FreeAddSemigroup.of x.2))
noncomputable abbrev AddMagmaValue {M : Type} [AddSemigroup M] (x : AddMagmaSubstitution M) : M := FreeAddMagma.lift x.1 x.2
noncomputable abbrev AddMagmaLift {M : Type} [AddSemigroup M] (x : AddMagmaSubstitution M) : M := AddMagma.FreeAddSemigroup.lift (FreeAddMagma.lift x.1) (AddMagma.FreeAddSemigroup.of x.2)
/-- Multiplicative word substitution. -/
noncomputable abbrev MulMagmaSubstitution (M : Type) [Semigroup M] : Type :=
  (M → M) × FreeMagma M
noncomputable abbrev MulMagmaBefore {M : Type} [Semigroup M] (x : MulMagmaSubstitution M) : FreeSemigroup M := FreeMagma.toFreeSemigroup (FreeMagma.map x.1 x.2)
noncomputable abbrev MulMagmaAfter {M : Type} [Semigroup M] (x : MulMagmaSubstitution M) : FreeSemigroup M := FreeSemigroup.map x.1 (FreeMagma.toFreeSemigroup x.2)
noncomputable abbrev MulMagmaQuot {M : Type} [Semigroup M] (x : MulMagmaSubstitution M) : FreeSemigroup M := FreeMagmaAssocQuotientEquiv M (Magma.AssocQuotient.map (FreeMagma.map x.1) (Magma.AssocQuotient.of x.2))
noncomputable abbrev MulMagmaValue {M : Type} [Semigroup M] (x : MulMagmaSubstitution M) : M := FreeMagma.lift x.1 x.2
noncomputable abbrev MulMagmaLift {M : Type} [Semigroup M] (x : MulMagmaSubstitution M) : M := Magma.AssocQuotient.lift (FreeMagma.lift x.1) (Magma.AssocQuotient.of x.2)
/-- Free additive monoid word. -/
noncomputable abbrev AddMonoidLetterWord (X : Type) : Type :=
  FreeAddMonoid X
/-- Additive word relabeling. -/
noncomputable abbrev AddMonoidRelabel (X : Type) : Type :=
  (X ≃ X) × FreeAddMonoid X
/-- Extended additive word. -/
noncomputable abbrev AddExtendedMonoidWord (X : Type) : Type :=
  WithZero (FreeAddSemigroup X)
noncomputable abbrev AddMonoidWordRelabel {X : Type} (x : AddMonoidRelabel X) : AddMonoidLetterWord X := FreeAddMonoid.freeAddMonoidCongr x.1 x.2
noncomputable abbrev AddMonoidWordRecursive {X : Type} (x : AddMonoidRelabel X) : AddMonoidLetterWord X := FreeAddMonoid.recOn (motive := fun _ => FreeAddMonoid X) x.2 0 (fun a _ r => FreeAddMonoid.of (x.1 a) + r)
noncomputable abbrev AddMonoidWordExtend {X : Type} (x : AddMonoidLetterWord X) : AddExtendedMonoidWord X := FreeAddMonoid.equivWithZeroFreeAddSemigroup x
noncomputable abbrev AddMonoidWordRead {X : Type} (x : AddExtendedMonoidWord X) : AddMonoidLetterWord X := FreeAddMonoid.equivWithZeroFreeAddSemigroup.symm x
noncomputable abbrev AddMonoidWordTail {X : Type} (x : AddMonoidLetterWord X) : AddMonoidLetterWord X := FreeAddMonoid.casesOn (motive := fun _ => FreeAddMonoid X) x 0 (fun _ t => t)
noncomputable abbrev AddMonoidWordDrop {X : Type} (x : AddMonoidLetterWord X) : AddMonoidLetterWord X := FreeAddMonoid.ofList (x.toList.drop 1)
/-- Free monoid word. -/
noncomputable abbrev MulMonoidLetterWord (X : Type) : Type :=
  FreeMonoid X
/-- Multiplicative word relabeling. -/
noncomputable abbrev MulMonoidRelabel (X : Type) : Type :=
  (X ≃ X) × FreeMonoid X
/-- Extended multiplicative word. -/
noncomputable abbrev MulExtendedMonoidWord (X : Type) : Type :=
  WithOne (FreeSemigroup X)
noncomputable abbrev MulMonoidWordRelabel {X : Type} (x : MulMonoidRelabel X) : MulMonoidLetterWord X := FreeMonoid.freeMonoidCongr x.1 x.2
noncomputable abbrev MulMonoidWordRecursive {X : Type} (x : MulMonoidRelabel X) : MulMonoidLetterWord X := FreeMonoid.recOn (motive := fun _ => FreeMonoid X) x.2 1 (fun a _ r => FreeMonoid.of (x.1 a) * r)
noncomputable abbrev MulMonoidWordExtend {X : Type} (x : MulMonoidLetterWord X) : MulExtendedMonoidWord X := FreeMonoid.equivWithOneFreeSemigroup x
noncomputable abbrev MulMonoidWordRead {X : Type} (x : MulExtendedMonoidWord X) : MulMonoidLetterWord X := FreeMonoid.equivWithOneFreeSemigroup.symm x
noncomputable abbrev MulMonoidWordTail {X : Type} (x : MulMonoidLetterWord X) : MulMonoidLetterWord X := FreeMonoid.casesOn (motive := fun _ => FreeMonoid X) x 1 (fun _ t => t)
noncomputable abbrev MulMonoidWordDrop {X : Type} (x : MulMonoidLetterWord X) : MulMonoidLetterWord X := FreeMonoid.ofList (x.toList.drop 1)
/-- Partial additive substitution. -/
noncomputable abbrev AddPartialSubstitution (X : Type) : Type :=
  (X → Option X) × FreeAddMagma X
/-- Additive substitution outcome. -/
noncomputable abbrev AddSubstitutionOutcome (X : Type) : Type :=
  Option (FreeAddSemigroup X)
noncomputable abbrev AddPartialBefore {X : Type} (x : AddPartialSubstitution X) : AddSubstitutionOutcome X := Option.map FreeAddMagma.toFreeAddSemigroup (FreeAddMagma.traverse x.1 x.2)
noncomputable abbrev AddPartialAfter {X : Type} (x : AddPartialSubstitution X) : AddSubstitutionOutcome X := FreeAddSemigroup.traverse x.1 (FreeAddMagma.toFreeAddSemigroup x.2)
/-- Partial multiplicative substitution. -/
noncomputable abbrev MulPartialSubstitution (X : Type) : Type :=
  (X → Option X) × FreeMagma X
/-- Multiplicative substitution outcome. -/
noncomputable abbrev MulSubstitutionOutcome (X : Type) : Type :=
  Option (FreeSemigroup X)
noncomputable abbrev MulPartialBefore {X : Type} (x : MulPartialSubstitution X) : MulSubstitutionOutcome X := Option.map FreeMagma.toFreeSemigroup (FreeMagma.traverse x.1 x.2)
noncomputable abbrev MulPartialAfter {X : Type} (x : MulPartialSubstitution X) : MulSubstitutionOutcome X := FreeSemigroup.traverse x.1 (FreeMagma.toFreeSemigroup x.2)
/-- Sylow restriction datum. -/
noncomputable abbrev SylowRestriction (G : Type) [Group G] : Type :=
  Σ p : Nat.Primes, Σ H : Subgroup G, {P : Sylow p.val G // P.toSubgroup ≤ H}
/-- Nested subgroup pair. -/
noncomputable abbrev NestedGroupCarrier (G : Type) [Group G] : Type :=
  Σ H : Subgroup G, Subgroup H
noncomputable abbrev SylowResCarrier {G : Type} [Group G] (x : SylowRestriction G) : NestedGroupCarrier G := let H := x.2.1; let P := x.2.2.val; ⟨H, (Sylow.subtype P x.2.2.property).toSubgroup⟩
noncomputable abbrev SylowResComap {G : Type} [Group G] (x : SylowRestriction G) : NestedGroupCarrier G := let H := x.2.1; let P := x.2.2.val; ⟨H, (Sylow.comapOfInjective P H.subtype Subtype.coe_injective (by rw [Subgroup.range_subtype]; exact x.2.2.property)).toSubgroup⟩
noncomputable abbrev SylowResKernel {G : Type} [Group G] (x : SylowRestriction G) : NestedGroupCarrier G := let H := x.2.1; let P := x.2.2.val; ⟨H, (Sylow.comapOfKerIsPGroup P H.subtype (IsPGroup.ker_isPGroup_of_injective Subtype.coe_injective) (by rw [Subgroup.range_subtype]; exact x.2.2.property)).toSubgroup⟩
noncomputable abbrev SylowResPlain {G : Type} [Group G] (x : SylowRestriction G) : NestedGroupCarrier G := let H := x.2.1; let P := x.2.2.val; ⟨H, P.toSubgroup.subgroupOf H⟩
/-- Prime marked sylow subgroup. -/
noncomputable abbrev PrimeSylowPair (G : Type) [Group G] [Finite G] : Type :=
  Σ p : Nat.Primes, Sylow p.val G
noncomputable abbrev SylowCardRecognition {G : Type} [Group G] [Finite G] (x : PrimeSylowPair G) : PrimeSylowPair G := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; let P := x.2; ⟨x.1, Sylow.ofCard (p := x.1.val) P.toSubgroup (Sylow.card_eq_multiplicity P)⟩
noncomputable abbrev SylowIndexRecognition {G : Type} [Group G] [Finite G] (x : PrimeSylowPair G) : PrimeSylowPair G := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; let P := x.2; ⟨x.1, IsPGroup.toSylow P.isPGroup' (Sylow.not_dvd_index P)⟩
/-- Sylow conjugation datum. -/
noncomputable abbrev SylowConjugator (G : Type) [Group G] [Finite G] : Type :=
  Σ p : Nat.Primes, Sylow p.val G × G
noncomputable abbrev SylowConjugate {G : Type} [Group G] [Finite G] (x : SylowConjugator G) : Set G := ((x.2.2 • x.2.1 : Sylow x.1.val G).toSubgroup : Set G)
noncomputable abbrev SylowPush {G : Type} [Group G] [Finite G] (x : SylowConjugator G) : Set G := letI : Fact x.1.val.Prime := ⟨x.1.property⟩; let f := MulAut.conj x.2.2; ((Sylow.mapSurjective (f := f.toMonoidHom) f.surjective x.2.1).toSubgroup : Set G)
/-- Pointed sylow conjugation datum. -/
noncomputable abbrev MarkedSylowConjugator (G : Type) [Group G] [Finite G] : Type :=
  Σ p : Nat.Primes, Σ P : Sylow p.val G, P × G
noncomputable abbrev SylowMemberImage {G : Type} [Group G] [Finite G] (x : MarkedSylowConjugator G) : G := (Sylow.equivSMul x.2.1 x.2.2.2 x.2.2.1).val
noncomputable abbrev SylowMemberConjugate {G : Type} [Group G] [Finite G] (x : MarkedSylowConjugator G) : G := MulAut.conj x.2.2.2 x.2.2.1.val
/-- a completed scalar and a ring element -/
abbrev JBAdicPureTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, AdicCompletion I R × R
noncomputable abbrev JBAdicPureTensorProperty (x : JBAdicPureTensor) : Prop := by
  rcases x with ⟨R,r,I,c,x⟩
  exact AdicCompletion.ofTensorProduct I R (TensorProduct.tmul R c x) = c • AdicCompletion.of I R x
/-- a completed element of a Noetherian ring -/
abbrev JBAdicNoetherian : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, PLift (IsNoetherianRing R) × AdicCompletion I R
noncomputable abbrev JBAdicNoetherianProperty (x : JBAdicNoetherian) : Prop := by
  rcases x with ⟨R,r,I,⟨h⟩,x⟩
  exact let e := AdicCompletion.ofTensorProductEquivOfFiniteNoetherian I R; e (e.symm x) = x
/-- an ideal power included into the ring after completion -/
abbrev JBAdicPowerInclusion : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ _I : Ideal R, ℕ
noncomputable abbrev JBAdicPowerInclusionProperty (x : JBAdicPowerInclusion) : Prop := by
  rcases x with ⟨R,r,I,n⟩
  exact Function.Injective (AdicCompletion.ofPowSMul I R n)
/-- a surjective algebra endomorphism and an argument -/
abbrev JBAdicKernel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : S →ₐ[R] S, PLift (Function.Surjective f) × S
noncomputable abbrev JBAdicKernelProperty (x : JBAdicKernel) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,h,x⟩
  exact AdicCompletion.kerProj h.down (AdicCompletion.of (RingHom.ker f) S x) = f x
/-- a compatible family of linear maps with an index and an argument -/
abbrev JBAdicCompatibleLinear : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ f : ∀ n : ℕ, R →ₗ[R] R ⧸ (I ^ n • ⊤ : Submodule R R), PLift (∀ {i j : ℕ} (h : i ≤ j), (AdicCompletion.transitionMap I R h).comp (f j) = f i) × ℕ × R
noncomputable abbrev JBAdicCompatibleLinearProperty (x : JBAdicCompatibleLinear) : Prop := by
  rcases x with ⟨R,r,I,f,h,n,x⟩
  exact (AdicCompletion.lift I f h.down x).val n = f n x
/-- a compatible family of ring maps with a degree and an argument -/
abbrev JBAdicCompatibleRing : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ f : ∀ n : ℕ, R →+* R ⧸ I ^ n, PLift (∀ {i j : ℕ} (h : i ≤ j), (Ideal.Quotient.factorPow I h).comp (f j) = f i) × ℕ × R
noncomputable abbrev JBAdicCompatibleRingProperty (x : JBAdicCompatibleRing) : Prop := by
  rcases x with ⟨R,r,I,f,h,n,x⟩
  exact AdicCompletion.evalₐ I n (AdicCompletion.liftRingHom I f h.down x) = f n x
/-- a compatible family of algebra maps with a degree and an argument -/
abbrev JBAdicCompatibleAlgebra : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ f : ∀ n : ℕ, R →ₐ[R] R ⧸ I ^ n, PLift (∀ {i j : ℕ} (h : i ≤ j), (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right (I := I) h)).comp (f j) = f i) × ℕ × R
noncomputable abbrev JBAdicCompatibleAlgebraProperty (x : JBAdicCompatibleAlgebra) : Prop := by
  rcases x with ⟨R,r,I,f,h,n,x⟩
  exact AdicCompletion.evalₐ I n (AdicCompletion.liftAlgHom I f h.down x) = f n x
/-- a localized element of an algebra over the base ring -/
abbrev JBLocalizationTensorLeft : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ M : Submonoid R, Localization (Algebra.algebraMapSubmonoid S M)
noncomputable abbrev JBLocalizationTensorLeftProperty (x : JBLocalizationTensorLeft) : Prop := by
  rcases x with ⟨R,r,S,s,a,M,x⟩
  exact let e := Localization.tensorLeftAlgEquiv M S; e (e.symm x) = x
/-- a localized element of an algebra over the base ring -/
abbrev JBLocalizationTensorRight : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ M : Submonoid R, Localization (Algebra.algebraMapSubmonoid S M)
noncomputable abbrev JBLocalizationTensorRightProperty (x : JBLocalizationTensorRight) : Prop := by
  rcases x with ⟨R,r,S,s,a,M,x⟩
  exact let e := Localization.tensorRightAlgEquiv M S; e (e.symm x) = x
/-- a localized element of an algebra viewed as a module -/
abbrev JBLocalizedModuleTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ M : Submonoid R, LocalizedModule M S
noncomputable abbrev JBLocalizedModuleTensorProperty (x : JBLocalizedModuleTensor) : Prop := by
  rcases x with ⟨R,r,S,s,a,M,x⟩
  exact let e := LocalizedModule.equivTensorProduct M S; e.symm (e x) = x
/-- an element of a chosen fraction ring -/
abbrev JBFractionRingComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (IsFractionRing R S) × S
noncomputable abbrev JBFractionRingComparisonProperty (x : JBFractionRingComparison) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨h⟩,x⟩
  exact (FractionRing.algEquiv R S).symm x = (Localization.algEquiv (nonZeroDivisors R) S).symm x
/-- a denominator set on one component of the product of two copies of a ring -/
abbrev JBLocEval : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Submonoid R
noncomputable abbrev JBLocEvalProperty (x : JBLocEval) : Prop := by
  rcases x with ⟨R,r,M⟩
  exact Function.Bijective (Localization.mapPiEvalRingHom (R := fun _ : Fin 2 => R) (i := 0) M)
/-- a prime on one component of the product of two copies of a ring -/
abbrev JBLocPrimeEval : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PrimeSpectrum R
noncomputable abbrev JBLocPrimeEvalProperty (x : JBLocPrimeEval) : Prop := by
  rcases x with ⟨R,r,P⟩
  exact Function.Bijective (Localization.AtPrime.mapPiEvalRingHom (R := fun _ : Fin 2 => R) (i := 0) P.asIdeal)
/-- an element at a prime of a localized ring -/
abbrev JBLocIterated : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Submonoid R, Σ P : PrimeSpectrum (Localization M), Localization.AtPrime P.asIdeal
noncomputable abbrev JBLocIteratedProperty (x : JBLocIterated) : Prop := by
  rcases x with ⟨R,r,M,P,x⟩
  exact let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization M P.asIdeal; e (e.symm x) = x
/-- a denominator set and two ideals -/
abbrev JBLocFrame : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Submonoid R × Ideal R × Ideal R
noncomputable abbrev JBLocFrameProperty (x : JBLocFrame) : Prop := by
  rcases x with ⟨R,r,M,I,J⟩
  exact let f := IsLocalization.mapFrameHom M (Localization M); f (I ⊓ J) = f I ⊓ f J
/-- a fraction in a principal localization after changing the base ring -/
abbrev JBLocPrincipalTensor0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ x : R, Localization.Away (algebraMap R S x)
noncomputable abbrev JBLocPrincipalTensor0Property (x : JBLocPrincipalTensor0) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,z⟩
  exact let e := IsLocalization.Away.tensorEquiv S x (Localization.Away x); e (e.symm z) = z
/-- a fraction in a principal localization after changing the base ring -/
abbrev JBLocPrincipalTensor1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ x : R, Localization.Away (algebraMap R S x)
noncomputable abbrev JBLocPrincipalTensor1Property (x : JBLocPrincipalTensor1) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,z⟩
  exact letI : Algebra S (TensorProduct R (Localization.Away x) S) := Algebra.TensorProduct.rightAlgebra; let e := IsLocalization.Away.tensorRightEquiv S x (Localization.Away x); e (e.symm z) = z
/-- a tensor with a principal localization -/
abbrev JBLocPrincipalTensorElement : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ x : R, TensorProduct R S (Localization.Away x)
noncomputable abbrev JBLocPrincipalTensorElementProperty (x : JBLocPrincipalTensorElement) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,z⟩
  exact let e := IsLocalization.Away.tensorProductEquivTMulRight R S x (Localization.Away x); e.symm (e z) = z
/-- an element of a principal localization -/
abbrev JBLocPrincipalRoot : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ x : R, Localization.Away x
noncomputable abbrev JBLocPrincipalRootProperty (x : JBLocPrincipalRoot) : Prop := by
  rcases x with ⟨R,r,x,z⟩
  exact let e := Localization.awayEquivAdjoin x; e.symm (e z) = z
/-- a linear endomorphism and a module fraction -/
abbrev JBLocalizedLinearEvaluation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ M : Submonoid R, (S →ₗ[R] S) × S × M
noncomputable abbrev JBLocalizedLinearEvaluationProperty (x : JBLocalizedLinearEvaluation) : Prop := by
  rcases x with ⟨R,r,S,s,a,M,f,x,b⟩
  exact LocalizedModule.map M f (LocalizedModule.mk x b) = LocalizedModule.mk (f x) b
/-- a common denominator and two numerators -/
abbrev JBLocAdditive : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ M : Submonoid R, M × R × R
noncomputable abbrev JBLocAdditiveProperty (x : JBLocAdditive) : Prop := by
  rcases x with ⟨R,r,M,b,x,y⟩
  exact Localization.mkAddMonoidHom b (x+y) = Localization.mk x b + Localization.mk y b
/-- a ring map taking the denominator to an invertible element with chosen inverse, a numerator and an exponent -/
abbrev JBLocAwayLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ f : R →+* S, Σ x : R, Σ v : S, PLift (f x * v = 1) × R × ℕ
noncomputable abbrev JBLocAwayLiftProperty (x : JBLocAwayLift) : Prop := by
  rcases x with ⟨R,r,S,s,f,x,v,h,y,n⟩
  exact Localization.awayLift f x (isUnit_iff_exists_inv.mpr ⟨v,h.down⟩) (Localization.mk y ⟨x ^ n,n,rfl⟩) = f y * v ^ n
/-- an algebra endomorphism, a denominator and a scalar -/
abbrev JBLocAwayMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; (S →ₐ[R] S) × S × R
noncomputable abbrev JBLocAwayMapProperty (x : JBLocAwayMap) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,x,c⟩
  exact Localization.awayMapₐ f x (algebraMap R (Localization.Away x) c) = algebraMap R (Localization.Away (f x)) c
/-- a prime preserving algebra automorphism and a localized element -/
abbrev JBLocalPrimeScalar : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ Q : PrimeSpectrum S, Σ f : S ≃ₐ[R] S, PLift (Q.asIdeal = Q.asIdeal.comap f) × Localization.AtPrime Q.asIdeal
noncomputable abbrev JBLocalPrimeScalarProperty (x : JBLocalPrimeScalar) : Prop := by
  rcases x with ⟨R,r,S,s,a,Q,f,h,x⟩
  exact Localization.localAlgEquiv Q.asIdeal Q.asIdeal f h.down x = Localization.localRingEquiv Q.asIdeal Q.asIdeal f.toRingEquiv h.down x
/-- a prime preserving algebra automorphism, compatible localizations and a marked fraction -/
abbrev JBLocalPrimeBase : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum R, Σ Q : PrimeSpectrum S, Σ h : PLift (Q.asIdeal.LiesOver P.asIdeal), letI := h.down; Σ b : Algebra (Localization.AtPrime P.asIdeal) (Localization.AtPrime Q.asIdeal), letI := b; PLift (IsScalarTower R (Localization.AtPrime P.asIdeal) (Localization.AtPrime Q.asIdeal)) × Σ f : S ≃ₐ[R] S, PLift (Q.asIdeal = Q.asIdeal.comap f) × Localization.AtPrime Q.asIdeal
noncomputable abbrev JBLocalPrimeBaseProperty (x : JBLocalPrimeBase) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,Q,⟨h⟩,b,⟨t⟩,f,w,x⟩
  exact Localization.localAlgEquiv' P.asIdeal Q.asIdeal Q.asIdeal f w.down x = Localization.localAlgHom' P.asIdeal Q.asIdeal Q.asIdeal f.toAlgHom w.down x ∧ Localization.localAlgHom' P.asIdeal Q.asIdeal Q.asIdeal f.toAlgHom w.down x = Localization.localAlgHom Q.asIdeal Q.asIdeal f.toAlgHom w.down x
/-- a Witt vector over the field of two elements -/
abbrev JBWittPadicEquivalence : Type _ := WittVector 2 (ZMod 2)
noncomputable abbrev JBWittPadicEquivalenceProperty (x : JBWittPadicEquivalence) : Prop := by
  exact WittVector.equiv 2 x = WittVector.toPadicInt 2 x
/-- a finite Archimedean class of rational Hahn series -/
abbrev JBHahnLexicographicCoordinate : Type _ := FiniteArchimedeanClass (Lex (HahnSeries ℤ ℚ))
noncomputable abbrev JBHahnLexicographicCoordinateProperty (x : JBHahnLexicographicCoordinate) : Prop := by
  exact HahnSeries.finiteArchimedeanClassOrderIsoLex ℤ ℚ x = HahnSeries.finiteArchimedeanClassOrderHomLex ℤ ℚ x
/-- a two-sided ideal in a possibly noncommutative ring -/
abbrev JBTwoIdealCorrespondence0 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; TwoSidedIdeal R
noncomputable abbrev JBTwoIdealCorrespondence0Property (x : JBTwoIdealCorrespondence0) : Prop := by
  rcases x with ⟨R,r,I⟩
  exact let e := TwoSidedIdeal.orderIsoRingCon (R := R); e.symm (e I) = I
/-- a two-sided ideal in a possibly noncommutative ring -/
abbrev JBTwoIdealCorrespondence1 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; TwoSidedIdeal R
noncomputable abbrev JBTwoIdealCorrespondence1Property (x : JBTwoIdealCorrespondence1) : Prop := by
  rcases x with ⟨R,r,I⟩
  exact let e := TwoSidedIdeal.orderIsoIsTwoSided (R := R); e.symm (e I) = I
/-- a two-sided ideal in a possibly noncommutative ring -/
abbrev JBTwoIdealCorrespondence2 : Type _ := Σ R : Type, Σ r : Ring R, letI := r; TwoSidedIdeal R
noncomputable abbrev JBTwoIdealCorrespondence2Property (x : JBTwoIdealCorrespondence2) : Prop := by
  rcases x with ⟨R,r,I⟩
  exact let e := TwoSidedIdeal.opOrderIso (R := R); e.symm (e I) = I
/-- a two-sided ideal in a ring -/
abbrev JBTwoIdealOp : Type _ := Σ R : Type, Σ r : Ring R, letI := r; TwoSidedIdeal R
noncomputable abbrev JBTwoIdealOpProperty (x : JBTwoIdealOp) : Prop := by
  rcases x with ⟨R,r,I⟩
  exact I.op.unop = I
/-- two two-sided ideals in a ring -/
abbrev JBTwoIdealOrder : Type _ := Σ R : Type, Σ r : Ring R, letI := r; TwoSidedIdeal R × TwoSidedIdeal R
noncomputable abbrev JBTwoIdealOrderProperty (x : JBTwoIdealOrder) : Prop := by
  rcases x with ⟨R,r,I,J⟩
  exact TwoSidedIdeal.coeOrderEmbedding I ≤ TwoSidedIdeal.coeOrderEmbedding J ↔ I ≤ J
/-- a ring map and a two-sided ideal of the source -/
abbrev JBTwoIdealImage : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ S : Type, Σ s : Ring S, letI := s; (R →+* S) × TwoSidedIdeal R
noncomputable abbrev JBTwoIdealImageProperty (x : JBTwoIdealImage) : Prop := by
  rcases x with ⟨R,r,S,s,f,I⟩
  exact TwoSidedIdeal.map f I = TwoSidedIdeal.span (f '' (I : Set R))
/-- a ring map, a target ideal and an element -/
abbrev JBTwoIdealInverse : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ S : Type, Σ s : Ring S, letI := s; (R →+* S) × TwoSidedIdeal S × R
noncomputable abbrev JBTwoIdealInverseProperty (x : JBTwoIdealInverse) : Prop := by
  rcases x with ⟨R,r,S,s,f,J,x⟩
  exact x ∈ TwoSidedIdeal.comap f J ↔ f x ∈ J
/-- a ring isomorphism and a source ideal -/
abbrev JBTwoIdealEquiv : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ S : Type, Σ s : Ring S, letI := s; (R ≃+* S) × TwoSidedIdeal R
noncomputable abbrev JBTwoIdealEquivProperty (x : JBTwoIdealEquiv) : Prop := by
  rcases x with ⟨R,r,S,s,e,I⟩
  exact e.mapTwoSidedIdeal I = TwoSidedIdeal.comap e.symm I
/-- a ring map and a source element -/
abbrev JBTwoIdealKernel : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ S : Type, Σ s : Ring S, letI := s; (R →+* S) × R
noncomputable abbrev JBTwoIdealKernelProperty (x : JBTwoIdealKernel) : Prop := by
  rcases x with ⟨R,r,S,s,f,x⟩
  exact x ∈ TwoSidedIdeal.ker f ↔ f x = 0
/-- an element of a two-sided ideal -/
abbrev JBTwoIdealInclusion : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ I : TwoSidedIdeal R, I
noncomputable abbrev JBTwoIdealInclusionProperty (x : JBTwoIdealInclusion) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact I.subtype x = I.coeAddMonoidHom x ∧ I.subtypeMop x = MulOpposite.op x.val
/-- a two-sided ideal and a ring element -/
abbrev JBTwoIdealOpposite : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ _I : TwoSidedIdeal R, R
noncomputable abbrev JBTwoIdealOppositeProperty (x : JBTwoIdealOpposite) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact MulOpposite.op x ∈ TwoSidedIdeal.asIdealOpposite I ↔ x ∈ I
/-- an ideal in a commutative ring and a ring element -/
abbrev JBTwoIdealBundle : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Ideal R × R
noncomputable abbrev JBTwoIdealBundleProperty (x : JBTwoIdealBundle) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact x ∈ I.toTwoSided ↔ x ∈ I
/-- an ideal of a commutative ring -/
abbrev JBTwoIdealComm : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Ideal R
noncomputable abbrev JBTwoIdealCommProperty (x : JBTwoIdealComm) : Prop := by
  rcases x with ⟨R,r,I⟩
  exact TwoSidedIdeal.orderIsoIdeal (TwoSidedIdeal.fromIdeal I) = I
/-- a two-sided ideal and a marked element -/
abbrev JBTwoIdealCarrier : Type _ := Σ R : Type, Σ r : Ring R, letI := r; TwoSidedIdeal R × R
noncomputable abbrev JBTwoIdealCarrierProperty (x : JBTwoIdealCarrier) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact x ∈ TwoSidedIdeal.mk' (I : Set R) I.zero_mem I.add_mem I.neg_mem (fun {_ _} h => I.mul_mem_left _ _ h) (fun {_ _} h => I.mul_mem_right _ _ h) ↔ x ∈ I
section JBFiniteEtaleObjectsModels
open CategoryTheory CommAlgCat
/-- a finite etale algebra with a marked element -/
abbrev JBEtaleObject : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (Module.Finite R S) × PLift (Algebra.Etale R S) × S
noncomputable abbrev JBEtaleObjectProperty (x : JBEtaleObject) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨h⟩,⟨g⟩,x⟩
  exact let A := FiniteEtale.of R S; CommAlgCat.finite R A.obj ∧ CommAlgCat.etale R A.obj ∧ (FiniteEtale.ofHom (AlgHom.id R S)).hom.hom x = x
/-- a finite etale algebra with a marked algebra automorphism -/
abbrev JBEtaleIso : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (Module.Finite R S) × PLift (Algebra.Etale R S) × (S ≃ₐ[R] S)
noncomputable abbrev JBEtaleIsoProperty (x : JBEtaleIso) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨h⟩,⟨g⟩,f⟩
  exact let A := FiniteEtale.of R S; let e := FiniteEtale.isoMk (S := A) (T := A) f; e.hom ≫ e.inv = 𝟙 A
/-- a finite etale algebra over a commutative ring -/
abbrev JBEtaleBaseSelf : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; FiniteEtale.{0} R
noncomputable abbrev JBEtaleBaseSelfProperty (x : JBEtaleBaseSelf) : Prop := by
  rcases x with ⟨R,r,A⟩
  exact let e := (FiniteEtale.baseChangeSelfIso R).app A; e.hom ≫ e.inv = 𝟙 ((FiniteEtale.baseChange R R).obj A)
end JBFiniteEtaleObjectsModels
section JBFiniteEtaleFibersModels
open CategoryTheory CommAlgCat
/-- an object opposite to a finite etale algebra over a separably closed field -/
abbrev JBEtaleFiber0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsSepClosed K) × (FiniteEtale.{0} K)ᵒᵖ
noncomputable abbrev JBEtaleFiber0Property (x : JBEtaleFiber0) : Prop := by
  rcases x with ⟨K,k,⟨h⟩,A⟩
  exact let e := (FiniteEtale.fiberIsoFiniteSpec K).app A; e.hom ≫ e.inv = 𝟙 ((FiniteEtale.fiber K K).obj A)
/-- an object opposite to a finite etale algebra over a separably closed field -/
abbrev JBEtaleFiber1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsSepClosed K) × (FiniteEtale.{0} K)ᵒᵖ
noncomputable abbrev JBEtaleFiber1Property (x : JBEtaleFiber1) : Prop := by
  rcases x with ⟨K,k,⟨h⟩,A⟩
  exact let e := (FiniteEtale.fiberIsoComp K K).app A; e.hom ≫ e.inv = 𝟙 ((FiniteEtale.fiber K K).obj A)
/-- an object opposite to a finite etale algebra over a separably closed field -/
abbrev JBEtaleFiber2 : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsSepClosed K) × (FiniteEtale.{0} K)ᵒᵖ
noncomputable abbrev JBEtaleFiber2Property (x : JBEtaleFiber2) : Prop := by
  rcases x with ⟨K,k,⟨h⟩,A⟩
  exact let e := (FiniteEtale.fiberIsoBaseChangeFiber K K K).app A; e.hom ≫ e.inv = 𝟙 ((FiniteEtale.fiber K K).obj A)
/-- an object opposite to a finite etale algebra over a separably closed field -/
abbrev JBEtaleSepSpec : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsSepClosed K) × (FiniteEtale.{0} K)ᵒᵖ
noncomputable abbrev JBEtaleSepSpecProperty (x : JBEtaleSepSpec) : Prop := by
  rcases x with ⟨K,k,⟨h⟩,A⟩
  exact (FiniteEtale.equivOfIsSepClosed K).functor.obj A = (FiniteEtale.finiteSpec K).obj A
end JBFiniteEtaleFibersModels
/-- a differential in a tower with formally etale second map -/
abbrev JBEtaleKaehler : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; PLift (Algebra.FormallyEtale S T) × KaehlerDifferential R T
noncomputable abbrev JBEtaleKaehlerProperty (x : JBEtaleKaehler) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨h⟩,x⟩
  exact let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T; e (e.symm x) = x
/-- a first cotangent homology class after localization -/
abbrev JBEtaleHOne : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ M : Submonoid S, PLift (IsLocalization M T) × Algebra.H1Cotangent R T
noncomputable abbrev JBEtaleHOneProperty (x : JBEtaleHOne) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,M,⟨h⟩,x⟩
  exact let e := Algebra.tensorH1CotangentOfIsLocalization R T M; e (e.symm x) = x
/-- a standard etale presentation with a chosen equation index -/
abbrev JBEtalePresentation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; StandardEtalePresentation R S × Fin 2
noncomputable abbrev JBEtalePresentationProperty (x : JBEtalePresentation) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,i⟩
  exact P.toSubmersivePresentation.map i = i
/-- a formally etale extension morphism and a target cotangent vector -/
abbrev JBEtaleCotangentSpace : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ P : Algebra.Extension.{0} R S, Σ Q : Algebra.Extension.{0} R T, Σ f : P.Hom Q, PLift f.toRingHom.FormallyEtale × Q.CotangentSpace
noncomputable abbrev JBEtaleCotangentSpaceProperty (x : JBEtaleCotangentSpace) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,P,Q,f,h,x⟩
  exact let e := Algebra.Extension.tensorCotangentSpaceOfFormallyEtale f h.down; e (e.symm x) = x
/-- a compatible extension morphism inducing a bijection on kernels after base change and a target cotangent class -/
abbrev JBEtaleCotangent : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ P : Algebra.Extension.{0} R S, Σ Q : Algebra.Extension.{0} R T, Σ f : P.Hom Q, Σ j : Algebra P.Ring Q.Ring, letI := j; Σ h : PLift (algebraMap P.Ring Q.Ring = f.toRingHom), PLift (Function.Bijective ((f.mapKer h.down).liftBaseChange Q.Ring)) × Q.Cotangent
noncomputable abbrev JBEtaleCotangentProperty (x : JBEtaleCotangent) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,P,Q,f,j,h,k,x⟩
  exact Algebra.Extension.tensorCotangent f h.down k.down (Algebra.Extension.tensorCotangentInvFun f h.down k.down x) = x
/-- a formally etale extension morphism over a flat base change inducing a kernel bijection with a target homology class -/
abbrev JBEtaleHOneExtension : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ P : Algebra.Extension.{0} R S, Σ Q : Algebra.Extension.{0} R T, Σ f : P.Hom Q, Σ j : Algebra P.Ring Q.Ring, letI := j; Σ h : PLift (algebraMap P.Ring Q.Ring = f.toRingHom), PLift (Function.Bijective ((f.mapKer h.down).liftBaseChange Q.Ring)) × PLift (Module.Flat S T) × PLift f.toRingHom.FormallyEtale × Q.H1Cotangent
noncomputable abbrev JBEtaleHOneExtensionProperty (x : JBEtaleHOneExtension) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,P,Q,f,j,h,k,⟨u⟩,v,x⟩
  exact let e := Algebra.Extension.tensorH1CotangentOfFormallyEtale f h.down v.down k.down; e (e.symm x) = x
/-- a derivation into the algebra -/
abbrev JBKaehlerLinearTest : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Derivation R S S
noncomputable abbrev JBKaehlerLinearTestProperty (x : JBKaehlerLinearTest) : Prop := by
  rcases x with ⟨R,r,S,s,a,x⟩
  exact let e := KaehlerDifferential.linearMapEquivDerivation R S (M := S); e (e.symm x) = x
/-- an endomorphism of the module of differentials -/
abbrev JBKaehlerEndTest : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Module.End S (KaehlerDifferential R S)
noncomputable abbrev JBKaehlerEndTestProperty (x : JBKaehlerEndTest) : Prop := by
  rcases x with ⟨R,r,S,s,a,x⟩
  exact let e := KaehlerDifferential.endEquiv R S; e.symm (e x) = x
/-- a derivation into the module of differentials -/
abbrev JBKaehlerDerTest : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Derivation R S (KaehlerDifferential R S)
noncomputable abbrev JBKaehlerDerTestProperty (x : JBKaehlerDerTest) : Prop := by
  rcases x with ⟨R,r,S,s,a,x⟩
  exact let e := KaehlerDifferential.endEquivDerivation' R S; e.symm (e x) = x
/-- an element of the module of differentials -/
abbrev JBKaehlerQuotTest : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; KaehlerDifferential R S
noncomputable abbrev JBKaehlerQuotTestProperty (x : JBKaehlerQuotTest) : Prop := by
  rcases x with ⟨R,r,S,s,a,x⟩
  exact let e := KaehlerDifferential.quotKerTotalEquiv R S; e (e.symm x) = x
/-- two elements of a commutative algebra -/
abbrev JBKaehlerDLinearMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; S × S
noncomputable abbrev JBKaehlerDLinearMapProperty (x : JBKaehlerDLinearMap) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,y⟩
  exact let f := KaehlerDifferential.DLinearMap R S; f (x+y) = f x + f y
/-- two elements of the diagonal ideal -/
abbrev JBKaehlerfromIdeal : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; ↥(KaehlerDifferential.ideal R S) × ↥(KaehlerDifferential.ideal R S)
noncomputable abbrev JBKaehlerfromIdealProperty (x : JBKaehlerfromIdeal) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,y⟩
  exact let f := KaehlerDifferential.fromIdeal R S; f (x+y) = f x + f y
/-- a differential over a polynomial ring -/
abbrev JBPolyDifferentialTest : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; KaehlerDifferential R (Polynomial R)
noncomputable abbrev JBPolyDifferentialTestProperty (x : JBPolyDifferentialTest) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact let e := KaehlerDifferential.polynomialEquiv R; e.symm (e x) = x
/-- a multivariable polynomial differential -/
abbrev JBMPolyDifferentialTest0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, KaehlerDifferential R (MvPolynomial I R)
noncomputable abbrev JBMPolyDifferentialTest0Property (x : JBMPolyDifferentialTest0) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact let e := KaehlerDifferential.mvPolynomialEquiv R I; e.symm (e x) = x
/-- a multivariable polynomial differential -/
abbrev JBMPolyDifferentialTest1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Type, KaehlerDifferential R (MvPolynomial I R)
noncomputable abbrev JBMPolyDifferentialTest1Property (x : JBMPolyDifferentialTest1) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact let e := (KaehlerDifferential.mvPolynomialBasis R I).repr; e.symm (e x) = x
/-- two classes in first cotangent homology -/
abbrev JBCotangentBoundarySum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Algebra.H1Cotangent S T × Algebra.H1Cotangent S T
noncomputable abbrev JBCotangentBoundarySumProperty (x : JBCotangentBoundarySum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x,y⟩
  exact let f := Algebra.H1Cotangent.δ R S T; f (x+y) = f x + f y
/-- two cotangent classes in the kernel of the second algebra map -/
abbrev JBCotangentKernelSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; (RingHom.ker (algebraMap S T)).Cotangent × (RingHom.ker (algebraMap S T)).Cotangent
noncomputable abbrev JBCotangentKernelSumProperty (x : JBCotangentKernelSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x,y⟩
  exact let f := KaehlerDifferential.kerCotangentToTensor R S T; f (x+y) = f x + f y
/-- two polynomials in a presentation -/
abbrev JBCotangentAuxSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ I : Type, Σ Q : Algebra.Generators S T I, Q.Ring × Q.Ring
noncomputable abbrev JBCotangentAuxSumProperty (x : JBCotangentAuxSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,I,Q,x,y⟩
  exact let f := Algebra.Generators.H1Cotangent.δAux R Q; f (x+y) = f x + f y
/-- two homology classes for a pair of presentations -/
abbrev JBCotangentPresentedSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ I : Type, Σ Q : Algebra.Generators S T I, Σ J : Type, Σ _P : Algebra.Generators R S J, Q.toExtension.H1Cotangent × Q.toExtension.H1Cotangent
noncomputable abbrev JBCotangentPresentedSumProperty (x : JBCotangentPresentedSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,I,Q,J,P,x,y⟩
  exact let f := Algebra.Generators.H1Cotangent.δ Q P; f (x+y) = f x + f y
/-- a cotangent vector for the composite presentation -/
abbrev JBCompositeCotangentSpace : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ I : Type, Σ Q : Algebra.Generators S T I, Σ J : Type, Σ P : Algebra.Generators R S J, (Q.comp P).toExtension.CotangentSpace
noncomputable abbrev JBCompositeCotangentSpaceProperty (x : JBCompositeCotangentSpace) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,I,Q,J,P,x⟩
  exact let e := Algebra.Generators.CotangentSpace.compEquiv Q P; e.symm (e x) = x
/-- a relative differential in a pushout square -/
abbrev JBPushoutDifferential0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ U : Type, Σ u : CommRing U, letI := u; Σ d : Algebra R U, letI := d; Σ g : Algebra U T, letI := g; Σ m : PLift (IsScalarTower R U T), letI := m.down; PLift (Algebra.IsPushout R S U T) × KaehlerDifferential S T
noncomputable abbrev JBPushoutDifferential0Property (x : JBPushoutDifferential0) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,U,u,d,g,⟨m⟩,⟨h⟩,x⟩
  exact let e := KaehlerDifferential.tensorKaehlerEquiv R S U T; e (e.symm x) = x
/-- a relative differential in a pushout square -/
abbrev JBPushoutDifferential1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ U : Type, Σ u : CommRing U, letI := u; Σ d : Algebra R U, letI := d; Σ g : Algebra U T, letI := g; Σ m : PLift (IsScalarTower R U T), letI := m.down; PLift (Algebra.IsPushout R S U T) × KaehlerDifferential S T
noncomputable abbrev JBPushoutDifferential1Property (x : JBPushoutDifferential1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,U,u,d,g,⟨m⟩,⟨h⟩,x⟩
  exact let e := KaehlerDifferential.tensorKaehlerEquivBase R S U T; e (e.symm x) = x
/-- two elements of the pushout algebra -/
abbrev JBPushoutDerivationSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; Σ U : Type, Σ u : CommRing U, letI := u; Σ d : Algebra R U, letI := d; Σ g : Algebra U T, letI := g; Σ m : PLift (IsScalarTower R U T), letI := m.down; PLift (Algebra.IsPushout R S U T) × T × T
noncomputable abbrev JBPushoutDerivationSumProperty (x : JBPushoutDerivationSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,U,u,d,g,⟨m⟩,⟨h⟩,x,y⟩
  exact let f := KaehlerDifferential.derivationTensorProduct R S U T; f (x+y) = f x + f y
/-- a pair of polynomials with the indicated relation -/
abbrev JBRootalgHomOfDvd : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial S, Σ g : Polynomial S, PLift (g ∣ f)
noncomputable abbrev JBRootalgHomOfDvdProperty (x : JBRootalgHomOfDvd) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,g,⟨h⟩⟩
  exact AdjoinRoot.algHomOfDvd R f g h (AdjoinRoot.root f) = AdjoinRoot.root g
/-- a pair of polynomials with the indicated relation -/
abbrev JBRootalgEquivOfAssociated : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial S, Σ g : Polynomial S, PLift (Associated f g)
noncomputable abbrev JBRootalgEquivOfAssociatedProperty (x : JBRootalgEquivOfAssociated) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,g,⟨h⟩⟩
  exact AdjoinRoot.algEquivOfAssociated R f g h (AdjoinRoot.root f) = AdjoinRoot.root g
/-- a pair of polynomials with the indicated relation -/
abbrev JBRootalgEquivOfEq : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial S, Σ g : Polynomial S, PLift (f = g)
noncomputable abbrev JBRootalgEquivOfEqProperty (x : JBRootalgEquivOfEq) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,g,⟨h⟩⟩
  exact AdjoinRoot.algEquivOfEq R f g h (AdjoinRoot.root f) = AdjoinRoot.root g
/-- a polynomial and a coefficient -/
abbrev JBRootCoefficient : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Polynomial S × S
noncomputable abbrev JBRootCoefficientProperty (x : JBRootCoefficient) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,x⟩
  exact AdjoinRoot.ofAlgHom R f x = AdjoinRoot.of f x
/-- an element of an algebra -/
abbrev JBRootMinpoly : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; S
noncomputable abbrev JBRootMinpolyProperty (x : JBRootMinpoly) : Prop := by
  rcases x with ⟨R,r,S,s,a,x⟩
  exact (AdjoinRoot.Minpoly.toAdjoin R x (AdjoinRoot.root (minpoly R x)) : S) = x
/-- a coefficient map and two compatible polynomials -/
abbrev JBRootmap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ j : R →+* S, Σ f : Polynomial R, Σ g : Polynomial S, PLift (g ∣ f.map j)
noncomputable abbrev JBRootmapProperty (x : JBRootmap) : Prop := by
  rcases x with ⟨R,r,S,s,j,f,g,⟨h⟩⟩
  exact AdjoinRoot.map j f g h (AdjoinRoot.root f) = AdjoinRoot.root g
/-- a coefficient map and two compatible polynomials -/
abbrev JBRootmapAlgHom : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ j : S →ₐ[R] T, Σ f : Polynomial S, Σ g : Polynomial T, PLift (g ∣ f.map j)
noncomputable abbrev JBRootmapAlgHomProperty (x : JBRootmapAlgHom) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,j,f,g,⟨h⟩⟩
  exact AdjoinRoot.mapAlgHom j f g h (AdjoinRoot.root f) = AdjoinRoot.root g
/-- a coefficient map and two compatible polynomials -/
abbrev JBRootmapRingEquiv : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ j : R ≃+* S, Σ f : Polynomial R, Σ g : Polynomial S, PLift (Associated (f.map j) g)
noncomputable abbrev JBRootmapRingEquivProperty (x : JBRootmapRingEquiv) : Prop := by
  rcases x with ⟨R,r,S,s,j,f,g,⟨h⟩⟩
  exact AdjoinRoot.mapRingEquiv j f g h (AdjoinRoot.root f) = AdjoinRoot.root g
/-- a coefficient map and two compatible polynomials -/
abbrev JBRootmapAlgEquiv : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ j : S ≃ₐ[R] T, Σ f : Polynomial S, Σ g : Polynomial T, PLift (Associated (f.map j) g)
noncomputable abbrev JBRootmapAlgEquivProperty (x : JBRootmapAlgEquiv) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,j,f,g,⟨h⟩⟩
  exact AdjoinRoot.mapAlgEquiv j f g h (AdjoinRoot.root f) = AdjoinRoot.root g
/-- a class in a quotient of a root algebra -/
abbrev JBRootQuotient0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ f : Polynomial R, Σ I : Ideal R, AdjoinRoot f ⧸ I.map (AdjoinRoot.of f)
noncomputable abbrev JBRootQuotient0Property (x : JBRootQuotient0) : Prop := by
  rcases x with ⟨R,r,f,I,x⟩
  exact let e := AdjoinRoot.quotMapOfEquivQuotMapCMapMk I f; e.symm (e x) = x
/-- a class in a quotient of a root algebra -/
abbrev JBRootQuotient1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ f : Polynomial R, Σ I : Ideal R, AdjoinRoot f ⧸ (I.map Polynomial.C).map (AdjoinRoot.mk f)
noncomputable abbrev JBRootQuotient1Property (x : JBRootQuotient1) : Prop := by
  rcases x with ⟨R,r,f,I,x⟩
  exact let e := AdjoinRoot.quotMapCMapSpanMkEquivQuotMapCQuotMapMk I f; e.symm (e x) = x
/-- a class in a quotient of a root algebra -/
abbrev JBRootQuotient2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ f : Polynomial R, Σ I : Ideal R, AdjoinRoot f ⧸ I.map (AdjoinRoot.of f)
noncomputable abbrev JBRootQuotient2Property (x : JBRootQuotient2) : Prop := by
  rcases x with ⟨R,r,f,I,x⟩
  exact let e := AdjoinRoot.quotAdjoinRootEquivQuotPolynomialQuot I f; e.symm (e x) = x
/-- a class in a quotient of a root algebra -/
abbrev JBRootQuotient3 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ f : Polynomial R, Σ I : Ideal R, AdjoinRoot f ⧸ I.map (AdjoinRoot.of f)
noncomputable abbrev JBRootQuotient3Property (x : JBRootQuotient3) : Prop := by
  rcases x with ⟨R,r,f,I,x⟩
  exact let e := AdjoinRoot.quotEquivQuotMap f I; e.symm (e x) = x
/-- a class modulo the extended ideal in an algebra with a power basis -/
abbrev JBPowerBasisQuotient : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ _P : PowerBasis R S, Σ I : Ideal R, S ⧸ I.map (algebraMap R S)
noncomputable abbrev JBPowerBasisQuotientProperty (x : JBPowerBasisQuotient) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,I,x⟩
  exact let e := PowerBasis.quotientEquivQuotientMinpolyMap P I; e.symm (e x) = x
/-- a power basis with a compatible defining equation and an element -/
abbrev JBPowerBasisRoot : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PowerBasis R S, Σ f : Polynomial R, PLift (Polynomial.aeval (AdjoinRoot.root f) (minpoly R P.gen) = 0) × PLift (Polynomial.aeval P.gen f = 0) × S
noncomputable abbrev JBPowerBasisRootProperty (x : JBPowerBasisRoot) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,f,⟨h⟩,⟨k⟩,x⟩
  exact let e := AdjoinRoot.equiv' f P h k; e (e.symm x) = x
/-- an element of an algebra presented by a single polynomial -/
abbrev JBRootRepresentative : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, IsAdjoinRoot S f × S
noncomputable abbrev JBRootRepresentativeProperty (x : JBRootRepresentative) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,h,x⟩
  exact h.map (IsAdjoinRoot.repr h x) = x
/-- an element of a simple algebra with a presentation -/
abbrev JBRootPresentation : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, IsAdjoinRoot S f × S
noncomputable abbrev JBRootPresentationProperty (x : JBRootPresentation) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,h,x⟩
  exact let e := IsAdjoinRoot.adjoinRootAlgEquiv h; e (e.symm x) = x
/-- an element of a monogenic algebra with a monic presentation -/
abbrev JBMonicRootCoordinates : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, IsAdjoinRootMonic S f × S
noncomputable abbrev JBMonicRootCoordinatesProperty (x : JBMonicRootCoordinates) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,h,x⟩
  exact let e := (IsAdjoinRootMonic.basis h).repr; e.symm (e x) = x
/-- two elements of an algebra with a monic presentation -/
abbrev JBMonicRootSum0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, IsAdjoinRootMonic S f × S × S
noncomputable abbrev JBMonicRootSum0Property (x : JBMonicRootSum0) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,h,x,y⟩
  exact let f := IsAdjoinRootMonic.modByMonicHom h; f (x+y) = f x + f y
/-- two elements of an algebra with a monic presentation -/
abbrev JBMonicRootSum1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, IsAdjoinRootMonic S f × S × S
noncomputable abbrev JBMonicRootSum1Property (x : JBMonicRootSum1) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,h,x,y⟩
  exact let f := IsAdjoinRootMonic.liftPolyₗ h (LinearMap.id : Polynomial R →ₗ[R] Polynomial R); f (x+y) = f x + f y
/-- an isomorphism from a polynomial quotient -/
abbrev JBRootEquivalenceModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, (AdjoinRoot f ≃ₐ[R] S)
noncomputable abbrev JBRootEquivalenceModelProperty (x : JBRootEquivalenceModel) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,e⟩
  exact (IsAdjoinRoot.ofAdjoinRootEquiv e).root = e (AdjoinRoot.root f)
/-- an algebra isomorphism and a root presentation -/
abbrev JBRootTransportModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ f : Polynomial R, IsAdjoinRoot S f × (S ≃ₐ[R] T)
noncomputable abbrev JBRootTransportModelProperty (x : JBRootTransportModel) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,f,h,e⟩
  exact (IsAdjoinRoot.ofAlgEquiv h e).root = e h.root
/-- a presentation and a zero of its polynomial in the target -/
abbrev JBRootLiftModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ f : Polynomial R, IsAdjoinRoot S f × (Σ x : T, PLift (Polynomial.aeval x f = 0))
noncomputable abbrev JBRootLiftModelProperty (x : JBRootLiftModel) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,f,h,x,⟨k⟩⟩
  exact IsAdjoinRoot.liftHom h x k h.root = x
/-- an integral primitive element of a field extension -/
abbrev JBPrimitiveModel0 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ x : S, PLift (IsIntegral R x) × PLift (IntermediateField.adjoin R ({x} : Set S) = ⊤)
noncomputable abbrev JBPrimitiveModel0Property (x : JBPrimitiveModel0) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,⟨h⟩,⟨k⟩⟩
  exact (IsAdjoinRoot.mkOfPrimitiveElement h k).root = x
/-- an integral primitive element of a field extension -/
abbrev JBPrimitiveModel1 : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ x : S, PLift (IsIntegral R x) × PLift (IntermediateField.adjoin R ({x} : Set S) = ⊤)
noncomputable abbrev JBPrimitiveModel1Property (x : JBPrimitiveModel1) : Prop := by
  rcases x with ⟨R,r,S,s,a,x,⟨h⟩,⟨k⟩⟩
  exact (IsAdjoinRootMonic.mkOfPrimitiveElement h k).root = x
/-- an algebra map from a nonzero polynomial quotient to a field -/
abbrev JBRootEvaluation : Type _ := Σ R : Type, Σ r : Field R, letI := r; Σ S : Type, Σ s : Field S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, PLift (f ≠ 0) × (AdjoinRoot f →ₐ[R] S)
noncomputable abbrev JBRootEvaluationProperty (x : JBRootEvaluation) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,⟨h⟩,x⟩
  exact let e := AdjoinRoot.equiv S R f h; e.symm (e x) = x
/-- an integral generator over an integrally closed domain -/
abbrev JBIntegralModel0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (IsDomain R) × PLift (IsDomain S) × PLift (Module.IsTorsionFree R S) × PLift (IsIntegrallyClosed R) × (Σ x : S, PLift (IsIntegral R x) × PLift (Algebra.adjoin R ({x} : Set S) = ⊤))
noncomputable abbrev JBIntegralModel0Property (x : JBIntegralModel0) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨d⟩,⟨e⟩,⟨t⟩,⟨c⟩,x,⟨h⟩,⟨k⟩⟩
  exact (IsAdjoinRoot.mkOfAdjoinEqTop h k).root = x
/-- an integral generator over an integrally closed domain -/
abbrev JBIntegralModel1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (IsDomain R) × PLift (IsDomain S) × PLift (Module.IsTorsionFree R S) × PLift (IsIntegrallyClosed R) × (Σ x : S, PLift (IsIntegral R x) × PLift (Algebra.adjoin R ({x} : Set S) = ⊤))
noncomputable abbrev JBIntegralModel1Property (x : JBIntegralModel1) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨d⟩,⟨e⟩,⟨t⟩,⟨c⟩,x,⟨h⟩,⟨k⟩⟩
  exact (IsAdjoinRootMonic.mkOfAdjoinEqTop h k).root = x
/-- a generator of a finite free algebra -/
abbrev JBFreeMonicModel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (Module.Finite R S) × PLift (Module.Free R S) × (Σ x : S, PLift (Algebra.adjoin R ({x} : Set S) = ⊤))
noncomputable abbrev JBFreeMonicModelProperty (x : JBFreeMonicModel) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨d⟩,⟨e⟩,x,⟨h⟩⟩
  exact (IsAdjoinRootMonic.mkOfAdjoinEqTop' h).root = x
/-- a monic presentation of an algebra -/
abbrev JBMonicPowerGenerator : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ f : Polynomial R, IsAdjoinRootMonic S f
noncomputable abbrev JBMonicPowerGeneratorProperty (x : JBMonicPowerGenerator) : Prop := by
  rcases x with ⟨R,r,S,s,a,f,h⟩
  exact (IsAdjoinRootMonic.powerBasis h).gen = h.root
/-- an element of a polynomial quotient after scalar extension -/
abbrev JBTensorRootCoordinates : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ f : Polynomial S, Σ g : Polynomial (TensorProduct R T S), PLift (f.map (Algebra.TensorProduct.includeRight : S →ₐ[R] TensorProduct R T S).toRingHom = g) × AdjoinRoot g
noncomputable abbrev JBTensorRootCoordinatesProperty (x : JBTensorRootCoordinates) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,f,g,⟨h⟩,x⟩
  exact let e := AdjoinRoot.tensorAlgEquiv f g h; e (e.symm x) = x
/-- a vector for a submersive presentation -/
abbrev JBSubmersiveCoords0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ J : Type, Σ j : PLift (Finite J), letI := j.down; Σ P : Algebra.SubmersivePresentation R S I J, P.toExtension.Cotangent
noncomputable abbrev JBSubmersiveCoords0Property (x : JBSubmersiveCoords0) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,J,⟨j⟩,P,x⟩
  exact let e := P.cotangentEquiv; e.symm (e x) = x
/-- a vector for a submersive presentation -/
abbrev JBSubmersiveCoords1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ J : Type, Σ j : PLift (Finite J), letI := j.down; Σ P : Algebra.SubmersivePresentation R S I J, P.toExtension.Cotangent
noncomputable abbrev JBSubmersiveCoords1Property (x : JBSubmersiveCoords1) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,J,⟨j⟩,P,x⟩
  exact let e := P.basisCotangent.repr; e.symm (e x) = x
/-- a vector for a submersive presentation -/
abbrev JBSubmersiveCoords2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ J : Type, Σ j : PLift (Finite J), letI := j.down; Σ _P : Algebra.SubmersivePresentation R S I J, KaehlerDifferential R S
noncomputable abbrev JBSubmersiveCoords2Property (x : JBSubmersiveCoords2) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,J,⟨j⟩,P,x⟩
  exact let e := P.basisKaehler.repr; e.symm (e x) = x
/-- a differential with an injective indexing of the complementary variables -/
abbrev JBSubmersiveChosenComplement : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ I : Type, Σ J : Type, Σ j : PLift (Finite J), letI := j.down; Σ P : Algebra.SubmersivePresentation R S I J, Σ K : Type, Σ f : K → I, PLift (Function.Injective f) × PLift (IsCompl (Set.range f) (Set.range P.map)) × KaehlerDifferential R S
noncomputable abbrev JBSubmersiveChosenComplementProperty (x : JBSubmersiveChosenComplement) : Prop := by
  rcases x with ⟨R,r,S,s,a,I,J,⟨j⟩,P,K,f,⟨h⟩,⟨k⟩,x⟩
  exact let e := (P.basisKaehlerOfIsCompl h k).repr; e.symm (e x) = x
/-- a cotangent class in the standard localization presentation -/
abbrev JBLocalizationCotangentBasis : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ u : R, Σ h : PLift (IsLocalization.Away u S), letI := h.down; (Algebra.Generators.localizationAway S u).toExtension.Cotangent
noncomputable abbrev JBLocalizationCotangentBasisProperty (x : JBLocalizationCotangentBasis) : Prop := by
  rcases x with ⟨R,r,S,s,a,u,⟨h⟩,x⟩
  exact let e := (Algebra.Generators.basisCotangentAway S u).repr; e.symm (e x) = x
/-- a first cotangent homology class computed in a formally smooth extension -/
abbrev JBSmoothExtensionHomology : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : Algebra.Extension.{0} R S, PLift (Algebra.FormallySmooth R P.Ring) × P.H1Cotangent
noncomputable abbrev JBSmoothExtensionHomologyProperty (x : JBSmoothExtensionHomology) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,⟨h⟩,x⟩
  exact let e := Algebra.Extension.equivH1CotangentOfFormallySmooth P; e.symm (e x) = x
/-- two infinitesimal elements and a target extension -/
abbrev JBInfinitesimalLiftSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : Algebra.Extension.{0} R S, PLift (Algebra.FormallySmooth R P.Ring) × Algebra.Extension.{0} R S × P.infinitesimal.Ring × P.infinitesimal.Ring
noncomputable abbrev JBInfinitesimalLiftSumProperty (x : JBInfinitesimalLiftSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,⟨h⟩,Q,x,y⟩
  exact let f := (Algebra.Extension.homInfinitesimal P Q).toRingHom; f (x+y) = f x + f y
/-- a differential after base change to the target algebra -/
abbrev JBKernelSquareTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; TensorProduct S T (KaehlerDifferential R S)
noncomputable abbrev JBKernelSquareTensorProperty (x : JBKernelSquareTensor) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x⟩
  exact let e := tensorKaehlerQuotKerSqEquiv R S T; e (e.symm x) = x
/-- two elements of the quotient by the square of the kernel -/
abbrev JBSquaredKernelSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; (S ⧸ (RingHom.ker (algebraMap S T) ^ 2)) × (S ⧸ (RingHom.ker (algebraMap S T) ^ 2))
noncomputable abbrev JBSquaredKernelSumProperty (x : JBSquaredKernelSum) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,x,y⟩
  exact let f := derivationQuotKerSq R S T; f (x+y) = f x + f y
/-- a linear retraction over a square zero quotient -/
abbrev JBSquareZeroSection0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; PLift (RingHom.ker (algebraMap S T) ^ 2 = ⊥) × PLift (Function.Surjective (algebraMap S T)) × (Σ m : TensorProduct S T (KaehlerDifferential R S) →ₗ[S] ↥(RingHom.ker (algebraMap S T)), PLift (m.comp (KaehlerDifferential.kerToTensor R S T) = LinearMap.id))
noncomputable abbrev JBSquareZeroSection0Property (x : JBSquareZeroSection0) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨z⟩,⟨d⟩,m,⟨e⟩⟩
  exact (IsScalarTower.toAlgHom R S T).comp (sectionOfRetractionKerToTensor m e z d) = AlgHom.id R T
/-- a linear retraction over a square zero quotient -/
abbrev JBSquareZeroSection1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; PLift (RingHom.ker (algebraMap S T) ^ 2 = ⊥) × PLift (Function.Surjective (algebraMap S T)) × (Σ m : TensorProduct S T (KaehlerDifferential R S) →ₗ[S] ↥(RingHom.ker (algebraMap S T)), PLift (m.comp (KaehlerDifferential.kerToTensor R S T) = LinearMap.id) × (Σ u : T → S, PLift (∀ x, algebraMap S T (u x) = x)))
noncomputable abbrev JBSquareZeroSection1Property (x : JBSquareZeroSection1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨z⟩,⟨d⟩,m,⟨e⟩,u,⟨j⟩⟩
  exact (IsScalarTower.toAlgHom R S T).comp (sectionOfRetractionKerToTensorAux m e u j z) = AlgHom.id R T
/-- an algebra section of the indicated projection -/
abbrev JBConormalSection0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; PLift (RingHom.ker (algebraMap S T) ^ 2 = ⊥) × PLift (Function.Surjective (algebraMap S T)) × {g : T →ₐ[R] S // (IsScalarTower.toAlgHom R S T).comp g = AlgHom.id R T}
noncomputable abbrev JBConormalSection0Property (x : JBConormalSection0) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨z⟩,⟨d⟩,x⟩
  exact let e := retractionKerToTensorEquivSection (R := R) z d; e (e.symm x) = x
/-- an algebra section of the indicated projection -/
abbrev JBConormalSection1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Σ b : Algebra R T, letI := b; Σ c : Algebra S T, letI := c; Σ l : PLift (IsScalarTower R S T), letI := l.down; PLift (Function.Surjective (algebraMap S T)) × {g : T →ₐ[R] (S ⧸ (RingHom.ker (algebraMap S T) ^ 2)) // (IsScalarTower.toAlgHom R S T).kerSquareLift.comp g = AlgHom.id R T}
noncomputable abbrev JBConormalSection1Property (x : JBConormalSection1) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b,c,⟨l⟩,⟨d⟩,x⟩
  exact let e := retractionKerCotangentToTensorEquivSection (R := R) d; e (e.symm x) = x
/-- a Laurent series over a field -/
abbrev JBLaurentComparison0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; LaurentSeries K
noncomputable abbrev JBLaurentComparison0Property (x : JBLaurentComparison0) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.LaurentSeriesRingEquiv K; e.symm (e x) = x
/-- a Laurent series over a field -/
abbrev JBLaurentComparison1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; LaurentSeries K
noncomputable abbrev JBLaurentComparison1Property (x : JBLaurentComparison1) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.LaurentSeriesAlgEquiv K; e.symm (e x) = x
/-- a Laurent series over a field -/
abbrev JBLaurentComparison2 : Type _ := Σ K : Type, Σ k : Field K, letI := k; LaurentSeries K
noncomputable abbrev JBLaurentComparison2Property (x : JBLaurentComparison2) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.comparePkg K; e (e.symm x) = x
/-- a Laurent series over a field -/
abbrev JBLaurentComparison3 : Type _ := Σ K : Type, Σ k : Field K, letI := k; LaurentSeries K
noncomputable abbrev JBLaurentComparison3Property (x : JBLaurentComparison3) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.ratfuncAdicComplRingEquiv K; e (e.symm x) = x
/-- a power series over a field -/
abbrev JBLaurentIntegralComparison0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; PowerSeries K
noncomputable abbrev JBLaurentIntegralComparison0Property (x : JBLaurentIntegralComparison0) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.powerSeriesRingEquiv K; e.symm (e x) = x
/-- a power series over a field -/
abbrev JBLaurentIntegralComparison1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; PowerSeries K
noncomputable abbrev JBLaurentIntegralComparison1Property (x : JBLaurentIntegralComparison1) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.powerSeriesAlgEquiv K; e.symm (e x) = x
/-- a power series over a field -/
abbrev JBLaurentIntegralComparison2 : Type _ := Σ K : Type, Σ k : Field K, letI := k; PowerSeries K
noncomputable abbrev JBLaurentIntegralComparison2Property (x : JBLaurentIntegralComparison2) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.powerSeriesEquivSubring K; e.symm (e x) = x
/-- a Laurent series and a natural number -/
abbrev JBLaurentCoefficient : Type _ := Σ K : Type, Σ k : Field K, letI := k; LaurentSeries K × ℕ
noncomputable abbrev JBLaurentCoefficientProperty (x : JBLaurentCoefficient) : Prop := by
  rcases x with ⟨K,k,x,n⟩
  exact PowerSeries.coeff n (LaurentSeries.powerSeriesPart x) = x.coeff (x.order + n)
/-- an element of the integral subring of a Laurent series field -/
abbrev JBIntegralLaurentElement : Type _ := Σ K : Type, Σ k : Field K, letI := k; ↥(LaurentSeries.powerSeries_as_subring K)
noncomputable abbrev JBIntegralLaurentElementProperty (x : JBIntegralLaurentElement) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact let e := LaurentSeries.powerSeriesEquivSubring K; e (e.symm x) = x
/-- a power series tested for membership in the ideal of the variable -/
abbrev JBXValuationIdeal : Type _ := Σ K : Type, Σ k : Field K, letI := k; PowerSeries K
noncomputable abbrev JBXValuationIdealProperty (x : JBXValuationIdeal) : Prop := by
  rcases x with ⟨K,k,x⟩
  exact x ∈ (PowerSeries.idealX K).asIdeal ↔ x ∈ Ideal.span ({PowerSeries.X} : Set (PowerSeries K))
/-- Class modulo a relation ideal. -/
noncomputable abbrev RelationIdealClass (R : Type) [CommRing R] : Type :=
  Σ r : R → R → Prop, R ⧸ Ideal.ofRel r
noncomputable abbrev RelationIdealToRing {R : Type} [CommRing R] (x : RelationIdealClass R) : RingQuotClassData R := ⟨x.1,RingQuot.idealQuotientToRingQuot x.1 x.2⟩
noncomputable abbrev RelationIdealUnderlying {R : Type} [CommRing R] (x : RelationIdealClass R) : ChosenRingCongruence R := RingQuot.ringCon x.1
noncomputable abbrev RelationIdealToIdeal {R : Type} [CommRing R] (x : RingQuotClassData R) : RelationIdealClass R := ⟨x.1,RingQuot.ringQuotToIdealQuotient x.1 x.2⟩
noncomputable abbrev RelationIdealEquiv {R : Type} [CommRing R] (x : RingQuotClassData R) : RelationIdealClass R := ⟨x.1,RingQuot.ringQuotEquivIdealQuotient x.1 x.2⟩
/-- Marked quotient transport. -/
noncomputable abbrev MarkedRelationTransport (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  (A ≃ₐ[R] A) × RingQuotClassData A
noncomputable abbrev MarkedRelationOriginal {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : MarkedRelationTransport R A) : RingQuotClassData A := x.2
noncomputable abbrev MarkedRelationRing {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : MarkedRelationTransport R A) : RingQuotClassData A := ⟨fun a b => x.2.1 (x.1.symm a) (x.1.symm b),(RingQuot.equivQuotEquiv x.1.toRingEquiv x.2.1) x.2.2⟩
noncomputable abbrev MarkedRelationRingBack {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : MarkedRelationTransport R A) : RingQuotClassData A := let f := RingQuot.equivQuotEquiv x.1.toRingEquiv x.2.1; ⟨x.2.1,f.symm (f x.2.2)⟩
noncomputable abbrev MarkedRelationAlgebra {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : MarkedRelationTransport R A) : RingQuotClassData A := ⟨fun a b => x.2.1 (x.1.symm a) (x.1.symm b),(RingQuot.algEquivQuotAlgEquiv x.1 x.2.1) x.2.2⟩
noncomputable abbrev MarkedRelationAlgebraBack {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : MarkedRelationTransport R A) : RingQuotClassData A := let f := RingQuot.algEquivQuotAlgEquiv x.1 x.2.1; ⟨x.2.1,f.symm (f x.2.2)⟩
/-- A skew monoid algebra element with a compatible automorphism of the monoid. -/
structure SkewAutomorphismInput (G R : Type) [Monoid G] [Ring R] where
  [act : MulSemiringAction G R]
  [comm : SMulCommClass G ℤ R]
  e : G ≃* G
  compatible : ∀ (g : G) (r : R), g • r = e g • r
  value : SkewMonoidAlgebra R G
/-- Marked skew reindexing. -/
noncomputable abbrev SkewChangeData (G R : Type) [Monoid G] [Ring R] : Type :=
  SkewAutomorphismInput G R
noncomputable abbrev SkewChangeSupport {R G : Type} [Monoid G] [Ring R] (x : SkewChangeData G R) : JASkewAlg G R := SkewMonoidAlgebra.equivMapDomain x.e.toEquiv x.value
noncomputable abbrev SkewChangeAdd {R G : Type} [Monoid G] [Ring R] (x : SkewChangeData G R) : JASkewAlg G R := SkewMonoidAlgebra.domCongr x.e.toEquiv x.value
noncomputable abbrev SkewChangeLinear {R G : Type} [Monoid G] [Ring R] (x : SkewChangeData G R) : JASkewAlg G R := SkewMonoidAlgebra.domLCongr (k := ℤ) x.e.toEquiv x.value
noncomputable abbrev SkewChangeAlgebra {R G : Type} [Monoid G] [Ring R] (x : SkewChangeData G R) : JASkewAlg G R := letI := x.act; letI := x.comm; SkewMonoidAlgebra.domCongrAlg ℤ R (e := x.e) x.compatible x.value
/-- A monoid character and a skew monoid algebra element over a commutative coefficient ring. -/
structure SkewCharacterInput (G R : Type) [Monoid G] [CommRing R] where
  [act : MulSemiringAction G R]
  [comm : SMulCommClass G R R]
  f : G →* R
  value : SkewMonoidAlgebra R G
/-- Marked skew character. -/
noncomputable abbrev SkewEvaluationData (G R : Type) [Monoid G] [CommRing R] : Type :=
  SkewCharacterInput G R
noncomputable abbrev SkewEvaluationCharacter {R G : Type} [Monoid G] [CommRing R] (x : SkewEvaluationData G R) : R := letI := x.act; letI := x.comm; SkewMonoidAlgebra.lift R G R x.f x.value
noncomputable abbrev SkewEvaluationSum {R G : Type} [Monoid G] [CommRing R] (x : SkewEvaluationData G R) : R := SkewMonoidAlgebra.liftNC (AddMonoidHom.id R) x.f x.value
noncomputable abbrev SkewEvaluationRing {R G : Type} [Monoid G] [CommRing R] (x : SkewEvaluationData G R) : R := letI := x.act; letI := x.comm; have h : ∀ {a : R} {b : G}, (b • a) * x.f b = x.f b * a := (by intro a b; rw [show b • a = a from smul_algebraMap b (algebraMap R R a), mul_comm]); SkewMonoidAlgebra.liftNCRingHom (RingHom.id R) x.f h x.value
noncomputable abbrev SkewEvaluationAlgebra {R G : Type} [Monoid G] [CommRing R] (x : SkewEvaluationData G R) : R := letI := x.act; letI := x.comm; have h : ∀ {a : R} {b : G}, (b • a) * x.f b = x.f b * a := (by intro a b; rw [show b • a = a from smul_algebraMap b (algebraMap R R a), mul_comm]); SkewMonoidAlgebra.liftNCAlgHom (Algebra.ofId R R) x.f h x.value
/-- Indexed coefficient. -/
noncomputable abbrev MarkedSingleTerm (G R : Type) [Ring R] : Type :=
  G × R
noncomputable abbrev MarkedSingleCoefficient {R G : Type} [Ring R] (x : MarkedSingleTerm G R) : R := x.2
noncomputable abbrev MarkedSingleSkew {R G : Type} [Ring R] (x : MarkedSingleTerm G R) : R := (SkewMonoidAlgebra.basisSingleOne (G := G) (k := R)).repr (SkewMonoidAlgebra.DistribMulActionHom.single (R := R) x.1 x.2) x.1
noncomputable abbrev MarkedSingleMul {R G : Type} [Ring R] (x : MarkedSingleTerm G R) : R := (MonoidAlgebra.basis G R).repr (MonoidAlgebra.single x.1 x.2) x.1
noncomputable abbrev MarkedSingleAdd {R G : Type} [Ring R] (x : MarkedSingleTerm G R) : R := (AddMonoidAlgebra.basis G R).repr (AddMonoidAlgebra.single x.1 x.2) x.1
/-- Marked module category endomorphism. -/
noncomputable abbrev ModuleCategoryEndInput (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Type :=
  CategoryTheory.End (ModuleCat.of R M) × M
noncomputable abbrev ModuleEndImage {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ModuleCategoryEndInput R M) : M := x.1.hom x.2
noncomputable abbrev ModuleEndTransport {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ModuleCategoryEndInput R M) : M := ModuleCat.endRingEquiv (ModuleCat.of R M) x.1 x.2
/-- Scalar action input. -/
noncomputable abbrev ScalarActionInput (R M : Type) [Ring R] [AddCommGroup M] [Module R M] : Type :=
  R × M
noncomputable abbrev ScalarActionProduct {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ScalarActionInput R M) : M := x.1 • x.2
noncomputable abbrev ScalarActionImage {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ScalarActionInput R M) : M := (ModuleCat.smul (ModuleCat.of R M) x.1).hom x.2
noncomputable abbrev ScalarActionNatural {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ScalarActionInput R M) : M := ((ModuleCat.smulNatTrans R x.1).app (ModuleCat.of R M)).hom x.2
noncomputable abbrev ScalarActionRecover {M R : Type} [Ring R] [AddCommGroup M] [Module R M] (x : ScalarActionInput R M) : M := let φ := ModuleCat.smul (ModuleCat.of R M); let y : ModuleCat.mkOfSMul' φ := x.2; ((ModuleCat.mkOfSMul φ).smul x.1).hom y
section
open CategoryTheory SemimoduleCat.MonoidalCategory
open scoped TensorProduct
/-- Scaled semimodule endomorphism input. -/
noncomputable abbrev SemimoduleTensorInput (R M : Type) [CommRing R] [AddCommGroup M] [Module R M] : Type :=
  CategoryTheory.End (SemimoduleCat.of R M) × R × M
noncomputable abbrev SemimoduleTensorImage {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SemimoduleTensorInput R M) : M := let f := x.1; let r := x.2.1; let m := x.2.2; r • f.hom m
noncomputable abbrev SemimoduleTensorSet {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SemimoduleTensorInput R M) : M := let f := x.1; let r := x.2.1; let m := x.2.2; r • (SemimoduleCat.homEquiv f) m
noncomputable abbrev SemimoduleTensorAdd {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SemimoduleTensorInput R M) : M := let f := x.1; let r := x.2.1; let m := x.2.2; r • (SemimoduleCat.homAddEquiv f) m
noncomputable abbrev SemimoduleTensorLinear {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SemimoduleTensorInput R M) : M := let f := x.1; let r := x.2.1; let m := x.2.2; r • (SemimoduleCat.homLinearEquiv (S := R) f) m
noncomputable abbrev SemimoduleTensorLeft {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SemimoduleTensorInput R M) : M := let N := SemimoduleCat.of R M; let S := SemimoduleCat.of R R; let f := x.1; let r := x.2.1; let m := x.2.2; (leftUnitor N).hom.hom ((whiskerLeft S f).hom (r ⊗ₜ[R] m))
noncomputable abbrev SemimoduleTensorRight {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SemimoduleTensorInput R M) : M := let N := SemimoduleCat.of R M; let S := SemimoduleCat.of R R; let f := x.1; let r := x.2.1; let m := x.2.2; (rightUnitor N).hom.hom ((whiskerRight f S).hom (m ⊗ₜ[R] r))
noncomputable abbrev SemimoduleTensorSwap {M R : Type} [CommRing R] [AddCommGroup M] [Module R M] (x : SemimoduleTensorInput R M) : M := let N := SemimoduleCat.of R M; let S := SemimoduleCat.of R R; let f := x.1; let r := x.2.1; let m := x.2.2; (leftUnitor N).hom.hom ((SemimoduleCat.braiding N S).hom.hom ((tensorHom f (𝟙 S)).hom (m ⊗ₜ[R] r)))
end
section
open CategoryTheory Module FGModuleCat
open scoped TensorProduct
/-- Finite dimensional duality input. -/
noncomputable abbrev FiniteVectorCovector (K : Type) [Field K] : Type 1 :=
  Σ V : FGModuleCat.{0} K, FGModuleCatDual K V × V
noncomputable abbrev CategoricalCovectorValue {K : Type} [Field K] (x : FiniteVectorCovector K) : K := (FGModuleCatEvaluation K x.1).hom (x.2.1 ⊗ₜ[K] x.2.2)
noncomputable abbrev FiniteCovectorValue {K : Type} [Field K] (x : FiniteVectorCovector K) : K := x.2.1.toFun x.2.2
/-- Finite dimensional dual tensor. -/
noncomputable abbrev FiniteDualTensor (K : Type) [Field K] : Type 1 :=
  Σ V : FGModuleCat.{0} K, V ⊗[K] Module.Dual K V
noncomputable abbrev CategoricalDualTensor {K : Type} [Field K] (V : JFFGModuleCatOf K) : FiniteDualTensor K := ⟨V, (FGModuleCatCoevaluation K V).hom (1 : K)⟩
noncomputable abbrev LinearDualTensor {K : Type} [Field K] (V : JFFGModuleCatOf K) : FiniteDualTensor K := ⟨V, coevaluation K V 1⟩
end
section
open CategoryTheory Module FGModuleCat
open scoped TensorProduct
/-- Marked finite module isomorphism. -/
noncomputable abbrev MarkedFiniteModuleIso (K : Type) [Ring K] : Type 1 :=
  Σ V W : FGModuleCat.{0} K, Iso V W × V
/-- Pointed finitely generated module. -/
noncomputable abbrev PointedFiniteModule (K : Type) [Ring K] : Type 1 :=
  Σ V : FGModuleCat.{0} K, V
noncomputable abbrev MarkedFiniteDirect {K : Type} [Ring K] (x : MarkedFiniteModuleIso K) : PointedFiniteModule K := let f := x.2.2.1; let v := x.2.2.2; ⟨x.2.1, f.hom.hom.hom v⟩
noncomputable abbrev MarkedFiniteLift {K : Type} [Ring K] (x : MarkedFiniteModuleIso K) : PointedFiniteModule K := let f := x.2.2.1; let v := x.2.2.2; ⟨x.2.1, let y : ULift.{1} x.2.1 := ((FGModuleCat.ulift K).map f.hom).hom.hom (ULift.up v); y.down⟩
noncomputable abbrev MarkedFiniteEquiv {K : Type} [Ring K] (x : MarkedFiniteModuleIso K) : PointedFiniteModule K := let f := x.2.2.1; let v := x.2.2.2; ⟨x.2.1, FGModuleCat.isoToLinearEquiv f v⟩
end
/-- Stage vector. -/
noncomputable abbrev ModuleStageVector (R : Type) [Ring R] (I : Type) [Preorder I] : Type 1 :=
  Σ d : ModuleDiagram R I, Σ i : I, d.F i
noncomputable abbrev ModuleStageVectorOf {I R : Type} [Ring R] [Preorder I] (d : ModuleDiagram R I) (x : ModuleStageVector R I) : Prop := x.1 = d
noncomputable abbrev ModuleStageImage {I R : Type} [Ring R] [Preorder I] (x : ModuleStageVector R I) : ModuleDiagramLimit R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; ⟨d, Module.DirectLimit.of R I d.F d.map x.2.1 x.2.2⟩
noncomputable abbrev ModuleStageLeg {I R : Type} [Ring R] [Preorder I] (x : ModuleStageVector R I) : ModuleDiagramLimit R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; letI := d.coherent; ⟨d, let G := ModuleCat.directLimitDiagram d.F d.map; let v : G.obj x.2.1 := x.2.2; ((ModuleCat.directLimitCocone d.F d.map).ι.app x.2.1).hom v⟩
noncomputable abbrev ModuleStageDesc {I R : Type} [Ring R] [Preorder I] (x : ModuleStageVector R I) : ModuleDiagramLimit R I := let d := x.1; letI := d.str0; letI := d.str1; letI := Classical.typeDecidableEq I; letI := d.coherent; ⟨d, let C := ModuleCat.directLimitCocone d.F d.map; ((ModuleCat.directLimitIsColimit d.F d.map).desc C).hom ((C.ι.app x.2.1).hom x.2.2)⟩
/-- Left associated multiplicative coproduct element. -/
noncomputable abbrev MulLeftAssociatedElement (M : Type) [Monoid M] : Type 1 :=
  Σ N P : MonCat.{0}, Monoid.Coprod (Monoid.Coprod M N) P
/-- Right associated multiplicative coproduct element. -/
noncomputable abbrev MulRightAssociatedElement (M : Type) [Monoid M] : Type 1 :=
  Σ N P : MonCat.{0}, Monoid.Coprod M (Monoid.Coprod N P)
noncomputable abbrev MulAssociateRight {M : Type} [Monoid M] (x : MulLeftAssociatedElement M) : MulRightAssociatedElement M := ⟨x.1,x.2.1,MulEquiv.coprodAssoc M x.1 x.2.1 x.2.2⟩
noncomputable abbrev MulAssociateLeft {M : Type} [Monoid M] (x : MulRightAssociatedElement M) : MulLeftAssociatedElement M := ⟨x.1,x.2.1,(MulEquiv.coprodAssoc M x.1 x.2.1).symm x.2.2⟩
/-- Left trivial multiplicative coproduct element. -/
noncomputable abbrev MulLeftTrivialElement (M : Type) [Monoid M] : Type :=
  Monoid.Coprod PUnit M
noncomputable abbrev MulLeftCollapse {M : Type} [Monoid M] (x : MulLeftTrivialElement M) : M := MulEquiv.punitCoprod M x
noncomputable abbrev MulLeftExpand {M : Type} [Monoid M] (x : M) : MulLeftTrivialElement M := (MulEquiv.punitCoprod M).symm x
/-- Right trivial multiplicative coproduct element. -/
noncomputable abbrev MulRightTrivialElement (M : Type) [Monoid M] : Type :=
  Monoid.Coprod M PUnit
noncomputable abbrev MulRightCollapse {M : Type} [Monoid M] (x : MulRightTrivialElement M) : M := MulEquiv.coprodPUnit M x
noncomputable abbrev MulRightExpand {M : Type} [Monoid M] (x : M) : MulRightTrivialElement M := (MulEquiv.coprodPUnit M).symm x
/-- Left associated additive coproduct element. -/
noncomputable abbrev AddLeftAssociatedElement (M : Type) [AddMonoid M] : Type 1 :=
  Σ N P : AddMonCat.{0}, AddMonoid.Coprod (AddMonoid.Coprod M N) P
/-- Right associated additive coproduct element. -/
noncomputable abbrev AddRightAssociatedElement (M : Type) [AddMonoid M] : Type 1 :=
  Σ N P : AddMonCat.{0}, AddMonoid.Coprod M (AddMonoid.Coprod N P)
noncomputable abbrev AddAssociateRight {M : Type} [AddMonoid M] (x : AddLeftAssociatedElement M) : AddRightAssociatedElement M := ⟨x.1,x.2.1,AddEquiv.coprodAssoc M x.1 x.2.1 x.2.2⟩
noncomputable abbrev AddAssociateLeft {M : Type} [AddMonoid M] (x : AddRightAssociatedElement M) : AddLeftAssociatedElement M := ⟨x.1,x.2.1,(AddEquiv.coprodAssoc M x.1 x.2.1).symm x.2.2⟩
/-- Left trivial additive coproduct element. -/
noncomputable abbrev AddLeftTrivialElement (M : Type) [AddMonoid M] : Type :=
  AddMonoid.Coprod PUnit M
noncomputable abbrev AddLeftCollapse {M : Type} [AddMonoid M] (x : AddLeftTrivialElement M) : M := AddEquiv.punitCoprod M x
noncomputable abbrev AddLeftExpand {M : Type} [AddMonoid M] (x : M) : AddLeftTrivialElement M := (AddEquiv.punitCoprod M).symm x
/-- Right trivial additive coproduct element. -/
noncomputable abbrev AddRightTrivialElement (M : Type) [AddMonoid M] : Type :=
  AddMonoid.Coprod M PUnit
noncomputable abbrev AddRightCollapse {M : Type} [AddMonoid M] (x : AddRightTrivialElement M) : M := AddEquiv.coprodPUnit M x
noncomputable abbrev AddRightExpand {M : Type} [AddMonoid M] (x : M) : AddRightTrivialElement M := (AddEquiv.coprodPUnit M).symm x
/-- Marked multiplicative coproduct. -/
noncomputable abbrev MulMarkedCoproduct (M : Type) [Monoid M] : Type 1 :=
  Σ N : MonCat.{0}, (M ≃* M) × (N ≃* N) × Monoid.Coprod M N
/-- Reversed multiplicative coproduct. -/
noncomputable abbrev MulReversedCoproduct (M : Type) [Monoid M] : Type 1 :=
  Σ N : MonCat.{0}, (M ≃* M) × (N ≃* N) × Monoid.Coprod N M
noncomputable abbrev MulMarkedSwap {M : Type} [Monoid M] (x : MulMarkedCoproduct M) : MulReversedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,MulEquiv.coprodComm M x.1 x.2.2.2⟩
noncomputable abbrev MulMarkedUndo {M : Type} [Monoid M] (x : MulReversedCoproduct M) : MulMarkedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,(MulEquiv.coprodComm M x.1).symm x.2.2.2⟩
noncomputable abbrev MulMarkedMove {M : Type} [Monoid M] (x : MulMarkedCoproduct M) : MulMarkedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,MulEquiv.coprodCongr x.2.1 x.2.2.1 x.2.2.2⟩
noncomputable abbrev MulMarkedBack {M : Type} [Monoid M] (x : MulMarkedCoproduct M) : MulMarkedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,(MulEquiv.coprodCongr x.2.1 x.2.2.1).symm x.2.2.2⟩
/-- Marked additive coproduct. -/
noncomputable abbrev AddMarkedCoproduct (M : Type) [AddMonoid M] : Type 1 :=
  Σ N : AddMonCat.{0}, (M ≃+ M) × (N ≃+ N) × AddMonoid.Coprod M N
/-- Reversed additive coproduct. -/
noncomputable abbrev AddReversedCoproduct (M : Type) [AddMonoid M] : Type 1 :=
  Σ N : AddMonCat.{0}, (M ≃+ M) × (N ≃+ N) × AddMonoid.Coprod N M
noncomputable abbrev AddMarkedSwap {M : Type} [AddMonoid M] (x : AddMarkedCoproduct M) : AddReversedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,AddEquiv.coprodComm M x.1 x.2.2.2⟩
noncomputable abbrev AddMarkedUndo {M : Type} [AddMonoid M] (x : AddReversedCoproduct M) : AddMarkedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,(AddEquiv.coprodComm M x.1).symm x.2.2.2⟩
noncomputable abbrev AddMarkedMove {M : Type} [AddMonoid M] (x : AddMarkedCoproduct M) : AddMarkedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,AddEquiv.coprodCongr x.2.1 x.2.2.1 x.2.2.2⟩
noncomputable abbrev AddMarkedBack {M : Type} [AddMonoid M] (x : AddMarkedCoproduct M) : AddMarkedCoproduct M := ⟨x.1,x.2.1,x.2.2.1,(AddEquiv.coprodCongr x.2.1 x.2.2.1).symm x.2.2.2⟩
/-- Multiplicative coproduct word. -/
noncomputable abbrev MulCoproductWord (M : Type) [Monoid M] : Type 1 :=
  Σ N P : MonCat.{0}, (N →* M) × (P →* M) × FreeMonoid (N ⊕ P)
noncomputable abbrev MulCoproductWordEval {M : Type} [Monoid M] (x : MulCoproductWord M) : M := let f := x.2.2.1; let g := x.2.2.2.1; let z := x.2.2.2.2; FreeMonoid.lift (Sum.elim f g) z
noncomputable abbrev MulCoproductWordLift {M : Type} [Monoid M] (x : MulCoproductWord M) : M := let f := x.2.2.1; let g := x.2.2.2.1; let z := x.2.2.2.2; Monoid.Coprod.lift f g (Monoid.Coprod.mk z)
noncomputable abbrev MulCoproductWordDesc {M : Type} [Monoid M] (x : MulCoproductWord M) : M := let f := x.2.2.1; let g := x.2.2.2.1; let z := x.2.2.2.2; Monoid.Coprod.clift (FreeMonoid.lift (Sum.elim f g)) (map_one f) (map_one g) (map_mul f) (map_mul g) (Con.mk' (Monoid.coprodCon x.1 x.2.1) z)
/-- Additive coproduct word. -/
noncomputable abbrev AddCoproductWord (M : Type) [AddMonoid M] : Type 1 :=
  Σ N P : AddMonCat.{0}, (N →+ M) × (P →+ M) × FreeAddMonoid (N ⊕ P)
noncomputable abbrev AddCoproductWordEval {M : Type} [AddMonoid M] (x : AddCoproductWord M) : M := let f := x.2.2.1; let g := x.2.2.2.1; let z := x.2.2.2.2; FreeAddMonoid.lift (Sum.elim f g) z
noncomputable abbrev AddCoproductWordLift {M : Type} [AddMonoid M] (x : AddCoproductWord M) : M := let f := x.2.2.1; let g := x.2.2.2.1; let z := x.2.2.2.2; AddMonoid.Coprod.lift f g (AddMonoid.Coprod.mk z)
noncomputable abbrev AddCoproductWordDesc {M : Type} [AddMonoid M] (x : AddCoproductWord M) : M := let f := x.2.2.1; let g := x.2.2.2.1; let z := x.2.2.2.2; AddMonoid.Coprod.clift (FreeAddMonoid.lift (Sum.elim f g)) (map_zero f) (map_zero g) (map_add f) (map_add g) (AddCon.mk' (AddMonoid.coprodCon x.1 x.2.1) z)
/-- a fiber element over a prime of the base -/
abbrev JBFiberQuotient0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum R, P.asIdeal.Fiber S
noncomputable abbrev JBFiberQuotient0Property (x : JBFiberQuotient0) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,x⟩
  exact letI : Algebra S (P.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra; let e := Ideal.Fiber.algEquivQuotient (S := S) P.asIdeal; e.symm (e x) = x
/-- a fiber element over a prime of the base -/
abbrev JBFiberQuotient1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum R, P.asIdeal.Fiber S
noncomputable abbrev JBFiberQuotient1Property (x : JBFiberQuotient1) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,x⟩
  exact letI : Algebra S (P.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra; let e := Ideal.Fiber.algEquivAux₁ (S := S) P.asIdeal; e.symm (e x) = x
/-- an element of the localization at a point of the fiber -/
abbrev JBFiberQuotientAt : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum R, Σ Q : PrimeSpectrum (P.asIdeal.Fiber S), Localization.AtPrime Q.asIdeal
noncomputable abbrev JBFiberQuotientAtProperty (x : JBFiberQuotientAt) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,Q,x⟩
  exact letI : Algebra S (P.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra; let e := Ideal.Fiber.algEquivAux₂ P.asIdeal Q.asIdeal; e.symm (e x) = x
/-- a fiber element for an algebra given by a polynomial quotient -/
abbrev JBFiberPolynomial : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum R, Σ f : Polynomial R →ₐ[R] S, PLift (Function.Surjective f) × P.asIdeal.Fiber S
noncomputable abbrev JBFiberPolynomialProperty (x : JBFiberPolynomial) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,f,h,x⟩
  exact let e := Polynomial.fiberEquivQuotient f h.down P.asIdeal; e.symm (e x) = x
/-- a prime over a base prime, compatible localizations and a prime preserving automorphism with a marked residue class -/
abbrev JBResidueScalarAut : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum R, Σ Q : PrimeSpectrum S, Σ h : PLift (Q.asIdeal.LiesOver P.asIdeal), letI := h.down; Σ b : Algebra (Localization.AtPrime P.asIdeal) (Localization.AtPrime Q.asIdeal), letI := b; PLift (IsScalarTower R (Localization.AtPrime P.asIdeal) (Localization.AtPrime Q.asIdeal)) × Σ f : S ≃ₐ[R] S, PLift (Q.asIdeal = Q.asIdeal.comap f) × Q.asIdeal.ResidueField
noncomputable abbrev JBResidueScalarAutProperty (x : JBResidueScalarAut) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,Q,⟨h⟩,b,⟨t⟩,f,w,x⟩
  exact let e := Ideal.residueFieldAlgEquiv' P.asIdeal Q.asIdeal Q.asIdeal f w.down; e.symm (e x) = x
/-- a residue class at the polynomial extension of a prime with compatible localizations -/
abbrev JBResiduePolynomialPrime : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ P : PrimeSpectrum R, Σ Q : PrimeSpectrum (Polynomial R), Σ h : PLift (Q.asIdeal.LiesOver P.asIdeal), letI := h.down; Σ b : Algebra (Localization.AtPrime P.asIdeal) (Localization.AtPrime Q.asIdeal), letI := b; PLift (IsScalarTower R (Localization.AtPrime P.asIdeal) (Localization.AtPrime Q.asIdeal)) × PLift (Q.asIdeal = P.asIdeal.map Polynomial.C) × Q.asIdeal.ResidueField
noncomputable abbrev JBResiduePolynomialPrimeProperty (x : JBResiduePolynomialPrime) : Prop := by
  rcases x with ⟨R,r,P,Q,⟨h⟩,b,⟨t⟩,w,x⟩
  exact let e := Polynomial.residueFieldMapCAlgEquiv P.asIdeal Q.asIdeal w.down; e.symm (e x) = x
/-- a point of a fiber with compatible localizations and an element at the point -/
abbrev JBFiberLocalizationQuotient : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum R, Σ Q : PrimeSpectrum (P.asIdeal.Fiber S), let T := Localization.AtPrime (Q.asIdeal.comap Algebra.TensorProduct.includeRight); Σ b : Algebra (Localization.AtPrime P.asIdeal) T, letI := b; PLift (IsScalarTower R (Localization.AtPrime P.asIdeal) T) × Localization.AtPrime Q.asIdeal
noncomputable abbrev JBFiberLocalizationQuotientProperty (x : JBFiberLocalizationQuotient) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,Q,b,⟨t⟩,x⟩
  exact let e := Ideal.Fiber.localizationAlgEquivQuotient P.asIdeal Q.asIdeal; e.symm (e x) = x
/-- a point of the prime spectrum -/
abbrev JBPrimeRepresentative : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PrimeSpectrum R
noncomputable abbrev JBPrimeRepresentativeProperty (x : JBPrimeRepresentative) : Prop := by
  rcases x with ⟨R,r,p⟩
  exact let e := PrimeSpectrum.equivSubtype R; e.symm (e p) = p
/-- a point of the maximal spectrum -/
abbrev JBMaximalRepresentative : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; MaximalSpectrum R
noncomputable abbrev JBMaximalRepresentativeProperty (x : JBMaximalRepresentative) : Prop := by
  rcases x with ⟨R,r,p⟩
  exact let e := MaximalSpectrum.equivSubtype R; e.symm (e p) = p
/-- an isomorphism of commutative rings and a prime of the source -/
abbrev JBSpectrumOrderHomeo : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; (R ≃+* S) × PrimeSpectrum R
noncomputable abbrev JBSpectrumOrderHomeoProperty (x : JBSpectrumOrderHomeo) : Prop := by
  rcases x with ⟨R,r,S,s,e,p⟩
  exact PrimeSpectrum.comapEquiv e p = PrimeSpectrum.homeomorphOfRingEquiv e p
/-- a prime in one factor of a product of commutative rings -/
abbrev JBSpectrumProdSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; (PrimeSpectrum R ⊕ PrimeSpectrum S)
noncomputable abbrev JBSpectrumProdSumProperty (x : JBSpectrumProdSum) : Prop := by
  rcases x with ⟨R,r,S,s,p⟩
  exact PrimeSpectrum.primeSpectrumProdHomeo (PrimeSpectrum.primeSpectrumProdOfSum R S p) = p
/-- two points of the prime spectrum -/
abbrev JBSpectrumNeighborhood : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PrimeSpectrum R × PrimeSpectrum R
noncomputable abbrev JBSpectrumNeighborhoodProperty (x : JBSpectrumNeighborhood) : Prop := by
  rcases x with ⟨R,r,p,q⟩
  exact PrimeSpectrum.nhdsOrderEmbedding p ≤ PrimeSpectrum.nhdsOrderEmbedding q ↔ p ≤ q
/-- two closed sets in the prime spectrum -/
abbrev JBSpectrumClosedDual : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; TopologicalSpace.Closeds (PrimeSpectrum R) × TopologicalSpace.Closeds (PrimeSpectrum R)
noncomputable abbrev JBSpectrumClosedDualProperty (x : JBSpectrumClosedDual) : Prop := by
  rcases x with ⟨R,r,P,Q⟩
  exact PrimeSpectrum.closedsEmbedding R (OrderDual.toDual P) ≤ PrimeSpectrum.closedsEmbedding R (OrderDual.toDual Q) ↔ Q ≤ P
/-- a prime in the product of three copies of a ring -/
abbrev JBSpectrumFiniteProduct : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PrimeSpectrum (Fin 3 → R)
noncomputable abbrev JBSpectrumFiniteProductProperty (x : JBSpectrumFiniteProduct) : Prop := by
  rcases x with ⟨R,r,p⟩
  exact let e := PrimeSpectrum.sigmaToPiHomeo (fun _ : Fin 3 => R); e (e.symm p) = p
/-- a ring homomorphism acting on products of localizations -/
abbrev JBPrimeLocalizationNaturality : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; (R →+* S)
noncomputable abbrev JBPrimeLocalizationNaturalityProperty (x : JBPrimeLocalizationNaturality) : Prop := by
  rcases x with ⟨R,r,S,s,f⟩
  exact (PrimeSpectrum.mapPiLocalization f).comp (PrimeSpectrum.toPiLocalization R) = (PrimeSpectrum.toPiLocalization S).toRingHom.comp f
/-- a bijective ring homomorphism acting on products of localizations -/
abbrev JBMaximalLocalizationNaturality : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ f : R →+* S, PLift (Function.Bijective f)
noncomputable abbrev JBMaximalLocalizationNaturalityProperty (x : JBMaximalLocalizationNaturality) : Prop := by
  rcases x with ⟨R,r,S,s,f,h⟩
  exact (MaximalSpectrum.mapPiLocalization f h.down).comp (MaximalSpectrum.toPiLocalization R) = (MaximalSpectrum.toPiLocalization S).toRingHom.comp f
/-- an element mapped to the product of its localizations -/
abbrev JBPrimeMaximalProjection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; R
noncomputable abbrev JBPrimeMaximalProjectionProperty (x : JBPrimeMaximalProjection) : Prop := by
  rcases x with ⟨R,r,x⟩
  exact PrimeSpectrum.piLocalizationToMaximal R (PrimeSpectrum.toPiLocalization R x) = MaximalSpectrum.toPiLocalization R x
/-- an element of a ring with discrete prime spectrum -/
abbrev JBPrimeLocalizationRecovery : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PLift (DiscreteTopology (PrimeSpectrum R)) × R
noncomputable abbrev JBPrimeLocalizationRecoveryProperty (x : JBPrimeLocalizationRecovery) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,x⟩
  exact let e := PrimeSpectrum.toPiLocalizationEquiv R; e.symm (e x) = x
/-- an element of a ring with discrete prime spectrum -/
abbrev JBMaximalLocalizationRecovery : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PLift (DiscreteTopology (PrimeSpectrum R)) × R
noncomputable abbrev JBMaximalLocalizationRecoveryProperty (x : JBMaximalLocalizationRecovery) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,x⟩
  exact let e := MaximalSpectrum.toPiLocalizationEquiv R; e.symm (e x) = x
/-- a family of local elements in a ring in which every prime is maximal -/
abbrev JBPrimeMaximalComparison : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PLift (∀ I : Ideal R, I.IsPrime → I.IsMaximal) × PrimeSpectrum.PiLocalization R
noncomputable abbrev JBPrimeMaximalComparisonProperty (x : JBPrimeMaximalComparison) : Prop := by
  rcases x with ⟨R,r,h,x⟩
  exact let e := PrimeSpectrum.piLocalizationToMaximalEquiv h.down; e.symm (e x) = x
/-- an ambient minimal prime -/
abbrev JBIrrPrimeTest0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; {I : Ideal R // I ∈ minimalPrimes R}
noncomputable abbrev JBIrrPrimeTest0Property (x : JBIrrPrimeTest0) : Prop := by
  rcases x with ⟨R,r,p⟩
  exact let e := minimalPrimes.equivIrreducibleComponents R; e.symm (e p) = p
/-- a minimal prime over an ideal -/
abbrev JBIrrPrimeTest1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, {P : Ideal R // P ∈ I.minimalPrimes}
noncomputable abbrev JBIrrPrimeTest1Property (x : JBIrrPrimeTest1) : Prop := by
  rcases x with ⟨R,r,I,p⟩
  exact let e := Ideal.minimalPrimes.equivIrreducibleComponents I; e.symm (e p) = p
/-- a prime ideal regarded as a point -/
abbrev JBIrrPrimeTest2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PrimeSpectrum R
noncomputable abbrev JBIrrPrimeTest2Property (x : JBIrrPrimeTest2) : Prop := by
  rcases x with ⟨R,r,p⟩
  exact let e := PrimeSpectrum.pointsEquivIrreducibleCloseds R; e.symm (e p) = p
/-- a point in a zero locus -/
abbrev JBIrrPrimeTest3 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Set R, ↥(PrimeSpectrum.zeroLocus I)
noncomputable abbrev JBIrrPrimeTest3Property (x : JBIrrPrimeTest3) : Prop := by
  rcases x with ⟨R,r,I,p⟩
  exact let e := PrimeSpectrum.zeroLocusEquivIrreducibleCloseds I; e.symm (e p) = p
/-- a prime in the quotient by an ideal -/
abbrev JBIdealQuotientZero : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, PrimeSpectrum (R ⧸ I)
noncomputable abbrev JBIdealQuotientZeroProperty (x : JBIdealQuotientZero) : Prop := by
  rcases x with ⟨R,r,I,p⟩
  exact let e := Ideal.primeSpectrumQuotientOrderIsoZeroLocus I; e.symm (e p) = p
/-- a prime of the target of a surjective ring map -/
abbrev JBSurjPrimeZero : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ f : R →+* S, PLift (Function.Surjective f) × PrimeSpectrum S
noncomputable abbrev JBSurjPrimeZeroProperty (x : JBSurjPrimeZero) : Prop := by
  rcases x with ⟨R,r,S,s,f,h,p⟩
  exact let e := Ideal.primeSpectrumOrderIsoZeroLocusOfSurj f h.down rfl; e.symm (e p) = p
/-- a clopen set of the spectrum -/
abbrev JBClopenPairPrime : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; TopologicalSpace.Clopens (PrimeSpectrum R)
noncomputable abbrev JBClopenPairPrimeProperty (x : JBClopenPairPrime) : Prop := by
  rcases x with ⟨R,r,U⟩
  exact let e := PrimeSpectrum.mulZeroAddOneEquivClopens (R := R); e (e.symm U) = U
/-- a ring map and a constructible presentation in the source spectrum -/
abbrev JBConstructibleMap0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; (R →+* S) × PrimeSpectrum.BasicConstructibleSetData R
noncomputable abbrev JBConstructibleMap0Property (x : JBConstructibleMap0) : Prop := by
  rcases x with ⟨R,r,S,s,f,A⟩
  exact PrimeSpectrum.BasicConstructibleSetData.toSet (PrimeSpectrum.BasicConstructibleSetData.map f A) = PrimeSpectrum.comap f ⁻¹' PrimeSpectrum.BasicConstructibleSetData.toSet A
/-- a ring map and a constructible presentation in the source spectrum -/
abbrev JBConstructibleMap1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; (R →+* S) × PrimeSpectrum.ConstructibleSetData R
noncomputable abbrev JBConstructibleMap1Property (x : JBConstructibleMap1) : Prop := by
  rcases x with ⟨R,r,S,s,f,A⟩
  exact PrimeSpectrum.ConstructibleSetData.toSet (PrimeSpectrum.ConstructibleSetData.map f A) = PrimeSpectrum.comap f ⁻¹' PrimeSpectrum.ConstructibleSetData.toSet A
/-- a polynomial over a commutative ring -/
abbrev JBPolynomialImageOpen : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Polynomial R
noncomputable abbrev JBPolynomialImageOpenProperty (x : JBPolynomialImageOpen) : Prop := by
  rcases x with ⟨R,r,f⟩
  exact IsOpen (AlgebraicGeometry.Polynomial.imageOfDf f)
/-- a polynomial constructible presentation with a chosen basic piece -/
abbrev JBConstructibleDegree : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : PrimeSpectrum.ConstructibleSetData (Polynomial R), Σ C : PrimeSpectrum.BasicConstructibleSetData (Polynomial R), PLift (C ∈ A)
noncomputable abbrev JBConstructibleDegreeProperty (x : JBConstructibleDegree) : Prop := by
  rcases x with ⟨R,r,A,C,h⟩
  exact (∑ i, (C.g i).degree.succ) ≤ PrimeSpectrum.ConstructibleSetData.degBound A
/-- two commutative algebras over a common base -/
abbrev JBTensorSpectrumProjection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ T : Type, Σ t : CommRing T, letI := t; Algebra R T
noncomputable abbrev JBTensorSpectrumProjectionProperty (x : JBTensorSpectrumProjection) : Prop := by
  rcases x with ⟨R,r,S,s,a,T,t,b⟩
  exact Continuous (PrimeSpectrum.tensorProductTo R S T)
/-- two primes related by specialization and a ring element -/
abbrev JBSpecializationMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ x : PrimeSpectrum R, Σ y : PrimeSpectrum R, PLift (Specializes x y) × R
noncomputable abbrev JBSpecializationMapProperty (x : JBSpecializationMap) : Prop := by
  rcases x with ⟨R,r,x,y,h,z⟩
  exact PrimeSpectrum.localizationMapOfSpecializes h.down (algebraMap R (Localization.AtPrime y.asIdeal) z) = algebraMap R (Localization.AtPrime x.asIdeal) z
/-- a fraction in a homogeneous localization of a graded algebra -/
abbrev JBGradedNumDen : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ U : Submonoid S, HomogeneousLocalization G U
noncomputable abbrev JBGradedNumDenProperty (x : JBGradedNumDen) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,U,f⟩
  exact f.num ∈ G f.deg ∧ f.den ∈ G f.deg
/-- a fraction in a homogeneous localization of a graded algebra -/
abbrev JBGradedFractionValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ U : Submonoid S, HomogeneousLocalization G U
noncomputable abbrev JBGradedFractionValueProperty (x : JBGradedFractionValue) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,U,f⟩
  exact f.val = Localization.mk f.num ⟨f.den, f.den_mem⟩
/-- two graded endomorphisms and a marked algebra element -/
abbrev JBGradedEndComp : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; GradedAlgHom R G G × GradedAlgHom R G G × S
noncomputable abbrev JBGradedEndCompProperty (x : JBGradedEndComp) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,h,x⟩
  exact (GradedAlgHom.comp f h).toGradedRingHom x = f (h x)
/-- a graded endomorphism and an algebra element -/
abbrev JBGradedEndUnderlying : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; GradedAlgHom R G G × S
noncomputable abbrev JBGradedEndUnderlyingProperty (x : JBGradedEndUnderlying) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,x⟩
  exact GradedAlgHom.toEnd f x = f x
/-- a graded endomorphism of an algebra over a commutative ring and a marked element -/
abbrev JBGradedEndRestrict : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; GradedAlgHom R G G × S
noncomputable abbrev JBGradedEndRestrictProperty (x : JBGradedEndRestrict) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,x⟩
  exact GradedAlgHom.restrictScalars ℤ f x = f x
/-- a graded algebra map and a marked argument -/
abbrev JBGradedEndBundle : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; GradedAlgHom R G G × S
noncomputable abbrev JBGradedEndBundleProperty (x : JBGradedEndBundle) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,x⟩
  exact GradedAlgHom.ofClass f x = GradedRingHom.ofClass f.toGradedRingHom x
/-- a graded ring endomorphism and an element in a homogeneous component -/
abbrev JBGradedAddComponent : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; GradedRingHom G G × Σ n : ℕ, G n
noncomputable abbrev JBGradedAddComponentProperty (x : JBGradedAddComponent) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,n,x⟩
  exact (f.gradedAddHom n x).val = f x.val
/-- a graded ring endomorphism and a degree zero element -/
abbrev JBGradedZeroComponent : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; GradedRingHom G G × G 0
noncomputable abbrev JBGradedZeroComponentProperty (x : JBGradedZeroComponent) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,x⟩
  exact (f.gradedZeroRingHom x).val = f x.val
/-- a graded ring map with a second presentation and a marked argument -/
abbrev JBGradedRingCopy : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ f : GradedRingHom G G, Σ u : S → S, PLift (u = ⇑f) × S
noncomputable abbrev JBGradedRingCopyProperty (x : JBGradedRingCopy) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,u,h,x⟩
  exact GradedRingHom.copy f u h.down x = f x
/-- a homogeneous ideal of a graded algebra -/
abbrev JBHomogeneousReconstructedCore : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; HomogeneousIdeal G
noncomputable abbrev JBHomogeneousReconstructedCoreProperty (x : JBHomogeneousReconstructedCore) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,I⟩
  exact (Ideal.homogeneousCore.gi G).choice I.toIdeal (by rw [HomogeneousIdeal.toIdeal_homogeneousCore_eq_self]) = I
/-- a homogeneous ideal of a graded algebra -/
abbrev JBGradedIdealHull : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; HomogeneousIdeal G
noncomputable abbrev JBGradedIdealHullProperty (x : JBGradedIdealHull) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,I⟩
  exact (Ideal.homogeneousHull.gi G).choice I.toIdeal (by rw [HomogeneousIdeal.homogeneousHull_toIdeal_eq_self]) = I
/-- a homogeneous ideal of a graded algebra -/
abbrev JBGradedRadical : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; HomogeneousIdeal G
noncomputable abbrev JBGradedRadicalProperty (x : JBGradedRadical) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,I⟩
  exact I.radical.toIdeal = I.toIdeal.radical
/-- a subsemiring of a graded algebra -/
abbrev JBGradedSubsemiringCore : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Subsemiring S
noncomputable abbrev JBGradedSubsemiringCoreProperty (x : JBGradedSubsemiringCore) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,I⟩
  exact (I.homogeneousCore G).toSubsemiring ≤ I
/-- a linear graded ring endomorphism with a marked element -/
abbrev JBGradedMkAlg : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ f : GradedRingHom G G, PLift (∀ c : R, ∀ x : S, f (c • x) = c • f x) × S
noncomputable abbrev JBGradedMkAlgProperty (x : JBGradedMkAlg) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,h,x⟩
  exact GradedAlgHom.mk' (R := R) f h.down x = f x
/-- a marked element of a graded algebra -/
abbrev JBGradedInclusion : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; S
noncomputable abbrev JBGradedInclusionProperty (x : JBGradedInclusion) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,x⟩
  exact GradedAlgHom.includeRight S G x = TensorProduct.tmul R (1 : S) x
/-- a graded endomorphism and a pure tensor over the original scalar ring -/
abbrev JBGradedExtensionLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; GradedAlgHom R G (fun i => (G i).restrictScalars R) × R × S
noncomputable abbrev JBGradedExtensionLiftProperty (x : JBGradedExtensionLift) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,c,x⟩
  exact GradedAlgHom.liftEquiv G G f (TensorProduct.tmul R c x) = c • f x
/-- a homogeneous fraction at a submonoid -/
abbrev JBGradedLocMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ U : Submonoid S, HomogeneousLocalization G U
noncomputable abbrev JBGradedLocMapProperty (x : JBGradedLocMap) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,U,x⟩
  exact HomogeneousLocalization.map (GradedRingHom.id G) (P := U) (Q := U) le_rfl x = x
/-- a homogeneous fraction at a submonoid -/
abbrev JBGradedLocMapId : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ U : Submonoid S, HomogeneousLocalization G U
noncomputable abbrev JBGradedLocMapIdProperty (x : JBGradedLocMapId) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,U,x⟩
  exact HomogeneousLocalization.mapId (𝒜 := G) (P := U) (Q := U) le_rfl x = x
/-- a graded map preserving denominators and a homogeneous representative -/
abbrev JBGradedLocNumDen : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ U : Submonoid S, Σ V : Submonoid S, Σ f : GradedRingHom G G, PLift (U ≤ V.comap f) × HomogeneousLocalization.NumDenSameDeg G U
noncomputable abbrev JBGradedLocNumDenProperty (x : JBGradedLocNumDen) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,U,V,f,h,x⟩
  exact (HomogeneousLocalization.NumDenSameDeg.map f (W₂ := V) h.down x).deg = x.deg
/-- a graded map between rings with compatible primes and a homogeneous fraction -/
abbrev JBGradedLocPrime : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ P : PrimeSpectrum S, Σ Q : PrimeSpectrum S, Σ f : GradedRingHom G G, PLift (P.asIdeal = Q.asIdeal.comap f) × HomogeneousLocalization.AtPrime G P.asIdeal
noncomputable abbrev JBGradedLocPrimeProperty (x : JBGradedLocPrime) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,P,Q,f,h,x⟩
  exact (HomogeneousLocalization.localRingHom f P.asIdeal Q.asIdeal h.down x).val = Localization.localRingHom _ _ f h.down x.val
/-- a homogeneous fraction and a homogeneous multiplier -/
abbrev JBGradedPrincipalMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ f : S, Σ d : ℕ, G d × HomogeneousLocalization.Away G f
noncomputable abbrev JBGradedPrincipalMapProperty (x : JBGradedPrincipalMap) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,d,y,x⟩
  exact HomogeneousLocalization.awayMapₐ G y.property (x := f * y.val) rfl x = HomogeneousLocalization.awayMap G y.property (x := f * y.val) rfl x
/-- an element of a principal homogeneous localization -/
abbrev JBGradedPrincipalId : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ f : S, HomogeneousLocalization.Away G f
noncomputable abbrev JBGradedPrincipalIdProperty (x : JBGradedPrincipalId) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,f,x⟩
  exact HomogeneousLocalization.Away.map (GradedRingHom.id G) f x = x
/-- two homogeneous elements of specified degrees -/
abbrev JBGradedPrincipalElem : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ d : ℕ, Σ e : ℕ, G d × G e
noncomputable abbrev JBGradedPrincipalElemProperty (x : JBGradedPrincipalElem) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,d,e,f,y⟩
  exact (HomogeneousLocalization.Away.isLocalizationElem f.property y.property).val = Localization.mk (y.val ^ d) ⟨f.val ^ e, by use e⟩
/-- a homogeneous denominator and a numerator of the degree of its indicated power -/
abbrev JBGradedPrincipalMk : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ G : ℕ → Submodule R S, Σ g : GradedAlgebra G, letI := g; Σ d : ℕ, Σ n : ℕ, G d × G (n • d)
noncomputable abbrev JBGradedPrincipalMkProperty (x : JBGradedPrincipalMk) : Prop := by
  rcases x with ⟨R,r,S,s,a,G,g,d,n,f,x⟩
  exact (HomogeneousLocalization.Away.mk G f.property n x.val x.property).val = Localization.mk x.val ⟨f.val ^ n, by use n⟩
/-- two elements of an ideal equipped with divided powers -/
abbrev JBDPExp : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ _d : DividedPowers I, I × I
noncomputable abbrev JBDPExpProperty (x : JBDPExp) : Prop := by
  rcases x with ⟨R,r,I,d,x,y⟩
  exact d.exp (x.val + y.val) = d.exp x.val * d.exp y.val
/-- an automorphism of a ring and a divided power ideal -/
abbrev JBDPTransport : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ _d : DividedPowers I, (R ≃+* R)
noncomputable abbrev JBDPTransportProperty (x : JBDPTransport) : Prop := by
  rcases x with ⟨R,r,I,d,e⟩
  exact (DividedPowers.equiv (show I.map e = I.map e from rfl)).symm (DividedPowers.ofRingEquiv (show I.map e = I.map e from rfl) d) = d
/-- two endomorphisms of a divided power ideal and a marked ring element -/
abbrev JBDPComposition : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, DividedPowers.DPMorphism d d × DividedPowers.DPMorphism d d × R
noncomputable abbrev JBDPCompositionProperty (x : JBDPComposition) : Prop := by
  rcases x with ⟨R,r,I,d,f,h,x⟩
  exact DividedPowers.DPMorphism.comp f h x = f (h x)
/-- an element of a ring with a divided power ideal -/
abbrev JBDPId : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ _d : DividedPowers I, R
noncomputable abbrev JBDPIdProperty (x : JBDPId) : Prop := by
  rcases x with ⟨R,r,I,d,x⟩
  exact DividedPowers.DPMorphism.id d x = x
/-- a divided power endomorphism -/
abbrev JBDPKernel : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, DividedPowers.DPMorphism d d
noncomputable abbrev JBDPKernelProperty (x : JBDPKernel) : Prop := by
  rcases x with ⟨R,r,I,d,f⟩
  exact f.ker.carrier = RingHom.ker f.toRingHom ⊓ I
/-- an ideal multiplied by a divided power ideal -/
abbrev JBDPProd : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ _d : DividedPowers I, Ideal R
noncomputable abbrev JBDPProdProperty (x : JBDPProd) : Prop := by
  rcases x with ⟨R,r,I,d,J⟩
  exact (DividedPowers.SubDPIdeal.prod (hI := d) J).carrier = I • J
/-- two divided power structures on an ideal and a marked element -/
abbrev JBDPEqualizer : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ _d : DividedPowers I, DividedPowers I × R
noncomputable abbrev JBDPEqualizerProperty (x : JBDPEqualizer) : Prop := by
  rcases x with ⟨R,r,I,d,e,x⟩
  exact x ∈ DividedPowers.dpEqualizer d e ↔ x ∈ I ∧ ∀ n : ℕ, d.dpow n x = e.dpow n x
/-- an ideal stable under the positive divided powers -/
abbrev JBDPSubBundle : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, Σ J : Ideal R, PLift (d.IsSubDPIdeal J)
noncomputable abbrev JBDPSubBundleProperty (x : JBDPSubBundle) : Prop := by
  rcases x with ⟨R,r,I,d,J,h⟩
  exact (DividedPowers.SubDPIdeal.mk' h.down).toIdeal = J
/-- a surjective ring map with stable kernel intersection, a degree and a marked ideal element -/
abbrev JBDPSurjectionValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, Σ S : Type, Σ t : CommRing S, letI := t; Σ f : R →+* S, PLift (Function.Surjective f) × PLift (d.IsSubDPIdeal (RingHom.ker f ⊓ I)) × ℕ × I
noncomputable abbrev JBDPSurjectionValueProperty (x : JBDPSurjectionValue) : Prop := by
  rcases x with ⟨R,r,I,d,S,t,f,h,g,n,x⟩
  exact (DividedPowers.Quotient.OfSurjective.dividedPowers d h.down rfl g.down).dpow n (f x.val) = f (d.dpow n x.val) ∧ DividedPowers.Quotient.OfSurjective.dpow d f n (f x.val) = f (d.dpow n x.val)
/-- a quotient ideal with stable intersection, a degree and a marked ideal element -/
abbrev JBDPQuotientValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, Σ J : Ideal R, PLift (d.IsSubDPIdeal (J ⊓ I)) × ℕ × I
noncomputable abbrev JBDPQuotientValueProperty (x : JBDPQuotientValue) : Prop := by
  rcases x with ⟨R,r,I,d,J,h,n,x⟩
  exact (DividedPowers.Quotient.dividedPowers d h.down).dpow n (Ideal.Quotient.mk J x.val) = Ideal.Quotient.mk J (d.dpow n x.val) ∧ DividedPowers.Quotient.dpow d J n (Ideal.Quotient.mk J x.val) = Ideal.Quotient.mk J (d.dpow n x.val)
/-- a stable subideal with a degree and a marked member -/
abbrev JBDPRestrict : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, Σ J : Ideal R, PLift (d.IsSubDPIdeal J) × ℕ × J
noncomputable abbrev JBDPRestrictProperty (x : JBDPRestrict) : Prop := by
  rcases x with ⟨R,r,I,d,J,h,n,x⟩
  exact letI := Classical.decPred (fun z => z ∈ J); (DividedPowers.IsSubDPIdeal.dividedPowers d h.down).dpow n x.val = d.dpow n x.val
/-- a subset of an ideal equipped with divided powers -/
abbrev JBDPSpan : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ _d : DividedPowers I, Σ U : Set R, PLift (U ⊆ (I : Set R))
noncomputable abbrev JBDPSpanProperty (x : JBDPSpan) : Prop := by
  rcases x with ⟨R,r,I,d,U,h⟩
  exact (DividedPowers.SubDPIdeal.span d U).carrier = Ideal.span {y : R | ∃ (n : ℕ) (_ : n ≠ 0) (x : R) (_ : x ∈ U), y = d.dpow n x}
/-- a structure preserving endomorphism and a source element -/
abbrev JBDPMkMorphism : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, Σ f : R →+* R, PLift (d.IsDPMorphism d f) × R
noncomputable abbrev JBDPMkMorphismProperty (x : JBDPMkMorphism) : Prop := by
  rcases x with ⟨R,r,I,d,f,h,x⟩
  exact DividedPowers.DPMorphism.mk' h.down x = f x
/-- a ring endomorphism respecting divided powers on a generating set -/
abbrev JBDPGenerators : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, Σ f : R →+* R, Σ U : Set R, PLift (I = Ideal.span U) × PLift (I.map f ≤ I) × PLift (∀ {n : ℕ}, ∀ x ∈ U, f (d.dpow n x) = d.dpow n (f x))
noncomputable abbrev JBDPGeneratorsProperty (x : JBDPGenerators) : Prop := by
  rcases x with ⟨R,r,I,d,f,U,h,g,b⟩
  exact (DividedPowers.DPMorphism.fromGens d d h.down g.down b.down).toRingHom = f
/-- an endomorphism preserving an ideal and a marked element -/
abbrev JBDPIdealFromRing : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ _d : DividedPowers I, Σ f : R →+* R, PLift (I.map f ≤ I) × R
noncomputable abbrev JBDPIdealFromRingProperty (x : JBDPIdealFromRing) : Prop := by
  rcases x with ⟨R,r,I,d,f,h,x⟩
  exact x ∈ DividedPowers.ideal_from_ringHom d d h.down ↔ x ∈ I ∧ ∀ n : ℕ, f (d.dpow n x) = d.dpow n (f x)
/-- a quotient homomorphism respecting the divided powers -/
abbrev JBDPQuotientIdeal : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ d : DividedPowers I, Σ J : Ideal R, Σ e : DividedPowers (I.map (Ideal.Quotient.mk J)), Σ f : DividedPowers.DPMorphism d e, PLift (f.toRingHom = Ideal.Quotient.mk J)
noncomputable abbrev JBDPQuotientIdealProperty (x : JBDPQuotientIdeal) : Prop := by
  rcases x with ⟨R,r,I,d,J,e,f,h⟩
  exact (DividedPowers.subDPIdeal_inf_of_quot (φ := f) h.down).carrier = J ⊓ I
/-- a square zero ideal with an index at least two and a marked argument -/
abbrev JBDPSquareZero : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, PLift (I ^ 2 = 0) × Σ n : ℕ, PLift (2 ≤ n) × R
noncomputable abbrev JBDPSquareZeroProperty (x : JBDPSquareZero) : Prop := by
  rcases x with ⟨R,r,I,h,n,b,x⟩
  exact letI := Classical.decPred (fun z => z ∈ I); (DividedPowers.OfSquareZero.dividedPowers h.down).dpow n x = 0
/-- an ideal with vanishing prime power in a ring of that characteristic and a marked argument -/
abbrev JBDPChar0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ p : ℕ, Σ l : PLift (Fact p.Prime), letI := l.down; PLift (CharP R p) × PLift (I ^ p = 0) × R
noncomputable abbrev JBDPChar0Property (x : JBDPChar0) : Prop := by
  rcases x with ⟨R,r,I,p,⟨l⟩,⟨c⟩,h,x⟩
  exact letI := Classical.decPred (fun z => z ∈ I); (DividedPowers.CharP.dividedPowers R p h.down).dpow p x = 0
/-- a nilpotent prime in a ring with an ideal killed by its corresponding power and a marked argument -/
abbrev JBDPChar1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ p : ℕ, Σ l : PLift (Fact p.Prime), letI := l.down; PLift (IsNilpotent (p : R)) × PLift (I ^ p = 0) × R
noncomputable abbrev JBDPChar1Property (x : JBDPChar1) : Prop := by
  rcases x with ⟨R,r,I,p,⟨l⟩,⟨c⟩,h,x⟩
  exact letI := Classical.decPred (fun z => z ∈ I); (DividedPowers.IsNilpotent.dividedPowers c h.down).dpow p x = 0
/-- an element of an ideal in a rational algebra and a degree -/
abbrev JBDPRational : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ a : Algebra ℚ R, letI := a; Σ I : Ideal R, ℕ × I
noncomputable abbrev JBDPRationalProperty (x : JBDPRational) : Prop := by
  rcases x with ⟨R,r,a,I,n,x⟩
  exact letI := Classical.decPred (fun z => z ∈ I); (DividedPowers.RatAlgebra.dividedPowers I).dpow n x.val = (Ring.inverse (n.factorial : ℚ)) • x.val ^ n
/-- an ideal with a vanishing power and invertible preceding factorial, an index and an ideal element -/
abbrev JBDPFactorial : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ n : ℕ, PLift (IsUnit ((n - 1).factorial : R)) × PLift (I ^ n = 0) × ℕ × I
noncomputable abbrev JBDPFactorialProperty (x : JBDPFactorial) : Prop := by
  rcases x with ⟨R,r,I,n,h,b,m,x⟩
  exact letI := Classical.decPred (fun z => z ∈ I); (m.factorial : R) * (DividedPowers.OfInvertibleFactorial.dividedPowers h.down b.down).dpow m x.val = x.val ^ m
/-- a degree and a member of the ideal generated by two in the two-adic integers -/
abbrev JBDPBinaryPadic : Type _ := ℕ × ↥(Ideal.span {(2 : PadicInt 2)})
noncomputable abbrev JBDPBinaryPadicProperty (x : JBDPBinaryPadic) : Prop := by
  rcases x with ⟨n,x⟩
  exact (n.factorial : PadicInt 2) * (PadicInt.dividedPowers 2).dpow n x.val = x.val ^ n
/-- a positive degree specified by the successor of a natural number -/
abbrev JBDPBottom : Type _ := ℕ
noncomputable abbrev JBDPBottomProperty (x : JBDPBottom) : Prop := by
  let n := x
  exact (dividedPowersBot ℤ).dpow (n+1) 0 = 0
/-- an injective map admitting divided power preimages, a degree and a marked ideal element -/
abbrev JBDPInjection : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ I : Ideal R, Σ J : Ideal S, Σ f : R →+* S, Σ d : DividedPowers J, PLift (Function.Injective f) × PLift (I.map f = J) × PLift (∀ (n : ℕ) {x : R} (_ : x ∈ I), ∃ (y : R) (_ : n ≠ 0 → y ∈ I), f y = d.dpow n (f x)) × ℕ × I
noncomputable abbrev JBDPInjectionProperty (x : JBDPInjection) : Prop := by
  rcases x with ⟨R,r,S,s,I,J,f,d,h,g,b,n,x⟩
  exact let e := DividedPowers.ofInjective I J f h.down d g.down b.down; f (e.dpow n x.val) = d.dpow n (f x.val)
/-- a point in the completion at a height one prime -/
abbrev JBAdicCompletionValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ v : IsDedekindDomain.HeightOneSpectrum R, v.adicCompletion K
noncomputable abbrev JBAdicCompletionValueProperty (x : JBAdicCompletionValue) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact IsDedekindDomain.HeightOneSpectrum.adicCompletion.equivCompletion K v x = IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv K v x ∧ IsDedekindDomain.HeightOneSpectrum.adicCompletion.uniformEquiv K v x = IsDedekindDomain.HeightOneSpectrum.adicCompletion.equiv K v x
/-- an element of a Dedekind domain and a height one prime -/
abbrev JBAdicCompletionInt : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ _v : IsDedekindDomain.HeightOneSpectrum R, R
noncomputable abbrev JBAdicCompletionIntProperty (x : JBAdicCompletionInt) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact (↑(algebraMap R K x) : v.adicCompletion K) ∈ v.adicCompletionIntegers K
/-- a height one prime and a ring element -/
abbrev JBAdicIntegralValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; IsDedekindDomain.HeightOneSpectrum R × R
noncomputable abbrev JBAdicIntegralValueProperty (x : JBAdicIntegralValue) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,v,x⟩
  exact v.intValuationDef x = v.intValuation x
/-- a member of the fraction field of a Dedekind domain -/
abbrev JBAdicSupportFinite : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; K
noncomputable abbrev JBAdicSupportFiniteProperty (x : JBAdicSupportFinite) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,x⟩
  exact (IsDedekindDomain.HeightOneSpectrum.Support R x).Finite
/-- an element of the value group of a completion at a height one prime -/
abbrev JBAdicValueGroup0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ v : IsDedekindDomain.HeightOneSpectrum R, MonoidWithZeroHom.valueGroup (.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation K v))
noncomputable abbrev JBAdicValueGroup0Property (x : JBAdicValueGroup0) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact let e := IsDedekindDomain.HeightOneSpectrum.adicCompletion.valueGroupEquiv K v; e.symm (e x) = x
/-- an element of the extended value group of a completion at a height one prime -/
abbrev JBAdicValueGroup1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ v : IsDedekindDomain.HeightOneSpectrum R, MonoidWithZeroHom.ValueGroup₀ (.ofClass (IsDedekindDomain.HeightOneSpectrum.adicCompletion.valuation K v))
noncomputable abbrev JBAdicValueGroup1Property (x : JBAdicValueGroup1) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact let e := IsDedekindDomain.HeightOneSpectrum.adicCompletion.valueGroupOrderIso K v; e.symm (e x) = x
/-- a nonzero fraction and a height one prime -/
abbrev JBAdicUnitValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ _v : IsDedekindDomain.HeightOneSpectrum R, Kˣ
noncomputable abbrev JBAdicUnitValueProperty (x : JBAdicUnitValue) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x⟩
  exact v.valuationOfNeZeroToFun x = v.valuationOfNeZero x
/-- a height one prime with a real base above one and a domain element -/
abbrev JBAdicBaseAbs : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ _v : IsDedekindDomain.HeightOneSpectrum R, Σ b : NNReal, PLift (1 < b) × R
noncomputable abbrev JBAdicBaseAbsProperty (x : JBAdicBaseAbs) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,c,h,x⟩
  exact v.adicAbvDef h.down (algebraMap R K x) = v.intAdicAbvDef h.down x
/-- a unit of the fraction field of a Dedekind domain -/
abbrev JBAdeleUnit : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Kˣ
noncomputable abbrev JBAdeleUnitProperty (x : JBAdeleUnit) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,x⟩
  exact (IsDedekindDomain.FiniteAdeleRing.unitEmbedding R K x).val = IsDedekindDomain.FiniteAdeleRing.algebraMap R K x.val
/-- two elements of the completion at a height one prime -/
abbrev JBAdeleLocal : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ v : IsDedekindDomain.HeightOneSpectrum R, v.adicCompletion K × v.adicCompletion K
noncomputable abbrev JBAdeleLocalProperty (x : JBAdeleLocal) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,v,x,y⟩
  exact IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion K v (x*y) = IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion K v x * IsDedekindDomain.FiniteAdeleRing.ofAdicCompletion K v y
/-- a Selmer group element and a marked prime in the defining set -/
abbrev JBSelmerComponent : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ U : Set (IsDedekindDomain.HeightOneSpectrum R), Σ n : ℕ, ↥(IsDedekindDomain.selmerGroup (K := K) (S := U) (n := n)) × U
noncomputable abbrev JBSelmerComponentProperty (x : JBSelmerComponent) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,U,n,x,v⟩
  exact IsDedekindDomain.selmerGroup.valuation (K := K) (S := U) (n := n) x v = v.val.valuationOfNeZeroMod n x.val
/-- a height one prime of a Dedekind domain -/
abbrev JBHeightOnePrime : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; IsDedekindDomain.HeightOneSpectrum R
noncomputable abbrev JBHeightOnePrimeProperty (x : JBHeightOnePrime) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,v⟩
  exact IsDedekindDomain.HeightOneSpectrum.ofPrime v.prime = v
/-- a height one point of a Dedekind domain which is not a field -/
abbrev JBHeightMaximal : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; PLift (¬ IsField R) × IsDedekindDomain.HeightOneSpectrum R
noncomputable abbrev JBHeightMaximalProperty (x : JBHeightMaximal) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,a,v⟩
  exact let e := IsDedekindDomain.HeightOneSpectrum.equivMaximalSpectrum a.down; e.symm (e v) = v
/-- a ring equivalence of Dedekind domains with a marked target prime -/
abbrev JBHeightPullback : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ S : Type, Σ s : CommRing S, letI := s; Σ l : PLift (IsDedekindDomain S), letI := l.down; (R ≃+* S) × IsDedekindDomain.HeightOneSpectrum S
noncomputable abbrev JBHeightPullbackProperty (x : JBHeightPullback) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,S,s,⟨l⟩,e,v⟩
  exact (IsDedekindDomain.HeightOneSpectrum.equivOfRingEquiv e).symm v = IsDedekindDomain.HeightOneSpectrum.comap e.toRingHom e.surjective v
/-- an integral extension of Dedekind domains and a height one prime above -/
abbrev JBHeightUnder : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ S : Type, Σ s : CommRing S, letI := s; Σ l : PLift (IsDedekindDomain S), letI := l.down; Σ a : Algebra R S, letI := a; PLift (Algebra.IsIntegral R S) × IsDedekindDomain.HeightOneSpectrum S
noncomputable abbrev JBHeightUnderProperty (x : JBHeightUnder) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,S,s,⟨l⟩,a,⟨u⟩,v⟩
  exact (IsDedekindDomain.HeightOneSpectrum.under R v).asIdeal = v.asIdeal.under R
/-- a quotient class for two nested pairs of fractional ideals with equal cross products and nonzero outer and inner factors -/
abbrev JBFractionalQuotient : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ b : PLift (IsFractionRing R K), letI := b.down; Σ I : FractionalIdeal (nonZeroDivisors R) K, Σ J : FractionalIdeal (nonZeroDivisors R) K, Σ L : FractionalIdeal (nonZeroDivisors R) K, Σ M : FractionalIdeal (nonZeroDivisors R) K, PLift (I * M = L * J) × PLift (J ≤ I) × PLift (M ≤ L) × PLift (M ≠ 0) × PLift (I ≠ 0) × (I ⧸ J.coeToSubmodule.comap I.coeToSubmodule.subtype)
noncomputable abbrev JBFractionalQuotientProperty (x : JBFractionalQuotient) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,K,k,a,⟨b⟩,I,J,L,M,h,u,v,c,e,x⟩
  exact let f := FractionalIdeal.quotientEquiv I J L M h.down u.down v.down c.down e.down; f.symm (f x) = x
/-- a class modulo a product of powers of distinct height one primes -/
abbrev JBPrimePowerSplitting : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ d : PLift (IsDedekindDomain R), letI := d.down; Σ n : ℕ, Σ P : Fin n → IsDedekindDomain.HeightOneSpectrum R, Σ e : Fin n → ℕ, PLift (Pairwise fun i j => P i ≠ P j) × (R ⧸ (∏ i, (P i).asIdeal ^ e i))
noncomputable abbrev JBPrimePowerSplittingProperty (x : JBPrimePowerSplitting) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,n,P,e,h,x⟩
  exact let f := IsDedekindDomain.HeightOneSpectrum.quotientEquivPiOfProdEq _ P e h.down rfl; f.symm (f x) = x
/-- an adic Cauchy sequence and a coordinate -/
abbrev JBAdicSequenceValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, AdicCompletion.AdicCauchySequence I R × ℕ
noncomputable abbrev JBAdicSequenceValueProperty (x : JBAdicSequenceValue) : Prop := by
  rcases x with ⟨R,r,I,f,n⟩
  exact AdicCompletion.eval I R n (AdicCompletion.mk I R f) = AdicCompletion.incl I R (AdicCompletion.mkₐ I f) n
/-- a linear endomorphism and a Cauchy sequence -/
abbrev JBAdicSequenceAction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, (R →ₗ[R] R) × AdicCompletion.AdicCauchySequence I R
noncomputable abbrev JBAdicSequenceActionProperty (x : JBAdicSequenceAction) : Prop := by
  rcases x with ⟨R,r,I,f,x⟩
  exact AdicCompletion.map I f (AdicCompletion.mk I R x) = AdicCompletion.mk I R (AdicCompletion.AdicCauchySequence.map I f x)
/-- a constant element and a coordinate -/
abbrev JBAdicSequenceConstant : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ _I : Ideal R, R × ℕ
noncomputable abbrev JBAdicSequenceConstantProperty (x : JBAdicSequenceConstant) : Prop := by
  rcases x with ⟨R,r,I,x,n⟩
  exact (AdicCompletion.AdicCauchySequence.mk (I := I) (M := R) (fun _ => x) (by intro i; rfl)).val n = x
/-- a ring element and a natural exponent -/
abbrev JBAdicReduction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ _I : Ideal R, R × ℕ
noncomputable abbrev JBAdicReductionProperty (x : JBAdicReduction) : Prop := by
  rcases x with ⟨R,r,I,x,n⟩
  exact AdicCompletion.evalₐ I n (AdicCompletion.of I R x) = Ideal.Quotient.mk (I ^ n) x
/-- an element mapped to the completion -/
abbrev JBAdicFirstReduction : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ _I : Ideal R, R
noncomputable abbrev JBAdicFirstReductionProperty (x : JBAdicFirstReduction) : Prop := by
  rcases x with ⟨R,r,I,x⟩
  exact AdicCompletion.evalOneₐ I (AdicCompletion.of I R x) = Ideal.Quotient.mk I x
/-- an element in a complete ring for the indicated ideal -/
abbrev JBAdicRecovery : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, PLift (IsAdicComplete I R) × R
noncomputable abbrev JBAdicRecoveryProperty (x : JBAdicRecovery) : Prop := by
  rcases x with ⟨R,r,I,⟨h⟩,x⟩
  exact (AdicCompletion.ofLinearEquiv I R).symm (AdicCompletion.ofAlgEquiv I x) = x
/-- a linear automorphism and a completion element -/
abbrev JBAdicCongruence : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, (R ≃ₗ[R] R) × AdicCompletion I R
noncomputable abbrev JBAdicCongruenceProperty (x : JBAdicCongruence) : Prop := by
  rcases x with ⟨R,r,I,f,x⟩
  exact let e := AdicCompletion.congr I f; e.symm (e x) = x
/-- an element of the completion of a finite power -/
abbrev JBAdicFinitePi : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ n : ℕ, AdicCompletion I (Fin n → R)
noncomputable abbrev JBAdicFinitePiProperty (x : JBAdicFinitePi) : Prop := by
  rcases x with ⟨R,r,I,n,x⟩
  exact AdicCompletion.piEquivFin I n x = AdicCompletion.pi I (fun _ : Fin n => R) x ∧ AdicCompletion.piEquivOfFintype I (fun _ : Fin n => R) x = AdicCompletion.pi I (fun _ : Fin n => R) x
/-- a finite direct sum of completed elements -/
abbrev JBAdicFiniteSum : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ n : ℕ, DirectSum (Fin n) (fun _ => AdicCompletion I R)
noncomputable abbrev JBAdicFiniteSumProperty (x : JBAdicFiniteSum) : Prop := by
  rcases x with ⟨R,r,I,n,x⟩
  exact AdicCompletion.sumInv I (fun _ : Fin n => R) (AdicCompletion.sum I (fun _ : Fin n => R) x) = x ∧ AdicCompletion.sumEquivOfFintype I (fun _ : Fin n => R) x = AdicCompletion.sum I (fun _ : Fin n => R) x
/-- a completed vector over a finite free module -/
abbrev JBAdicFreeTensor : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ I : Ideal R, Σ n : ℕ, AdicCompletion I (Fin n → R)
noncomputable abbrev JBAdicFreeTensorProperty (x : JBAdicFreeTensor) : Prop := by
  rcases x with ⟨R,r,I,n,x⟩
  exact AdicCompletion.ofTensorProductEquivOfPiFintype I (Fin n) (AdicCompletion.ofTensorProductInvOfPiFintype I (Fin n) x) = x
/-- Split extension coordinates. -/
noncomputable abbrev MulExtensionCoords (N G : Type) [Group N] [Group G] : Type 1 :=
  Σ s : GroupSequenceData N G, s.2.Splitting × N × G
noncomputable abbrev MulExtensionCoordsOf {G N : Type} [Group N] [Group G] (d : GroupSequenceData N G) (x : MulExtensionCoords N G) : Prop := x.1 = d
noncomputable abbrev MulExtensionCoordsAction {G N : Type} [Group N] [Group G] (x : MulExtensionCoords N G) : N := let l := x.2.1; let y := x.2.2; GroupExtension.Splitting.conjAct l y.2 y.1
noncomputable abbrev MulExtensionCoordsConj {G N : Type} [Group N] [Group G] (x : MulExtensionCoords N G) : N := let l := x.2.1; let y := x.2.2; GroupExtension.conjAct x.1.2 (l y.2) y.1
noncomputable abbrev MulExtensionCoordsProduct {G N : Type} [Group N] [Group G] (x : MulExtensionCoords N G) : GroupMiddleData N G := let l := x.2.1; let y := x.2.2; ⟨x.1,GroupExtension.Splitting.semidirectProductMulEquiv l ⟨y.1,y.2⟩⟩
noncomputable abbrev MulExtensionCoordsExtension {G N : Type} [Group N] [Group G] (x : MulExtensionCoords N G) : GroupMiddleData N G := let l := x.2.1; let y := x.2.2; ⟨x.1,GroupExtension.Splitting.semidirectProductToGroupExtensionEquiv l ⟨y.1,y.2⟩⟩
/-- Additive extension diagram. -/
noncomputable abbrev AddSequenceDiagram (N G : Type) [AddGroup N] [AddGroup G] : Type 1 :=
  Σ e f : AddGroupSequenceData N G, {h : AddMonoidHom e.1 f.1 // h.comp e.2.inl = f.2.inl ∧ f.2.rightHom.comp h = e.2.rightHom}
noncomputable abbrev AddSequenceDiagramSourceOf {G N : Type} [AddGroup N] [AddGroup G] (d : AddGroupSequenceData N G) (x : AddSequenceDiagram N G) : Prop := x.1 = d
noncomputable abbrev AddSequenceDiagramIso {G N : Type} [AddGroup N] [AddGroup G] (x : AddSequenceDiagram N G) : AddGroupSequenceIsoData N G := ⟨x.1,x.2.1,AddGroupExtension.Equiv.ofAddMonoidHom x.2.2.val x.2.2.property.1 x.2.2.property.2⟩
noncomputable abbrev AddSequenceDiagramOriginal {G N : Type} [AddGroup N] [AddGroup G] (x : AddSequenceDiagram N G) : AddGroupSequenceData N G := x.1
noncomputable abbrev AddSequenceDiagramDom {G N : Type} [AddGroup N] [AddGroup G] (x : AddGroupSequenceIsoData N G) : AddGroupSequenceData N G := x.1
noncomputable abbrev AddSequenceDiagramOfIso {G N : Type} [AddGroup N] [AddGroup G] (x : AddGroupSequenceIsoData N G) : AddSequenceDiagram N G := let h := x.2.2; ⟨x.1,x.2.1,h.toAddEquiv.toAddMonoidHom,DFunLike.ext _ _ h.map_inl,DFunLike.ext _ _ h.rightHom_map⟩
/-- Multiplicative extension diagram. -/
noncomputable abbrev MulSequenceDiagram (N G : Type) [Group N] [Group G] : Type 1 :=
  Σ e f : GroupSequenceData N G, {h : MonoidHom e.1 f.1 // h.comp e.2.inl = f.2.inl ∧ f.2.rightHom.comp h = e.2.rightHom}
noncomputable abbrev MulSequenceDiagramSourceOf {G N : Type} [Group N] [Group G] (d : GroupSequenceData N G) (x : MulSequenceDiagram N G) : Prop := x.1 = d
noncomputable abbrev MulSequenceDiagramIso {G N : Type} [Group N] [Group G] (x : MulSequenceDiagram N G) : GroupSequenceIsoData N G := ⟨x.1,x.2.1,GroupExtension.Equiv.ofMonoidHom x.2.2.val x.2.2.property.1 x.2.2.property.2⟩
noncomputable abbrev MulSequenceDiagramOriginal {G N : Type} [Group N] [Group G] (x : MulSequenceDiagram N G) : GroupSequenceData N G := x.1
noncomputable abbrev MulSequenceDiagramDom {G N : Type} [Group N] [Group G] (x : GroupSequenceIsoData N G) : GroupSequenceData N G := x.1
noncomputable abbrev MulSequenceDiagramOfIso {G N : Type} [Group N] [Group G] (x : GroupSequenceIsoData N G) : MulSequenceDiagram N G := let h := x.2.2; ⟨x.1,x.2.1,h.toMulEquiv.toMonoidHom,DFunLike.ext _ _ h.map_inl,DFunLike.ext _ _ h.rightHom_map⟩
/-- Word in the free monoid. -/
noncomputable abbrev MulFreeWord (X : Type) : Type :=
  FreeMonoid X
noncomputable abbrev MulFreeWordRev {X : Type} (x : MulFreeWord X) : MulFreeWord X := FreeMonoid.reverse x
noncomputable abbrev MulFreeWordLetters {X : Type} (x : MulFreeWord X) : Set X := by classical exact ↑(FreeMonoid.symbols x)
noncomputable abbrev MulFreeWordSupport {X : Type} (x : MulFreeWord X) : Set X := {s | FreeMonoid.mem x s}
noncomputable abbrev MulFreeWordCount {X : Type} (s : X) (x : MulFreeWord X) : ℝ := by classical exact ↑(Multiplicative.toAdd (FreeMonoid.count s x))
noncomputable abbrev MulFreeWordTotal {X : Type} (s : Set X) (x : MulFreeWord X) : ℝ := by classical exact ↑(Multiplicative.toAdd (FreeMonoid.countP (fun i => i ∈ s) x))
noncomputable abbrev MulFreeWordRaw {X : Type} (s : Set X) (x : MulFreeWord X) : ℝ := by classical exact ↑(FreeMonoid.countP' (fun i => i ∈ s) x)
/-- Word in the free additive monoid. -/
noncomputable abbrev AddFreeWord (X : Type) : Type :=
  FreeAddMonoid X
noncomputable abbrev AddFreeWordRev {X : Type} (x : AddFreeWord X) : AddFreeWord X := FreeAddMonoid.reverse x
noncomputable abbrev AddFreeWordLetters {X : Type} (x : AddFreeWord X) : Set X := by classical exact ↑(FreeAddMonoid.symbols x)
noncomputable abbrev AddFreeWordSupport {X : Type} (x : AddFreeWord X) : Set X := {s | FreeAddMonoid.mem x s}
noncomputable abbrev AddFreeWordCount {X : Type} (s : X) (x : AddFreeWord X) : ℝ := by classical exact ↑(FreeAddMonoid.count s x)
noncomputable abbrev AddFreeWordTotal {X : Type} (s : Set X) (x : AddFreeWord X) : ℝ := by classical exact ↑(FreeAddMonoid.countP (fun i => i ∈ s) x)
noncomputable abbrev AddFreeWordRaw {X : Type} (s : Set X) (x : AddFreeWord X) : ℝ := by classical exact ↑(FreeAddMonoid.countP' (fun i => i ∈ s) x)
/-- Marked coxeter relabeling. -/
noncomputable abbrev MarkedCoxeterRelabel (X : Type) : Type :=
  CoxeterMatrix X × Equiv.Perm X × X × X
noncomputable abbrev MarkedCoxeterRelator {X : Type} (x : MarkedCoxeterRelabel X) : FreeGroup X := let m := x.1; let e := x.2.1; CoxeterMatrix.relation (CoxeterMatrix.reindex e m) x.2.2.1 x.2.2.2
noncomputable abbrev MarkedCoxeterRelations {X : Type} (x : MarkedCoxeterRelabel X) : Set (FreeGroup X) := let m := x.1; let e := x.2.1; CoxeterMatrix.relationsSet (CoxeterMatrix.reindex e m)
noncomputable abbrev MarkedCoxeterSimple {X : Type} (x : MarkedCoxeterRelabel X) : CoxeterWordPoint X := let m := x.1; let e := x.2.1; ⟨m,(CoxeterSystem.reindex (CoxeterMatrix.toCoxeterSystem m) e).simple x.2.2.1⟩
noncomputable abbrev MarkedCoxeterTransport {X : Type} (x : MarkedCoxeterRelabel X) : CoxeterWordPoint X := let m := x.1; let e := x.2.1; ⟨m,CoxeterMatrix.reindexGroupEquiv m e ((m.reindex e).simple x.2.2.1)⟩
noncomputable abbrev MarkedCoxeterMapped {X : Type} (x : MarkedCoxeterRelabel X) : CoxeterWordPoint X := let m := x.1; let e := x.2.1; ⟨m,(CoxeterSystem.map (m.reindex e).toCoxeterSystem (m.reindexGroupEquiv e)).simple x.2.2.1⟩
noncomputable abbrev MarkedCoxeterParity {X : Type} (x : MarkedCoxeterRelabel X) : ℝ := let m := x.1; let e := x.2.1; ↑(Multiplicative.toAdd (CoxeterSystem.lengthParity m.toCoxeterSystem (m.simple (e.symm x.2.2.1)))).val
/-- Marked coxeter assignment. -/
noncomputable abbrev MarkedCoxeterAssignment (G X : Type) [Monoid G] : Type :=
  Σ m : CoxeterMatrix X, {f : X → G // CoxeterMatrix.IsLiftable m f} × X × X
noncomputable abbrev AssignedCoxeterImage {X G : Type} [Monoid G] (x : MarkedCoxeterAssignment G X) : G := x.2.1.val x.2.2.1
noncomputable abbrev AssignedCoxeterLift {X G : Type} [Monoid G] (x : MarkedCoxeterAssignment G X) : G := CoxeterSystem.lift x.1.toCoxeterSystem x.2.1 (x.1.toCoxeterSystem.simple x.2.2.1)
noncomputable abbrev AssignedCoxeterLeft {X G : Type} [Monoid G] (x : MarkedCoxeterAssignment G X) : G := let s := x.1.toCoxeterSystem; s.lift x.2.1 (s.wordProd (CoxeterSystem.braidWord x.1 x.2.2.1 x.2.2.2))
noncomputable abbrev AssignedCoxeterRight {X G : Type} [Monoid G] (x : MarkedCoxeterAssignment G X) : G := let s := x.1.toCoxeterSystem; s.lift x.2.1 (s.wordProd (CoxeterSystem.braidWord x.1 x.2.2.2 x.2.2.1))
/-- Affine change of quadratic generator. -/
noncomputable abbrev QuadraticAffineChange (R : Type) [CommRing R] : Type :=
  R × R × Rˣ × R
noncomputable abbrev QuadraticAffineImage {R : Type} [CommRing R] (x : QuadraticAffineChange R) : QuadraticElementData R := let a := x.1; let b := x.2.1; let u := x.2.2.1; let k := x.2.2.2; ⟨a,b,QuadraticAlgebra.changeGenerator a b u k rfl rfl QuadraticAlgebra.omega⟩
noncomputable abbrev QuadraticAffineEquiv {R : Type} [CommRing R] (x : QuadraticAffineChange R) : QuadraticElementData R := let a := x.1; let b := x.2.1; let u := x.2.2.1; let k := x.2.2.2; ⟨a,b,QuadraticAlgebra.changeGeneratorEquiv a b u k rfl rfl QuadraticAlgebra.omega⟩
noncomputable abbrev QuadraticAffineExpression {R : Type} [CommRing R] (x : QuadraticAffineChange R) : QuadraticElementData R := let a := x.1; let b := x.2.1; let u := x.2.2.1; let k := x.2.2.2; ⟨a,b,(u : R) • QuadraticAlgebra.omega + algebraMap R _ k⟩
/-- Quadratic element admitting halves. -/
noncomputable abbrev HalvableQuadraticElement (R : Type) [CommRing R] : Type :=
  {_z : QuadraticElementData R // IsUnit (2 : R)}
noncomputable abbrev QuadraticDiscriminantImage {R : Type} [CommRing R] (x : HalvableQuadraticElement R) : QuadraticElementData R := letI : Invertible (2 : R) := IsUnit.invertible x.property; let a := x.val.1; let b := x.val.2.1; let z := x.val.2.2; let e := QuadraticAlgebra.algEquivDiscrZero a b; ⟨QuadraticAlgebra.discr a b,0,e z⟩
noncomputable abbrev QuadraticDiscriminantLift {R : Type} [CommRing R] (x : HalvableQuadraticElement R) : QuadraticElementData R := letI : Invertible (2 : R) := IsUnit.invertible x.property; let a := x.val.1; let b := x.val.2.1; let z := x.val.2.2; let e := QuadraticAlgebra.algEquivDiscrZero a b; ⟨QuadraticAlgebra.discr a b,0,QuadraticAlgebra.lift (QuadraticAlgebra.lift.symm e.toAlgHom) z⟩
/-- Input to a quaternion basis. -/
noncomputable abbrev QuaternionBasisInput (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  Σ b : QuaternionBasisData R A, QuaternionAlgebra R b.1 b.2.1 b.2.2.1
noncomputable abbrev QuaternionBasisInputOf {A R : Type} [CommRing R] [Ring A] [Algebra R A] (d : QuaternionBasisData R A) (x : QuaternionBasisInput R A) : Prop := x.1 = d
noncomputable abbrev QuaternionInputEval {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuaternionBasisInput R A) : A := let b := x.1.2.2.2; let z := x.2; QuaternionAlgebra.Basis.lift b z
noncomputable abbrev QuaternionInputMap {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuaternionBasisInput R A) : A := let b := x.1.2.2.2; let z := x.2; QuaternionAlgebra.Basis.liftHom b z
noncomputable abbrev QuaternionInputLift {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuaternionBasisInput R A) : A := let b := x.1.2.2.2; let z := x.2; QuaternionAlgebra.lift b z
noncomputable abbrev QuaternionBasisTransport {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuaternionBasisData R A) : QuaternionBasisData R A := ⟨x.1,x.2.1,x.2.2.1,QuaternionAlgebra.Basis.compHom (QuaternionAlgebra.Basis.self R) x.2.2.2.liftHom⟩
/-- Quaternion coordinate block. -/
noncomputable abbrev QuaternionPairedCoordinates (R : Type) [CommRing R] : Type :=
  (R × R) × (R × R)
noncomputable abbrev ClassicalQuaternionProduct {R : Type} [CommRing R] (x : Quaternion R) : QuaternionPairedCoordinates R := let v := Quaternion.equivProd R x; ((v.1,v.2.1),(v.2.2.1,v.2.2.2))
noncomputable abbrev ClassicalQuaternionTuple {R : Type} [CommRing R] (x : Quaternion R) : QuaternionPairedCoordinates R := let v := Quaternion.equivTuple R x; ((v 0,v 1),(v 2,v 3))
noncomputable abbrev ClassicalQuaternionOpposite {R : Type} [CommRing R] (x : Quaternion R) : QuaternionPairedCoordinates R := let z := MulOpposite.unop (Quaternion.starAe x); ((z.1,z.2),(z.3,z.4))
noncomputable abbrev ClassicalQuaternionStar {R : Type} [CommRing R] (x : Quaternion R) : QuaternionPairedCoordinates R := let z := Star.star x; ((z.1,z.2),(z.3,z.4))
noncomputable abbrev GeneralQuaternionProduct {R : Type} [CommRing R] (x : GeneralQuaternionData R) : QuaternionPairedCoordinates R := let v := QuaternionAlgebra.equivProd x.1 x.2.1 x.2.2.1 x.2.2.2; ((v.1,v.2.1),(v.2.2.1,v.2.2.2))
noncomputable abbrev GeneralQuaternionTuple {R : Type} [CommRing R] (x : GeneralQuaternionData R) : QuaternionPairedCoordinates R := let v := QuaternionAlgebra.addEquivTuple x.1 x.2.1 x.2.2.1 x.2.2.2; ((v 0,v 1),(v 2,v 3))
noncomputable abbrev GeneralQuaternionAdditive {R : Type} [CommRing R] (x : GeneralQuaternionData R) : QuaternionPairedCoordinates R := let v := QuaternionAlgebra.addEquivProd x.1 x.2.1 x.2.2.1 x.2.2.2; ((v.1,v.2.1),(v.2.2.1,v.2.2.2))
noncomputable abbrev GeneralQuaternionOpposite {R : Type} [CommRing R] (x : GeneralQuaternionData R) : QuaternionPairedCoordinates R := let z := MulOpposite.unop (QuaternionAlgebra.starAe x.2.2.2); ((z.1,z.2),(z.3,z.4))
noncomputable abbrev GeneralQuaternionStar {R : Type} [CommRing R] (x : GeneralQuaternionData R) : QuaternionPairedCoordinates R := let z := Star.star x.2.2.2; ((z.1,z.2),(z.3,z.4))
/-- Two parameter quaternion. -/
noncomputable abbrev AnticommutingQuaternion (R : Type) [CommRing R] : Type :=
  Σ a b : R, QuaternionAlgebra R a 0 b
noncomputable abbrev QuaternionGeneratorSwap {R : Type} [CommRing R] (x : AnticommutingQuaternion R) : AnticommutingQuaternion R := ⟨x.2.1,x.1,QuaternionAlgebra.swapEquiv x.1 x.2.1 x.2.2⟩
noncomputable abbrev QuaternionCoefficientSwap {R : Type} [CommRing R] (x : AnticommutingQuaternion R) : AnticommutingQuaternion R := let q := x.2.2; ⟨x.2.1,x.1,⟨q.1,q.3,q.2,-q.4⟩⟩
/-- Skew polynomial coefficient position. -/
noncomputable abbrev MarkedSkewCoefficient (R : Type) [Ring R] : Type :=
  SkewPolynomial R × ℕ
noncomputable abbrev SkewCoefficientErasure {R : Type} [Ring R] (x : MarkedSkewCoefficient R) : JASkewPolyOf R := SkewPolynomial.erase x.2 x.1
noncomputable abbrev SkewCoefficientZero {R : Type} [Ring R] (x : MarkedSkewCoefficient R) : JASkewPolyOf R := SkewPolynomial.update x.1 x.2 0
noncomputable abbrev SkewCoefficientReplace {R : Type} [Ring R] (x : MarkedSkewCoefficient R) (y : R) : MarkedSkewCoefficient R := (SkewPolynomial.update x.1 x.2 y,x.2)
noncomputable abbrev SkewCoefficientGet {R : Type} [Ring R] (x : MarkedSkewCoefficient R) : R := SkewPolynomial.coeff x.1 x.2
/-- Marked algebra descent. -/
noncomputable abbrev QuotientEvaluationPoint (R A : Type) [CommRing R] [Ring A] [Algebra R A] : Type :=
  Σ r : A → A → Prop, {f : A →ₐ[R] A // ∀ ⦃x y⦄, r x y → f x = f y} × A
noncomputable abbrev QuotientEvaluationLift {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuotientEvaluationPoint R A) : A := RingQuot.liftAlgHom R x.2.1 (RingQuot.mkAlgHom R x.1 x.2.2)
noncomputable abbrev QuotientEvaluationRing {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuotientEvaluationPoint R A) : A := RingQuot.lift (r := x.1) ⟨x.2.1.val.toRingHom,x.2.1.property⟩ (RingQuot.mkRingHom x.1 x.2.2)
noncomputable abbrev QuotientEvaluationDirect {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuotientEvaluationPoint R A) : A := x.2.1.val x.2.2
noncomputable abbrev QuotientEvaluationAlgRaw {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuotientEvaluationPoint R A) : A := RingQuot.preLiftAlgHom R (s := x.1) (f := x.2.1.val) x.2.1.property (RingQuot.mkAlgHom R x.1 x.2.2)
noncomputable abbrev QuotientEvaluationRingRaw {A R : Type} [CommRing R] [Ring A] [Algebra R A] (x : QuotientEvaluationPoint R A) : A := RingQuot.preLift (r := x.1) (f := x.2.1.val.toRingHom) x.2.1.property (RingQuot.mkRingHom x.1 x.2.2)
/-- an exponent and a rational coefficient -/
abbrev JBHahnAddSection : Type _ := ℤ × ℚ
noncomputable abbrev JBHahnAddSectionProperty (x : JBHahnAddSection) : Prop := by
  rcases x with ⟨a,r⟩
  exact HahnSeries.coeff.addMonoidHom a (HahnSeries.single.addMonoidHom a r) = r
/-- an exponent and a rational coefficient -/
abbrev JBHahnLinearSection : Type _ := ℤ × ℚ
noncomputable abbrev JBHahnLinearSectionProperty (x : JBHahnLinearSection) : Prop := by
  rcases x with ⟨a,r⟩
  exact HahnSeries.coeff.linearMap (R := ℚ) a (HahnSeries.single.linearMap (R := ℚ) a r) = r
/-- a finitely supported family of rational coefficients and an exponent -/
abbrev JBHahnSparseSection : Type _ := (ℤ →₀ ℚ) × ℤ
noncomputable abbrev JBHahnSparseSectionProperty (x : JBHahnSparseSection) : Prop := by
  rcases x with ⟨f,a⟩
  exact (HahnSeries.ofFinsuppLinearMap ℚ f).coeff a = f a ∧ (HahnSeries.ofFinsupp f).coeff a = f a
/-- a rational Hahn series and an integer cutoff -/
abbrev JBHahnTruncate : Type _ := HahnSeries ℤ ℚ × ℤ
noncomputable abbrev JBHahnTruncateProperty (x : JBHahnTruncate) : Prop := by
  rcases x with ⟨f,a⟩
  exact HahnSeries.truncLTLinearMap ℚ a f = HahnSeries.truncLT a f ∧ (HahnSeries.truncLT a f).coeff a = 0
/-- an iterated Hahn series with integer exponents -/
abbrev JBHahnIterator : Type _ := HahnSeries ℤ (HahnSeries ℤ ℚ)
noncomputable abbrev JBHahnIteratorProperty (x : JBHahnIterator) : Prop := by
  let f := x
  exact HahnSeries.toIterate (HahnSeries.ofIterate f) = f ∧ HahnSeries.iterateEquiv f = HahnSeries.ofIterate f
/-- a Hahn series with coefficients in the additive opposite -/
abbrev JBHahnOpposite : Type _ := HahnSeries ℤ (AddOpposite ℚ)
noncomputable abbrev JBHahnOppositeProperty (x : JBHahnOpposite) : Prop := by
  let f := x
  exact HahnSeries.addOppositeEquiv.symm (HahnSeries.addOppositeEquiv f) = f
/-- a coefficient function on integers with support bounded below -/
abbrev JBHahnBoundedSupport : Type _ := Σ f : ℤ → ℚ, PLift (BddBelow (Function.support f))
noncomputable abbrev JBHahnBoundedSupportProperty (x : JBHahnBoundedSupport) : Prop := by
  rcases x with ⟨f,h⟩
  exact (HahnSeries.ofSuppBddBelow f h.down).coeff = f
/-- a rational Hahn series with natural exponents -/
abbrev JBHahnNaturalPower : Type _ := HahnSeries ℕ ℚ
noncomputable abbrev JBHahnNaturalPowerProperty (x : JBHahnNaturalPower) : Prop := by
  let f := x
  exact HahnSeries.toPowerSeries f = HahnSeries.toPowerSeriesAlg ℚ f
/-- a power series in three variables -/
abbrev JBHahnManyPower : Type _ := MvPowerSeries (Fin 3) ℚ
noncomputable abbrev JBHahnManyPowerProperty (x : JBHahnManyPower) : Prop := by
  let f := x
  exact HahnSeries.toMvPowerSeries (HahnSeries.toMvPowerSeries.symm f) = f
/-- an ideal sheaf on a scheme -/
abbrev JBIdealSheafRebuild : Type _ := Σ X : AlgebraicGeometry.Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBIdealSheafRebuildProperty (x : JBIdealSheafRebuild) : Prop := by
  rcases x with ⟨X,I⟩
  exact AlgebraicGeometry.Scheme.IdealSheafData.gci.choice I.ideal (by rw [AlgebraicGeometry.Scheme.IdealSheafData.ofIdeals_ideal]) = I
/-- a summable family with an exponent and index -/
abbrev JBHahnFamilyCoefficient : Type _ := HahnSeries.SummableFamily ℤ ℚ ℕ × ℤ × ℕ
noncomputable abbrev JBHahnFamilyCoefficientProperty (x : JBHahnFamilyCoefficient) : Prop := by
  rcases x with ⟨f,a,i⟩
  exact f.coeff a i = (f i).coeff a
/-- a single summand at a specified index -/
abbrev JBHahnFamilySingle : Type _ := ℕ × HahnSeries ℤ ℚ
noncomputable abbrev JBHahnFamilySingleProperty (x : JBHahnFamilySingle) : Prop := by
  rcases x with ⟨i,x⟩
  exact (HahnSeries.SummableFamily.single i x).hsum = x
/-- a finitely supported family of series and an index -/
abbrev JBHahnFamilySparse : Type _ := (ℕ →₀ HahnSeries ℤ ℚ) × ℕ
noncomputable abbrev JBHahnFamilySparseProperty (x : JBHahnFamilySparse) : Prop := by
  rcases x with ⟨f,i⟩
  exact HahnSeries.SummableFamily.ofFinsupp f i = f i
/-- two summable families of rational Hahn series -/
abbrev JBHahnFamilyLinear : Type _ := HahnSeries.SummableFamily ℤ ℚ ℕ × HahnSeries.SummableFamily ℤ ℚ ℕ
noncomputable abbrev JBHahnFamilyLinearProperty (x : JBHahnFamilyLinear) : Prop := by
  rcases x with ⟨f,g⟩
  exact (HahnSeries.SummableFamily.lsum (Γ := ℤ) (R := ℚ) (α := ℕ)) (f + g) = f.hsum + g.hsum
/-- two summable families of rational Hahn series -/
abbrev JBHahnFamilyProduct : Type _ := HahnSeries.SummableFamily ℤ ℚ ℕ × HahnSeries.SummableFamily ℤ ℚ ℕ
noncomputable abbrev JBHahnFamilyProductProperty (x : JBHahnFamilyProduct) : Prop := by
  rcases x with ⟨f,g⟩
  exact (HahnSeries.SummableFamily.mul f g).hsum = f.hsum * g.hsum
/-- a summable family with a permutation of the indices -/
abbrev JBHahnFamilyPerm : Type _ := HahnSeries.SummableFamily ℤ ℚ ℕ × Equiv.Perm ℕ
noncomputable abbrev JBHahnFamilyPermProperty (x : JBHahnFamilyPerm) : Prop := by
  rcases x with ⟨f,e⟩
  exact (HahnSeries.SummableFamily.Equiv e f).hsum = f.hsum
/-- a summable family with an embedding of the indices -/
abbrev JBHahnFamilyExtension : Type _ := HahnSeries.SummableFamily ℤ ℚ ℕ × (ℕ ↪ ℤ)
noncomputable abbrev JBHahnFamilyExtensionProperty (x : JBHahnFamilyExtension) : Prop := by
  rcases x with ⟨f,e⟩
  exact (f.embDomain e).hsum = f.hsum
/-- a family with scalar weights and a marked index -/
abbrev JBHahnFamilyScalar : Type _ := HahnSeries.SummableFamily ℤ ℚ ℕ × (ℕ → ℚ) × ℕ
noncomputable abbrev JBHahnFamilyScalarProperty (x : JBHahnFamilyScalar) : Prop := by
  rcases x with ⟨f,w,i⟩
  exact HahnSeries.SummableFamily.smulFamily w f i = w i • f i
/-- a series and a marked index in a finite family -/
abbrev JBHahnFamilyConstant : Type _ := HahnSeries ℤ ℚ × Fin 4
noncomputable abbrev JBHahnFamilyConstantProperty (x : JBHahnFamilyConstant) : Prop := by
  rcases x with ⟨f,i⟩
  exact HahnSeries.SummableFamily.const (Fin 4) f i = f
/-- a Hahn series of positive order and a natural exponent -/
abbrev JBHahnFamilyPowers : Type _ := Σ f : HahnSeries ℤ ℚ, PLift (0 < f.orderTop) × ℕ
noncomputable abbrev JBHahnFamilyPowersProperty (x : JBHahnFamilyPowers) : Prop := by
  rcases x with ⟨f,h,n⟩
  exact HahnSeries.SummableFamily.powers f n = f ^ n
/-- a series of positive order and a marked term in a power series -/
abbrev JBHahnFamilySubstitution : Type _ := Σ f : HahnSeries ℤ ℚ, PLift (0 < f.orderTop) × PowerSeries ℚ × ℕ
noncomputable abbrev JBHahnFamilySubstitutionProperty (x : JBHahnFamilySubstitution) : Prop := by
  rcases x with ⟨f,h,p,n⟩
  exact HahnSeries.SummableFamily.powerSeriesFamily f p n = p.coeff n • f ^ n
/-- a Hahn series differing from one by a series of positive order with exponent and index -/
abbrev JBHahnFamilyBinomial : Type _ := Σ f : HahnSeries ℤ ℚ, PLift (0 < (f - 1).orderTop) × ℚ × ℕ
noncomputable abbrev JBHahnFamilyBinomialProperty (x : JBHahnFamilyBinomial) : Prop := by
  rcases x with ⟨f,h,r,n⟩
  exact HahnSeries.SummableFamily.binomialFamily f r n = Ring.choose r n • (f - 1) ^ n
/-- a Hahn series whose difference from one has positive order -/
abbrev JBHahnNearUnit : Type _ := Σ f : HahnSeries ℤ ℚ, PLift (0 < (f - 1).orderTop)
noncomputable abbrev JBHahnNearUnitProperty (x : JBHahnNearUnit) : Prop := by
  rcases x with ⟨f,h⟩
  exact (HahnSeries.toOrderTopSubOnePos h.down : HahnSeries.orderTopSubOnePos ℤ ℚ).val.val = f
/-- two summable families of rational Hahn series -/
abbrev JBHahnFamilyAction : Type _ := HahnSeries.SummableFamily ℤ ℚ ℕ × HahnSeries.SummableFamily ℤ ℚ ℕ
noncomputable abbrev JBHahnFamilyActionProperty (x : JBHahnFamilyAction) : Prop := by
  rcases x with ⟨f,g⟩
  exact (HahnSeries.SummableFamily.smul f g).hsum = f.hsum * g.hsum
/-- a finite Archimedean class of rational Hahn series -/
abbrev JBHahnFiniteLex : Type _ := FiniteArchimedeanClass (Lex (HahnSeries ℤ ℚ))
noncomputable abbrev JBHahnFiniteLexProperty (x : JBHahnFiniteLex) : Prop := by
  exact HahnSeries.finiteArchimedeanClassOrderHomInvLex ℤ ℚ (HahnSeries.finiteArchimedeanClassOrderHomLex ℤ ℚ x) = x
/-- a finite Archimedean class of rational Hahn series -/
abbrev JBHahnFiniteIndex : Type _ := FiniteArchimedeanClass (Lex (HahnSeries ℤ ℚ))
noncomputable abbrev JBHahnFiniteIndexProperty (x : JBHahnFiniteIndex) : Prop := by
  exact let e := HahnSeries.finiteArchimedeanClassOrderIso ℤ ℚ; e.symm (e x) = x
/-- an Archimedean class of rational Hahn series -/
abbrev JBHahnTopIndex : Type _ := ArchimedeanClass (Lex (HahnSeries ℤ ℚ))
noncomputable abbrev JBHahnTopIndexProperty (x : JBHahnTopIndex) : Prop := by
  exact let e := HahnSeries.archimedeanClassOrderIsoWithTop ℤ ℚ; e.symm (e x) = x
/-- an infinite cardinal and a rational Hahn series -/
abbrev JBHahnAddBounds : Type _ := Σ κ : Cardinal.{0}, PLift (Fact (Cardinal.aleph0 ≤ κ)) × HahnSeries ℤ ℚ
noncomputable abbrev JBHahnAddBoundsProperty (x : JBHahnAddBounds) : Prop := by
  rcases x with ⟨κ,⟨h⟩,f⟩
  exact f ∈ HahnSeries.cardSuppLTAddSubmonoid ℤ ℚ κ ↔ f ∈ HahnSeries.cardSuppLTAddSubgroup ℤ ℚ κ
/-- an infinite cardinal and a rational Hahn series -/
abbrev JBHahnRingBounds : Type _ := Σ κ : Cardinal.{0}, PLift (Fact (Cardinal.aleph0 ≤ κ)) × HahnSeries ℤ ℚ
noncomputable abbrev JBHahnRingBoundsProperty (x : JBHahnRingBounds) : Prop := by
  rcases x with ⟨κ,⟨h⟩,f⟩
  exact f ∈ HahnSeries.cardSuppLTSubring ℤ ℚ κ ↔ f.cardSupp < κ
/-- an uncountable cardinal and a rational Hahn series -/
abbrev JBHahnFieldBounds : Type _ := Σ κ : Cardinal.{0}, PLift (Fact (Cardinal.aleph0 < κ)) × HahnSeries ℤ ℚ
noncomputable abbrev JBHahnFieldBoundsProperty (x : JBHahnFieldBounds) : Prop := by
  rcases x with ⟨κ,⟨h⟩,f⟩
  exact f ∈ HahnSeries.cardSuppLTSubfield ℤ ℚ κ ↔ f.cardSupp < κ
/-- a binary Witt vector with a shorter and longer length -/
abbrev JBWittTruncate : Type _ := Σ n : ℕ, Σ m : ℕ, PLift (n ≤ m) × WittVector 2 ℤ
noncomputable abbrev JBWittTruncateProperty (x : JBWittTruncate) : Prop := by
  rcases x with ⟨n,m,h,x⟩
  exact TruncatedWittVector.truncate h.down (WittVector.truncate m x) = WittVector.truncate n x
/-- a truncated binary Witt vector -/
abbrev JBWittExtend : Type _ := Σ n : ℕ, TruncatedWittVector 2 n ℤ
noncomputable abbrev JBWittExtendProperty (x : JBWittExtend) : Prop := by
  rcases x with ⟨n,x⟩
  exact WittVector.truncateFun n x.out = x
/-- a finite vector of integer coordinates and an index -/
abbrev JBWittCoordinates : Type _ := Σ n : ℕ, (Fin n → ℤ) × Fin n
noncomputable abbrev JBWittCoordinatesProperty (x : JBWittCoordinates) : Prop := by
  rcases x with ⟨n,f,i⟩
  exact (TruncatedWittVector.mk 2 f).coeff i = f i
/-- a Witt vector over the two element field -/
abbrev JBWittPadicRoundTrip : Type _ := WittVector 2 (ZMod 2)
noncomputable abbrev JBWittPadicRoundTripProperty (x : JBWittPadicRoundTrip) : Prop := by
  let f := x
  exact WittVector.fromPadicInt 2 (WittVector.toPadicInt 2 f) = f
/-- a length and a Witt vector over the two element field -/
abbrev JBWittResidue : Type _ := ℕ × WittVector 2 (ZMod 2)
noncomputable abbrev JBWittResidueProperty (x : JBWittResidue) : Prop := by
  rcases x with ⟨n,f⟩
  exact TruncatedWittVector.zmodEquivTrunc 2 n (WittVector.toZModPow 2 n f) = WittVector.truncate n f
/-- a binary Witt vector and an index -/
abbrev JBWittTail : Type _ := WittVector 2 ℤ × ℕ
noncomputable abbrev JBWittTailProperty (x : JBWittTail) : Prop := by
  rcases x with ⟨f,n⟩
  exact WittVector.init n f + WittVector.tail n f = f
/-- a binary Witt vector with shift and coordinate -/
abbrev JBWittShift : Type _ := WittVector 2 ℤ × ℕ × ℕ
noncomputable abbrev JBWittShiftProperty (x : JBWittShift) : Prop := by
  rcases x with ⟨f,n,k⟩
  exact (WittVector.shift f n).coeff k = f.coeff (n+k)
/-- an integer lifted to the binary Witt vectors -/
abbrev JBWittTeich : Type _ := ℤ
noncomputable abbrev JBWittTeichProperty (x : JBWittTeich) : Prop := by
  let f := x
  exact WittVector.constantCoeff (WittVector.teichmullerFun 2 f) = f
/-- a rational binary Witt vector -/
abbrev JBWittGhost : Type _ := WittVector 2 ℚ
noncomputable abbrev JBWittGhostProperty (x : JBWittGhost) : Prop := by
  let f := x
  exact (WittVector.ghostEquiv 2 ℚ).symm (WittVector.ghostMap f) = f
/-- a Witt vector over the two element field -/
abbrev JBWittFrobenius : Type _ := WittVector 2 (ZMod 2)
noncomputable abbrev JBWittFrobeniusProperty (x : JBWittFrobenius) : Prop := by
  let f := x
  exact (WittVector.frobeniusEquiv 2 (ZMod 2)).symm (WittVector.frobeniusFun f) = f
/-- a compatible family of maps into truncated Witt vectors with length and argument -/
abbrev JBWittLiftFunction : Type _ := {f : ∀ k : ℕ, ℤ →+* TruncatedWittVector 2 k ℤ // ∀ i j (h : i ≤ j), (TruncatedWittVector.truncate h).comp (f j) = f i} × ℕ × ℤ
noncomputable abbrev JBWittLiftFunctionProperty (x : JBWittLiftFunction) : Prop := by
  rcases x with ⟨f,n,z⟩
  exact WittVector.truncate n (WittVector.liftFun f.val z) = f.val n z
/-- a compatible family of ring maps and a marked length -/
abbrev JBWittLiftMap : Type _ := {f : ∀ k : ℕ, ℤ →+* TruncatedWittVector 2 k ℤ // ∀ i j (h : i ≤ j), (TruncatedWittVector.truncate h).comp (f j) = f i} × ℕ
noncomputable abbrev JBWittLiftMapProperty (x : JBWittLiftMap) : Prop := by
  rcases x with ⟨f,n⟩
  exact (WittVector.truncate n).comp (WittVector.lift f.val f.property) = f.val n
/-- a compatible family of maps into truncated Witt vectors -/
abbrev JBWittLiftUniversal : Type _ := {f : ∀ k : ℕ, ℤ →+* TruncatedWittVector 2 k ℤ // ∀ i j (h : i ≤ j), (TruncatedWittVector.truncate h).comp (f j) = f i}
noncomputable abbrev JBWittLiftUniversalProperty (x : JBWittLiftUniversal) : Prop := by
  let f := x
  exact (WittVector.liftEquiv (p := 2) (S := ℤ) (R := ℤ)).symm ((WittVector.liftEquiv (p := 2) (S := ℤ) (R := ℤ)) f) = f
/-- a Witt vector and its invertible initial coefficient -/
abbrev JBWittUnitValue : Type _ := Σ f : WittVector 2 (ZMod 2), Σ a : (ZMod 2)ˣ, PLift (f.coeff 0 = a)
noncomputable abbrev JBWittUnitValueProperty (x : JBWittUnitValue) : Prop := by
  rcases x with ⟨f,a,h⟩
  exact (WittVector.mkUnit h.down).val = f
/-- a Witt vector with invertible first coefficient and a recursion index -/
abbrev JBWittUnitRecursion : Type _ := Σ f : WittVector 2 (ZMod 2), Σ a : (ZMod 2)ˣ, PLift (f.coeff 0 = a) × ℕ
noncomputable abbrev JBWittUnitRecursionProperty (x : JBWittUnitRecursion) : Prop := by
  rcases x with ⟨f,a,h,n⟩
  exact ((WittVector.mkUnit h.down)⁻¹).val.coeff (n+1) = WittVector.succNthValUnits n a f (fun i => WittVector.inverseCoeff a f i.val)
/-- a Witt vector over the two element field -/
abbrev JBWittPrimeQuotient : Type _ := WittVector 2 (ZMod 2)
noncomputable abbrev JBWittPrimeQuotientProperty (x : JBWittPrimeQuotient) : Prop := by
  let f := x
  exact WittVector.quotientPEquiv (p := 2) (k := ZMod 2) (Quot.mk _ f) = WittVector.constantCoeff f
/-- two Witt vectors with nonzero constant coefficients over an algebraically closed field of characteristic two -/
abbrev JBWittBaseSolution : Type _ := Σ k : Type, Σ f : Field k, letI := f; Σ c : PLift (CharP k 2), letI := c.down; Σ _d : PLift (IsAlgClosed k), Σ a : WittVector 2 k, Σ b : WittVector 2 k, PLift (a.coeff 0 ≠ 0) × PLift (b.coeff 0 ≠ 0)
noncomputable abbrev JBWittBaseSolutionProperty (x : JBWittBaseSolution) : Prop := by
  rcases x with ⟨k,f,⟨c⟩,⟨d⟩,a,b,_,_⟩
  exact WittVector.RecursionBase.solution 2 a b ≠ 0
/-- two Witt vectors with nonzero constant coefficients over an algebraically closed field of characteristic two -/
abbrev JBWittFrobeniusSolve : Type _ := Σ k : Type, Σ f : Field k, letI := f; Σ c : PLift (CharP k 2), letI := c.down; Σ _d : PLift (IsAlgClosed k), Σ a : WittVector 2 k, Σ b : WittVector 2 k, PLift (a.coeff 0 ≠ 0) × PLift (b.coeff 0 ≠ 0)
noncomputable abbrev JBWittFrobeniusSolveProperty (x : JBWittFrobeniusSolve) : Prop := by
  rcases x with ⟨k,f,⟨c⟩,⟨d⟩,a,b,h,g⟩
  exact let x := WittVector.frobeniusRotation 2 h.down g.down; WittVector.frobenius x * a = x * b
/-- two Witt vectors with nonzero initial coefficients and a finite sequence of coefficients over an algebraically closed field of characteristic two -/
abbrev JBWittSuccRoot : Type _ := Σ k : Type, Σ f : Field k, letI := f; Σ c : PLift (CharP k 2), letI := c.down; Σ _d : PLift (IsAlgClosed k), Σ a : WittVector 2 k, Σ b : WittVector 2 k, PLift (a.coeff 0 ≠ 0) × PLift (b.coeff 0 ≠ 0) × Σ n : ℕ, Fin (n+1) → k
noncomputable abbrev JBWittSuccRootProperty (x : JBWittSuccRoot) : Prop := by
  rcases x with ⟨k,f,⟨c⟩,⟨d⟩,a,b,h,g,n,u⟩
  exact (WittVector.RecursionMain.succNthDefiningPoly 2 n a b u).IsRoot (WittVector.RecursionMain.succNthVal 2 n a b u h.down g.down)
/-- an element of an isocrystal over the field of two elements -/
abbrev JBWittIsoFrob : Type _ := Σ V : Type, Σ a : AddCommGroup V, letI := a; Σ _i : WittVector.Isocrystal 2 (ZMod 2) V, V
noncomputable abbrev JBWittIsoFrobProperty (x : JBWittIsoFrob) : Prop := by
  rcases x with ⟨V,a,i,x⟩
  exact let e := WittVector.Isocrystal.frobenius 2 (ZMod 2) (V := V); e.toEquiv.symm (e.toEquiv x) = x
/-- a point of the spectrum of the fiber algebra over a prime -/
abbrev JBPrimeFiber0 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ p : PrimeSpectrum R, PrimeSpectrum (p.asIdeal.Fiber S)
noncomputable abbrev JBPrimeFiber0Property (x : JBPrimeFiber0) : Prop := by
  rcases x with ⟨R,r,S,s,a,p,x⟩
  exact let e := PrimeSpectrum.preimageEquivFiber R S p; e (e.symm x) = x
/-- a point of the spectrum of the fiber algebra over a prime -/
abbrev JBPrimeFiber1 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ p : PrimeSpectrum R, PrimeSpectrum (p.asIdeal.Fiber S)
noncomputable abbrev JBPrimeFiber1Property (x : JBPrimeFiber1) : Prop := by
  rcases x with ⟨R,r,S,s,a,p,x⟩
  exact let e := PrimeSpectrum.preimageOrderIsoFiber R S p; e (e.symm x) = x
/-- a point of the spectrum of the fiber algebra over a prime -/
abbrev JBPrimeFiber2 : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ p : PrimeSpectrum R, PrimeSpectrum (p.asIdeal.Fiber S)
noncomputable abbrev JBPrimeFiber2Property (x : JBPrimeFiber2) : Prop := by
  rcases x with ⟨R,r,S,s,a,p,x⟩
  exact let e := PrimeSpectrum.preimageHomeomorphFiber R S p; e (e.symm x) = x
/-- a point of the fiber algebra spectrum -/
abbrev JBPrimeFiberOver : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ p : PrimeSpectrum R, PrimeSpectrum (p.asIdeal.Fiber S)
noncomputable abbrev JBPrimeFiberOverProperty (x : JBPrimeFiberOver) : Prop := by
  rcases x with ⟨R,r,S,s,a,p,x⟩
  exact let e := PrimeSpectrum.primesOverOrderIsoFiber R S p.asIdeal; e (e.symm x) = x
/-- a ring map to a nontrivial ring with a local subring and a target point -/
abbrev JBLocalSubMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; PLift (Nontrivial S) × (R →+* S) × LocalSubring R × S
noncomputable abbrev JBLocalSubMapProperty (x : JBLocalSubMap) : Prop := by
  rcases x with ⟨R,r,S,s,⟨n⟩,f,A,x⟩
  exact x ∈ (LocalSubring.map f A).toSubring ↔ ∃ y ∈ A.toSubring, f y = x
/-- a ring map from a local ring to a nontrivial ring and a target point -/
abbrev JBLocalSubRange : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; PLift (Nontrivial S) × PLift (IsLocalRing R) × (R →+* S) × S
noncomputable abbrev JBLocalSubRangeProperty (x : JBLocalSubRange) : Prop := by
  rcases x with ⟨R,r,S,s,⟨n⟩,⟨l⟩,f,x⟩
  exact x ∈ (LocalSubring.range f).toSubring ↔ ∃ y, f y = x
/-- a local subring with a second description of its carrier and a point -/
abbrev JBLocalSubCopy : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ A : LocalSubring R, Σ U : Set R, PLift (U = ↑A.toSubring) × R
noncomputable abbrev JBLocalSubCopyProperty (x : JBLocalSubCopy) : Prop := by
  rcases x with ⟨R,r,A,U,h,x⟩
  exact x ∈ (A.copy U h.down).toSubring ↔ x ∈ A.toSubring
/-- an element of the local subring attached to a prime in a subring of a field -/
abbrev JBLocalSubPrime : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ A : Subring K, Σ P : Ideal A, Σ h : PLift P.IsPrime, letI := h.down; (LocalSubring.ofPrime A P).toSubring
noncomputable abbrev JBLocalSubPrimeProperty (x : JBLocalSubPrime) : Prop := by
  rcases x with ⟨K,k,A,P,⟨h⟩,x⟩
  exact let e := LocalSubring.ofPrimeEquiv A P; e (e.symm x) = x
/-- a local homomorphism and a source element -/
abbrev JBLocalResidueMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; PLift (IsLocalRing R) × PLift (IsLocalRing S) × Σ f : R →+* S, PLift (IsLocalHom f) × R
noncomputable abbrev JBLocalResidueMapProperty (x : JBLocalResidueMap) : Prop := by
  rcases x with ⟨R,r,S,s,⟨u⟩,⟨v⟩,f,⟨h⟩,x⟩
  exact IsLocalRing.ResidueField.map f (IsLocalRing.residue R x) = IsLocalRing.residue S (f x)
/-- a local map into a field and a source element -/
abbrev JBLocalResidueLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : Field S, letI := s; PLift (IsLocalRing R) × Σ f : R →+* S, PLift (IsLocalHom f) × R
noncomputable abbrev JBLocalResidueLiftProperty (x : JBLocalResidueLift) : Prop := by
  rcases x with ⟨R,r,S,s,⟨u⟩,f,⟨h⟩,x⟩
  exact IsLocalRing.ResidueField.lift f (IsLocalRing.residue R x) = f x
/-- an equivalence of local rings with a source residue class -/
abbrev JBLocalResidueEquiv : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ u : PLift (IsLocalRing R), letI := u.down; PLift (IsLocalRing S) × (R ≃+* S) × IsLocalRing.ResidueField R
noncomputable abbrev JBLocalResidueEquivProperty (x : JBLocalResidueEquiv) : Prop := by
  rcases x with ⟨R,r,S,s,⟨u⟩,⟨v⟩,f,x⟩
  exact let e := IsLocalRing.ResidueField.mapEquiv f; e.symm (e x) = x
/-- two automorphisms of a local ring -/
abbrev JBLocalResidueAut : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; PLift (IsLocalRing R) × RingAut R × RingAut R
noncomputable abbrev JBLocalResidueAutProperty (x : JBLocalResidueAut) : Prop := by
  rcases x with ⟨R,r,⟨u⟩,f,g⟩
  exact IsLocalRing.ResidueField.mapAut (f*g) = IsLocalRing.ResidueField.mapAut f * IsLocalRing.ResidueField.mapAut g
/-- a local endomorphism of a local algebra over a local ring and a marked element -/
abbrev JBLocalAlgebraHom : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (IsLocalRing R) × PLift (IsLocalRing S) × PLift (IsLocalHom (algebraMap R S)) × Σ f : S →ₐ[R] S, PLift (IsLocalHom f) × S
noncomputable abbrev JBLocalAlgebraHomProperty (x : JBLocalAlgebraHom) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨u⟩,⟨v⟩,⟨l⟩,f,⟨h⟩,x⟩
  exact IsLocalRing.ResidueField.mapAlgHom f (IsLocalRing.residue S x) = IsLocalRing.ResidueField.mapAlgHom' f (IsLocalRing.residue S x)
/-- an automorphism of a local algebra over a local ring and a marked element -/
abbrev JBLocalAlgebraAut : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; PLift (IsLocalRing R) × PLift (IsLocalRing S) × PLift (IsLocalHom (algebraMap R S)) × (S ≃ₐ[R] S) × S
noncomputable abbrev JBLocalAlgebraAutProperty (x : JBLocalAlgebraAut) : Prop := by
  rcases x with ⟨R,r,S,s,a,⟨u⟩,⟨v⟩,⟨l⟩,f,x⟩
  exact IsLocalRing.ResidueField.mapAlgEquiv f (IsLocalRing.residue S x) = IsLocalRing.ResidueField.mapAlgEquiv' f (IsLocalRing.residue S x)
/-- a map of rings with compatible primes and a marked source element -/
abbrev JBIdealResidueMap : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ P : PrimeSpectrum R, Σ Q : PrimeSpectrum S, Σ f : R →+* S, PLift (P.asIdeal = Q.asIdeal.comap f) × R
noncomputable abbrev JBIdealResidueMapProperty (x : JBIdealResidueMap) : Prop := by
  rcases x with ⟨R,r,S,s,P,Q,f,h,x⟩
  exact Ideal.ResidueField.map P.asIdeal Q.asIdeal f h.down (algebraMap R P.asIdeal.ResidueField x) = algebraMap S Q.asIdeal.ResidueField (f x)
/-- a map killing a prime and sending its complement to units with a marked element -/
abbrev JBIdealResidueLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ P : PrimeSpectrum R, Σ f : R →+* S, PLift (P.asIdeal ≤ RingHom.ker f) × PLift (P.asIdeal.primeCompl ≤ (IsUnit.submonoid S).comap f) × R
noncomputable abbrev JBIdealResidueLiftProperty (x : JBIdealResidueLift) : Prop := by
  rcases x with ⟨R,r,S,s,P,f,h,g,x⟩
  exact Ideal.ResidueField.lift P.asIdeal f h.down g.down (algebraMap R P.asIdeal.ResidueField x) = f x
/-- a prime of a field and a field element -/
abbrev JBIdealResidueField : Type _ := Σ K : Type, Σ k : Field K, letI := k; PrimeSpectrum K × K
noncomputable abbrev JBIdealResidueFieldProperty (x : JBIdealResidueField) : Prop := by
  rcases x with ⟨K,k,P,x⟩
  exact P.asIdeal.algEquivResidueFieldOfField x = algebraMap K P.asIdeal.ResidueField x
/-- an algebra endomorphism killing a prime and sending its complement to units and a marked element -/
abbrev JBIdealResidueAlgebraLift : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum S, Σ f : S →ₐ[R] S, PLift (P.asIdeal ≤ RingHom.ker f) × PLift (P.asIdeal.primeCompl ≤ (IsUnit.submonoid S).comap f) × S
noncomputable abbrev JBIdealResidueAlgebraLiftProperty (x : JBIdealResidueAlgebraLift) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,f,h,g,x⟩
  exact Ideal.ResidueField.liftₐ P.asIdeal f h.down g.down (algebraMap S P.asIdeal.ResidueField x) = f x
/-- an algebra automorphism preserving a prime and a marked residue class -/
abbrev JBIdealResidueAlgebraEquiv : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ S : Type, Σ s : CommRing S, letI := s; Σ a : Algebra R S, letI := a; Σ P : PrimeSpectrum S, Σ f : S ≃ₐ[R] S, PLift (P.asIdeal = P.asIdeal.comap f) × P.asIdeal.ResidueField
noncomputable abbrev JBIdealResidueAlgebraEquivProperty (x : JBIdealResidueAlgebraEquiv) : Prop := by
  rcases x with ⟨R,r,S,s,a,P,f,h,x⟩
  exact Ideal.residueFieldAlgEquiv P.asIdeal P.asIdeal f h.down x = Ideal.residueFieldRingEquiv P.asIdeal P.asIdeal f.toRingEquiv h.down x
/-- Star monoid endomorphism. -/
noncomputable abbrev StarMonoidSelfMap (X : Type) [Monoid X] [StarMul X] : Type :=
  StarMonoidHom X X
/-- Star monoid automorphism. -/
noncomputable abbrev StarMonoidAutoMap (X : Type) [Monoid X] [StarMul X] : Type :=
  StarMulEquiv X X
noncomputable abbrev StarMonoidComposite {X : Type} [Monoid X] [StarMul X] (f g : StarMonoidSelfMap X) : StarMonoidSelfMap X := StarMonoidHom.comp f g
noncomputable abbrev StarMonoidValue {X : Type} [Monoid X] [StarMul X] (f : StarMonoidSelfMap X) (x : X) : X := StarMonoidHom.Simps.coe f x
noncomputable abbrev StarMonoidIdentity {X : Type} [Monoid X] [StarMul X] (x : X) : X := StarMonoidHom.id X x
noncomputable abbrev StarMonoidConj {X : Type} [Monoid X] [StarMul X] (f : StarMonoidSelfMap X) : StarMonoidSelfMap X := StarMonoidHom.copy f (fun x => Star.star (f (Star.star x))) (by funext x; exact (congrArg Star.star (f.map_star' x)).trans (star_star (f x)))
noncomputable abbrev StarMonoidAutoForget {X : Type} [Monoid X] [StarMul X] (g : StarMonoidAutoMap X) : StarMonoidSelfMap X := StarMonoidHom.ofClass g
noncomputable abbrev StarMonoidAutoInv {X : Type} [Monoid X] [StarMul X] (g : StarMonoidAutoMap X) : StarMonoidAutoMap X := StarMulEquiv.symm g
noncomputable abbrev StarMonoidSquare {X : Type} [Monoid X] [StarMul X] (f : StarMonoidSelfMap X) : StarMonoidSelfMap X := StarMonoidHom.comp f f
noncomputable abbrev StarMonoidInvEnd {X : Type} [Monoid X] [StarMul X] (f : StarMonoidAutoMap X) : StarMonoidSelfMap X := StarMonoidHom.ofClass f.symm
/-- Choice of ordered semiring isomorphism. -/
noncomputable abbrev OrderedSemiringEquivalence (X Y : Type) [Semiring X] [PartialOrder X] [Semiring Y] [PartialOrder Y] : Type :=
  OrderRingIso X Y
noncomputable abbrev OrderedSemiringMorphism {Y X : Type} [Semiring X] [PartialOrder X] [Semiring Y] [PartialOrder Y] (g : OrderedSemiringEquivalence X Y) : X → Y := OrderRingHomClass.toOrderRingHom g
noncomputable abbrev OrderedSemiringAdd {Y X : Type} [Semiring X] [PartialOrder X] [Semiring Y] [PartialOrder Y] (g : OrderedSemiringEquivalence X Y) : X → Y := OrderAddMonoidHom.toOrderHom (OrderMonoidHomClass.toOrderAddMonoidHom g)
noncomputable abbrev OrderedSemiringMul {Y X : Type} [Semiring X] [PartialOrder X] [Semiring Y] [PartialOrder Y] (g : OrderedSemiringEquivalence X Y) : X → Y := OrderMonoidHom.toOrderHom (OrderMonoidHomClass.toOrderMonoidHom g)
noncomputable abbrev OrderedSemiringZero {Y X : Type} [Semiring X] [PartialOrder X] [Semiring Y] [PartialOrder Y] (g : OrderedSemiringEquivalence X Y) : X → Y := OrderMonoidWithZeroHomClass.toOrderMonoidWithZeroHom g
noncomputable abbrev OrderedSemiringForget {Y X : Type} [Semiring X] [PartialOrder X] [Semiring Y] [PartialOrder Y] (g : OrderedSemiringEquivalence X Y) : X → Y := OrderMonoidWithZeroHom.toOrderMonoidHom (OrderMonoidWithZeroHomClass.toOrderMonoidWithZeroHom g)
noncomputable abbrev OrderedSemiringId {Y X : Type} [Semiring X] [PartialOrder X] [Semiring Y] [PartialOrder Y] (g : OrderedSemiringEquivalence X Y) : X → Y := OrderMonoidWithZeroHom.comp (OrderMonoidWithZeroHomClass.toOrderMonoidWithZeroHom g) (OrderMonoidWithZeroHom.id X)
/-- Marked multiplicative localization transport. -/
noncomputable abbrev MulLocalizationTransport (X Y : Type) [CommMonoid X] [CommMonoid Y] : Type :=
  Σ (S : Submonoid X) (h : MulEquiv X X), Submonoid.LocalizationMap (S.map h.toMonoidHom) Y × Localization S
noncomputable abbrev MulLocalizationTransportDirect {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationTransport X Y) : Y := let h := x.2.1; let k := x.2.2.1; let z := x.2.2.2; (Localization.monoidOf x.1).mulEquivOfMulEquiv k (j := h) rfl z
noncomputable abbrev MulLocalizationTransportQuot {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationTransport X Y) : Y := let h := x.2.1; let k := x.2.2.1; let z := x.2.2.2; Localization.mulEquivOfQuotient (Submonoid.LocalizationMap.ofMulEquivOfDom k (k := h) (T := x.1) rfl) z
noncomputable abbrev MulLocalizationTransportMap {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationTransport X Y) : Y := let h := x.2.1; let k := x.2.2.1; let z := x.2.2.2; Submonoid.LocalizationMap.mulEquivOfLocalizations (Localization.monoidOf x.1) (Submonoid.LocalizationMap.ofMulEquivOfDom k (k := h) (T := x.1) rfl) z
/-- Marked additive localization transport. -/
noncomputable abbrev AddLocalizationTransport (X Y : Type) [AddCommMonoid X] [AddCommMonoid Y] : Type :=
  Σ (S : AddSubmonoid X) (h : AddEquiv X X), AddSubmonoid.LocalizationMap (S.map h.toAddMonoidHom) Y × AddLocalization S
noncomputable abbrev AddLocalizationTransportDirect {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationTransport X Y) : Y := let h := x.2.1; let k := x.2.2.1; let z := x.2.2.2; (AddLocalization.addMonoidOf x.1).addEquivOfAddEquiv k (j := h) rfl z
noncomputable abbrev AddLocalizationTransportQuot {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationTransport X Y) : Y := let h := x.2.1; let k := x.2.2.1; let z := x.2.2.2; AddLocalization.addEquivOfQuotient (AddSubmonoid.LocalizationMap.ofAddEquivOfDom k (k := h) (T := x.1) rfl) z
noncomputable abbrev AddLocalizationTransportMap {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationTransport X Y) : Y := let h := x.2.1; let k := x.2.2.1; let z := x.2.2.2; AddSubmonoid.LocalizationMap.addEquivOfLocalizations (AddLocalization.addMonoidOf x.1) (AddSubmonoid.LocalizationMap.ofAddEquivOfDom k (k := h) (T := x.1) rfl) z
/-- Multiplicative localization at a product. -/
noncomputable abbrev MulLocalizationFactors (X Y : Type) [CommMonoid X] [CommMonoid Y] : Type :=
  Σ (x y : X), Submonoid.LocalizationMap.AwayMap (x * y) Y
noncomputable abbrev MulLocalizationFactorsInverse {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; let t := a * b; Submonoid.LocalizationMap.AwayMap.invSelf t g
noncomputable abbrev MulLocalizationFactorsTransport {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; let t := a * b; Localization.Away.mulEquivOfQuotient t g (Localization.Away.invSelf t)
noncomputable abbrev MulLocalizationFactorsSecond {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationFactors X Y) : Y := let b := x.2.1; let g := x.2.2; g b
noncomputable abbrev MulLocalizationFactorsSuccessive {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; Submonoid.LocalizationMap.awayToAwayRight a (Localization.Away.monoidOf a) b g ((Localization.Away.monoidOf a) b)
noncomputable abbrev MulLocalizationFactorsLift {Y X : Type} [CommMonoid X] [CommMonoid Y] (x : MulLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; let t := a * b; Submonoid.LocalizationMap.AwayMap.lift t (Localization.Away.monoidOf t) (g := g.toMonoidHom) (g.map_units ⟨t,Submonoid.mem_powers t⟩) (Localization.Away.monoidOf t b)
/-- Additive localization at a sum. -/
noncomputable abbrev AddLocalizationFactors (X Y : Type) [AddCommMonoid X] [AddCommMonoid Y] : Type :=
  Σ (x y : X), AddSubmonoid.LocalizationMap.AwayMap (x + y) Y
noncomputable abbrev AddLocalizationFactorsInverse {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; let t := a + b; AddSubmonoid.LocalizationMap.AwayMap.negSelf t g
noncomputable abbrev AddLocalizationFactorsTransport {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; let t := a + b; AddLocalization.Away.addEquivOfQuotient t g (AddLocalization.Away.negSelf t)
noncomputable abbrev AddLocalizationFactorsSecond {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationFactors X Y) : Y := let b := x.2.1; let g := x.2.2; g b
noncomputable abbrev AddLocalizationFactorsSuccessive {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; AddSubmonoid.LocalizationMap.awayToAwayRight a (AddLocalization.Away.addMonoidOf a) b g ((AddLocalization.Away.addMonoidOf a) b)
noncomputable abbrev AddLocalizationFactorsLift {Y X : Type} [AddCommMonoid X] [AddCommMonoid Y] (x : AddLocalizationFactors X Y) : Y := let a := x.1; let b := x.2.1; let g := x.2.2; let t := a + b; AddSubmonoid.LocalizationMap.AwayMap.lift t (AddLocalization.Away.addMonoidOf t) (g := g.toAddMonoidHom) (g.map_addUnits ⟨t,AddSubmonoid.mem_multiples t⟩) (AddLocalization.Away.addMonoidOf t b)
/-- Multiplicative monoid character. -/
noncomputable abbrev MulCompletionMorph (X Y : Type) [CommMonoid X] [CommGroup Y] : Type :=
  MonoidHom X Y
/-- Character of the multiplicative group completion. -/
noncomputable abbrev MulCompletionMorphLift (X Y : Type) [CommMonoid X] [CommGroup Y] : Type :=
  MonoidHom (Algebra.GrothendieckGroup X) Y
noncomputable abbrev MulCompletionMorphOf {X : Type} [CommMonoid X] (x : X) : Algebra.GrothendieckGroup X := Algebra.GrothendieckGroup.of x
noncomputable abbrev MulCompletionMorphExt {Y X : Type} [CommMonoid X] [CommGroup Y] (f : MulCompletionMorph X Y) : MulCompletionMorphLift X Y := Algebra.GrothendieckGroup.lift f
noncomputable abbrev MulCompletionMorphRes {Y X : Type} [CommMonoid X] [CommGroup Y] (f : MulCompletionMorphLift X Y) : MulCompletionMorph X Y := Algebra.GrothendieckGroup.lift.symm f
noncomputable abbrev MulCompletionMorphVal {Y X : Type} [CommMonoid X] [CommGroup Y] (f : MulCompletionMorph X Y) (x : X) : Y := f x
noncomputable abbrev MulCompletionMorphLiftVal {Y X : Type} [CommMonoid X] [CommGroup Y] (f : MulCompletionMorph X Y) (z : Algebra.GrothendieckGroup X) : Y := Algebra.GrothendieckGroup.lift f z
/-- Additive monoid character. -/
noncomputable abbrev AddCompletionMorph (X Y : Type) [AddCommMonoid X] [AddCommGroup Y] : Type :=
  AddMonoidHom X Y
/-- Character of the additive group completion. -/
noncomputable abbrev AddCompletionMorphLift (X Y : Type) [AddCommMonoid X] [AddCommGroup Y] : Type :=
  AddMonoidHom (Algebra.GrothendieckAddGroup X) Y
noncomputable abbrev AddCompletionMorphOf {X : Type} [AddCommMonoid X] (x : X) : Algebra.GrothendieckAddGroup X := Algebra.GrothendieckAddGroup.of x
noncomputable abbrev AddCompletionMorphExt {Y X : Type} [AddCommMonoid X] [AddCommGroup Y] (f : AddCompletionMorph X Y) : AddCompletionMorphLift X Y := Algebra.GrothendieckAddGroup.lift f
noncomputable abbrev AddCompletionMorphRes {Y X : Type} [AddCommMonoid X] [AddCommGroup Y] (f : AddCompletionMorphLift X Y) : AddCompletionMorph X Y := Algebra.GrothendieckAddGroup.lift.symm f
noncomputable abbrev AddCompletionMorphVal {Y X : Type} [AddCommMonoid X] [AddCommGroup Y] (f : AddCompletionMorph X Y) (x : X) : Y := f x
noncomputable abbrev AddCompletionMorphLiftVal {Y X : Type} [AddCommMonoid X] [AddCommGroup Y] (f : AddCompletionMorph X Y) (z : Algebra.GrothendieckAddGroup X) : Y := Algebra.GrothendieckAddGroup.lift f z
/-- Multiplicative fraction pairing. -/
noncomputable abbrev MulFractionEvaluation (X : Type) [CommMonoid X] : Type :=
  Σ S : Submonoid X, (X × S) × (X × S) × {f : X → S → X → S → X // ∀ {a c e g : X} {b d j k : S}, Localization.r S (a,b) (c,d) → Localization.r S (e,j) (g,k) → f a b e j = f c d g k}
noncomputable abbrev MulFractionEvaluationRaw {X : Type} [CommMonoid X] (x : MulFractionEvaluation X) : X := let u := x.2.1; let v := x.2.2.1; let f := x.2.2.2; f.val u.1 u.2 v.1 v.2
noncomputable abbrev MulFractionEvaluationPair {X : Type} [CommMonoid X] (x : MulFractionEvaluation X) : X := let u := x.2.1; let v := x.2.2.1; let f := x.2.2.2; Localization.liftOn₂ (Localization.mkHom u) (Localization.mkHom v) f.val (fun h k => f.property h k)
noncomputable abbrev MulFractionEvaluationLeft {X : Type} [CommMonoid X] (x : MulFractionEvaluation X) : X := let u := x.2.1; let v := x.2.2.1; let f := x.2.2.2; Localization.liftOn (Localization.mkHom u) (fun a b => f.val a b v.1 v.2) (fun h => f.property h ((Localization.r x.1).refl v))
/-- Additive fraction pairing. -/
noncomputable abbrev AddFractionEvaluation (X : Type) [AddCommMonoid X] : Type :=
  Σ S : AddSubmonoid X, (X × S) × (X × S) × {f : X → S → X → S → X // ∀ {a c e g : X} {b d j k : S}, AddLocalization.r S (a,b) (c,d) → AddLocalization.r S (e,j) (g,k) → f a b e j = f c d g k}
noncomputable abbrev AddFractionEvaluationRaw {X : Type} [AddCommMonoid X] (x : AddFractionEvaluation X) : X := let u := x.2.1; let v := x.2.2.1; let f := x.2.2.2; f.val u.1 u.2 v.1 v.2
noncomputable abbrev AddFractionEvaluationPair {X : Type} [AddCommMonoid X] (x : AddFractionEvaluation X) : X := let u := x.2.1; let v := x.2.2.1; let f := x.2.2.2; AddLocalization.liftOn₂ (AddLocalization.mkHom u) (AddLocalization.mkHom v) f.val (fun h k => f.property h k)
noncomputable abbrev AddFractionEvaluationLeft {X : Type} [AddCommMonoid X] (x : AddFractionEvaluation X) : X := let u := x.2.1; let v := x.2.2.1; let f := x.2.2.2; AddLocalization.liftOn (AddLocalization.mkHom u) (fun a b => f.val a b v.1 v.2) (fun h => f.property h ((AddLocalization.r x.1).refl v))
/-- Multiplicative congruence on the opposite monoid. -/
noncomputable abbrev MulOppositeRelation (X : Type) [Monoid X] : Type :=
  Con (MulOpposite X)
noncomputable abbrev MulCongOpposite {X : Type} [Monoid X] (r : ChosenMultiplicativeCongruence X) : MulOppositeRelation X := Con.op r
noncomputable abbrev MulCongOriginal {X : Type} [Monoid X] (r : MulOppositeRelation X) : ChosenMultiplicativeCongruence X := Con.unop r
noncomputable abbrev MulCongIso {X : Type} [Monoid X] (r : ChosenMultiplicativeCongruence X) : MulOppositeRelation X := Con.orderIsoOp r
/-- Additive congruence on the opposite monoid. -/
noncomputable abbrev AddOppositeRelation (X : Type) [AddMonoid X] : Type :=
  AddCon (AddOpposite X)
noncomputable abbrev AddCongOpposite {X : Type} [AddMonoid X] (r : ChosenAdditiveCongruence X) : AddOppositeRelation X := AddCon.op r
noncomputable abbrev AddCongOriginal {X : Type} [AddMonoid X] (r : AddOppositeRelation X) : ChosenAdditiveCongruence X := AddCon.unop r
noncomputable abbrev AddCongIso {X : Type} [AddMonoid X] (r : ChosenAdditiveCongruence X) : AddOppositeRelation X := AddCon.orderIsoOp r
/-- Multiplicative congruence chain. -/
noncomputable abbrev MulCongLayer (X : Type) [Monoid X] : Type :=
  Σ c : Con X, {r : Con X // c ≤ r}
/-- Multiplicative quotient congruence. -/
noncomputable abbrev MulCongLayerQuotient (X : Type) [Monoid X] : Type :=
  Σ c : Con X, Con c.Quotient
noncomputable abbrev MulCongLayerImage {X : Type} [Monoid X] (x : MulCongLayer X) : MulCongLayerQuotient X := ⟨x.1,Con.correspondence x.2⟩
noncomputable abbrev MulCongLayerGenerated {X : Type} [Monoid X] (x : MulCongLayer X) : MulCongLayerQuotient X := ⟨x.1,Con.mapGen (c := x.2.val) (Con.mkMulHom x.1)⟩
noncomputable abbrev MulCongLayerDirect {X : Type} [Monoid X] (x : MulCongLayer X) : MulCongLayerQuotient X := ⟨x.1,Con.mapOfSurjective (c := x.2.val) (Con.mkMulHom x.1) (by rw [Con.ker_mkMulHom_eq]; exact x.2.property) Quotient.mk_surjective⟩
/-- Additive congruence chain. -/
noncomputable abbrev AddCongLayer (X : Type) [AddMonoid X] : Type :=
  Σ c : AddCon X, {r : AddCon X // c ≤ r}
/-- Additive quotient congruence. -/
noncomputable abbrev AddCongLayerQuotient (X : Type) [AddMonoid X] : Type :=
  Σ c : AddCon X, AddCon c.Quotient
noncomputable abbrev AddCongLayerImage {X : Type} [AddMonoid X] (x : AddCongLayer X) : AddCongLayerQuotient X := ⟨x.1,AddCon.correspondence x.2⟩
noncomputable abbrev AddCongLayerGenerated {X : Type} [AddMonoid X] (x : AddCongLayer X) : AddCongLayerQuotient X := ⟨x.1,AddCon.mapGen (c := x.2.val) (AddCon.mkAddHom x.1)⟩
noncomputable abbrev AddCongLayerDirect {X : Type} [AddMonoid X] (x : AddCongLayer X) : AddCongLayerQuotient X := ⟨x.1,AddCon.mapOfSurjective (c := x.2.val) (AddCon.mkAddHom x.1) (by rw [AddCon.ker_mkAddHom_eq]; exact x.2.property) Quotient.mk_surjective⟩
/-- Marked multiplicative congruence pullback. -/
noncomputable abbrev MulMarkedPullback (X Y : Type) [Monoid X] [Monoid Y] : Type :=
  Con Y × MulEquiv X Y × X
noncomputable abbrev MulMarkedPullbackCong {Y X : Type} [Monoid X] [Monoid Y] (x : MulMarkedPullback X Y) : ConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,Con.congr (d := r) e rfl z⟩
noncomputable abbrev MulMarkedPullbackSurj {Y X : Type} [Monoid X] [Monoid Y] (x : MulMarkedPullback X Y) : ConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,Con.comapQuotientEquivOfSurj r e.toMonoidHom e.surjective z⟩
noncomputable abbrev MulMarkedPullbackRange {Y X : Type} [Monoid X] [Monoid Y] (x : MulMarkedPullback X Y) : ConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,(Con.comapQuotientEquiv (c := r) e.toMonoidHom z).val⟩
noncomputable abbrev MulMarkedPullbackKernel {Y X : Type} [Monoid X] [Monoid Y] (x : MulMarkedPullback X Y) : ConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,(Con.quotientKerEquivRange (r.mk'.comp e.toMonoidHom) z).val⟩
/-- Marked additive congruence pullback. -/
noncomputable abbrev AddMarkedPullback (X Y : Type) [AddMonoid X] [AddMonoid Y] : Type :=
  AddCon Y × AddEquiv X Y × X
noncomputable abbrev AddMarkedPullbackCong {Y X : Type} [AddMonoid X] [AddMonoid Y] (x : AddMarkedPullback X Y) : AddConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,AddCon.congr (d := r) e rfl z⟩
noncomputable abbrev AddMarkedPullbackSurj {Y X : Type} [AddMonoid X] [AddMonoid Y] (x : AddMarkedPullback X Y) : AddConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,AddCon.comapQuotientEquivOfSurj r e.toAddMonoidHom e.surjective z⟩
noncomputable abbrev AddMarkedPullbackRange {Y X : Type} [AddMonoid X] [AddMonoid Y] (x : AddMarkedPullback X Y) : AddConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,(AddCon.comapQuotientEquiv (c := r) e.toAddMonoidHom z).val⟩
noncomputable abbrev AddMarkedPullbackKernel {Y X : Type} [AddMonoid X] [AddMonoid Y] (x : AddMarkedPullback X Y) : AddConClassData Y := let r := x.1; let e := x.2.1; let z := x.2.2; ⟨r,(AddCon.quotientKerEquivRange (r.mk'.comp e.toAddMonoidHom) z).val⟩
/-- Marked multiplicative congruence pairing. -/
noncomputable abbrev MulCongPairAction (X : Type) [Monoid X] : Type :=
  Σ r : Con X, (X × X) × {f : X → X → X // ∀ a b c d, r a c → r b d → f a b = f c d}
noncomputable abbrev MulCongPairActionJoint {X : Type} [Monoid X] (x : MulCongPairAction X) : X := let r := x.1; let z := x.2.1; let f := x.2.2; Con.liftOn₂ (c := r) z.1 z.2 f.val f.property
noncomputable abbrev MulCongPairActionProduct {X : Type} [Monoid X] (x : MulCongPairAction X) : X := let r := x.1; let z := x.2.1; let f := x.2.2; Con.liftOn (c := Con.prod r r) z (fun p => f.val p.1 p.2) (fun u v h => f.property u.1 u.2 v.1 v.2 h.1 h.2)
noncomputable abbrev MulCongPairActionDouble {X : Type} [Monoid X] (x : MulCongPairAction X) : X := let r := x.1; let z := x.2.1; let f := x.2.2; Con.hrecOn₂ (cM := r) (cN := r) (φ := fun _ _ => X) z.1 z.2 f.val (fun a b e d h k => heq_of_eq (f.property a b e d h k))
/-- Marked additive congruence pairing. -/
noncomputable abbrev AddCongPairAction (X : Type) [AddMonoid X] : Type :=
  Σ r : AddCon X, (X × X) × {f : X → X → X // ∀ a b c d, r a c → r b d → f a b = f c d}
noncomputable abbrev AddCongPairActionJoint {X : Type} [AddMonoid X] (x : AddCongPairAction X) : X := let r := x.1; let z := x.2.1; let f := x.2.2; AddCon.liftOn₂ (c := r) z.1 z.2 f.val f.property
noncomputable abbrev AddCongPairActionProduct {X : Type} [AddMonoid X] (x : AddCongPairAction X) : X := let r := x.1; let z := x.2.1; let f := x.2.2; AddCon.liftOn (c := AddCon.prod r r) z (fun p => f.val p.1 p.2) (fun u v h => f.property u.1 u.2 v.1 v.2 h.1 h.2)
noncomputable abbrev AddCongPairActionDouble {X : Type} [AddMonoid X] (x : AddCongPairAction X) : X := let r := x.1; let z := x.2.1; let f := x.2.2; AddCon.hrecOn₂ (cM := r) (cN := r) (φ := fun _ _ => X) z.1 z.2 f.val (fun a b e d h k => heq_of_eq (f.property a b e d h k))
/-- Marked extension automorphism. -/
noncomputable abbrev MulExtensionOrbit (N G : Type) [Group N] [Group G] : Type 1 :=
  Σ s : GroupSequenceData N G, s.2.Equiv s.2 × s.2.Splitting
noncomputable abbrev MulExtensionOrbitOf {G N : Type} [Group N] [Group G] (d : GroupSequenceData N G) (x : MulExtensionOrbit N G) : Prop := x.1 = d
noncomputable abbrev MulExtensionOrbitSection {G N : Type} [Group N] [Group G] (x : MulExtensionOrbit N G) : GroupRightSection N G := let e := x.2.1; let z := GroupExtension.Splitting.toSection x.2.2; ⟨x.1,GroupExtension.Section.equivComp z e⟩
noncomputable abbrev MulExtensionOrbitUnit {G N : Type} [Group N] [Group G] (x : MulExtensionOrbit N G) : GroupRightSection N G := let e := x.2.1; let z := GroupExtension.Splitting.toSection x.2.2; ⟨x.1,GroupExtension.Section.equivComp z (GroupExtension.Equiv.trans (GroupExtension.Equiv.refl x.1.2) e)⟩
noncomputable abbrev MulExtensionOrbitSquare {G N : Type} [Group N] [Group G] (x : MulExtensionOrbit N G) : GroupRightSection N G := let e := x.2.1; let z := GroupExtension.Splitting.toSection x.2.2; ⟨x.1,GroupExtension.Section.equivComp z (GroupExtension.Equiv.trans e e)⟩
noncomputable abbrev MulExtensionOrbitTwice {G N : Type} [Group N] [Group G] (x : MulExtensionOrbit N G) : GroupRightSection N G := let e := x.2.1; let z := GroupExtension.Splitting.toSection x.2.2; ⟨x.1,GroupExtension.Section.equivComp (GroupExtension.Section.equivComp z e) e⟩
/-- Marked extension automorphism. -/
noncomputable abbrev AddExtensionOrbit (N G : Type) [AddGroup N] [AddGroup G] : Type 1 :=
  Σ s : AddGroupSequenceData N G, s.2.Equiv s.2 × s.2.Splitting
noncomputable abbrev AddExtensionOrbitOf {G N : Type} [AddGroup N] [AddGroup G] (d : AddGroupSequenceData N G) (x : AddExtensionOrbit N G) : Prop := x.1 = d
noncomputable abbrev AddExtensionOrbitSection {G N : Type} [AddGroup N] [AddGroup G] (x : AddExtensionOrbit N G) : AddGroupRightSection N G := let e := x.2.1; let z := AddGroupExtension.Splitting.toSection x.2.2; ⟨x.1,AddGroupExtension.Section.equivComp z e⟩
noncomputable abbrev AddExtensionOrbitUnit {G N : Type} [AddGroup N] [AddGroup G] (x : AddExtensionOrbit N G) : AddGroupRightSection N G := let e := x.2.1; let z := AddGroupExtension.Splitting.toSection x.2.2; ⟨x.1,AddGroupExtension.Section.equivComp z (AddGroupExtension.Equiv.trans (AddGroupExtension.Equiv.refl x.1.2) e)⟩
noncomputable abbrev AddExtensionOrbitSquare {G N : Type} [AddGroup N] [AddGroup G] (x : AddExtensionOrbit N G) : AddGroupRightSection N G := let e := x.2.1; let z := AddGroupExtension.Splitting.toSection x.2.2; ⟨x.1,AddGroupExtension.Section.equivComp z (AddGroupExtension.Equiv.trans e e)⟩
noncomputable abbrev AddExtensionOrbitTwice {G N : Type} [AddGroup N] [AddGroup G] (x : AddExtensionOrbit N G) : AddGroupRightSection N G := let e := x.2.1; let z := AddGroupExtension.Splitting.toSection x.2.2; ⟨x.1,AddGroupExtension.Section.equivComp (AddGroupExtension.Section.equivComp z e) e⟩
noncomputable abbrev MulSequenceQuotKer {G N : Type} [Group N] [Group G] (x : GroupMiddleData N G) : G := GroupExtension.quotientKerRightHomEquivRight x.1.2 x.2
noncomputable abbrev MulSequenceQuotRange {G N : Type} [Group N] [Group G] (x : GroupMiddleData N G) : G := GroupExtension.quotientRangeInlEquivRight x.1.2 x.2
noncomputable abbrev MulSequenceQuotOrbit {G N : Type} [Group N] [Group G] (x : GroupSplittingData N G) : Set (GroupSplittingData N G) := {y | ∃ z : x.1.2.Splitting, y = ⟨x.1,z⟩ ∧ GroupExtension.IsConj x.1.2 z x.2}
noncomputable abbrev AddSequenceQuotKer {G N : Type} [AddGroup N] [AddGroup G] (x : AddGroupMiddleData N G) : G := AddGroupExtension.quotientKerRightHomEquivRight x.1.2 x.2
noncomputable abbrev AddSequenceQuotRange {G N : Type} [AddGroup N] [AddGroup G] (x : AddGroupMiddleData N G) : G := AddGroupExtension.quotientRangeInlEquivRight x.1.2 x.2
noncomputable abbrev AddSequenceQuotOrbit {G N : Type} [AddGroup N] [AddGroup G] (x : AddGroupSplittingData N G) : Set (AddGroupSplittingData N G) := {y | ∃ z : x.1.2.Splitting, y = ⟨x.1,z⟩ ∧ AddGroupExtension.IsAddConj x.1.2 z x.2}
/-- a congruence on a ring -/
abbrev JBRingConOpposite : Type _ := Σ R : CommRingCat.{0}, RingCon R
noncomputable abbrev JBRingConOppositeProperty (x : JBRingConOpposite) : Prop := by
  rcases x with ⟨R,c⟩
  exact c.op.unop = c
/-- two congruences on a ring -/
abbrev JBRingConOppositeOrder : Type _ := Σ R : CommRingCat.{0}, RingCon R × RingCon R
noncomputable abbrev JBRingConOppositeOrderProperty (x : JBRingConOppositeOrder) : Prop := by
  rcases x with ⟨R,c,d⟩
  exact RingCon.opOrderIso c ≤ RingCon.opOrderIso d ↔ c ≤ d
/-- a congruence above a given congruence -/
abbrev JBRingConOrder : Type _ := Σ R : CommRingCat.{0}, Σ c : RingCon R, Set.Ici c
noncomputable abbrev JBRingConOrderProperty (x : JBRingConOrder) : Prop := by
  rcases x with ⟨R,c,d⟩
  exact let E := RingCon.correspondence (c := c); E.symm (E d) = d
/-- an element of the kernel congruence quotient of a ring homomorphism -/
abbrev JBRingKernelRange : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, (RingCon.ker f).Quotient
noncomputable abbrev JBRingKernelRangeProperty (x : JBRingKernelRange) : Prop := by
  rcases x with ⟨R,S,f,x⟩
  exact let E := RingCon.quotientKerEquivRange f; E.symm (E x) = x
/-- an element of the kernel congruence quotient of a ring homomorphism -/
abbrev JBRingKernelRangeS : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, (RingCon.ker f).Quotient
noncomputable abbrev JBRingKernelRangeSProperty (x : JBRingKernelRangeS) : Prop := by
  rcases x with ⟨R,S,f,x⟩
  exact let E := RingCon.quotientKerEquivRangeS f; E.symm (E x) = x
/-- a surjective ring map and an element of its target -/
abbrev JBRingKernelSurjective : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, PLift (Function.Surjective f) × S
noncomputable abbrev JBRingKernelSurjectiveProperty (x : JBRingKernelSurjective) : Prop := by
  rcases x with ⟨R,S,f,h,y⟩
  exact let E := RingCon.quotientKerEquivOfSurjective f h.down; E (E.symm y) = y
/-- an element of a quotient by a pulled back ring congruence -/
abbrev JBRingComapRange : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, Σ c : RingCon S, (c.comap f).Quotient
noncomputable abbrev JBRingComapRangeProperty (x : JBRingComapRange) : Prop := by
  rcases x with ⟨R,S,f,c,x⟩
  exact let E := c.comapQuotientEquivRange f rfl; E.symm (E x) = x
/-- an element of a quotient by a pulled back ring congruence -/
abbrev JBRingComapRangeS : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, Σ c : RingCon S, (c.comap f).Quotient
noncomputable abbrev JBRingComapRangeSProperty (x : JBRingComapRangeS) : Prop := by
  rcases x with ⟨R,S,f,c,x⟩
  exact let E := c.comapQuotientEquivRangeS f rfl; E.symm (E x) = x
/-- a surjective ring map and an element of a target quotient -/
abbrev JBRingComapSurjective : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, Σ c : RingCon S, PLift (Function.Surjective f) × c.Quotient
noncomputable abbrev JBRingComapSurjectiveProperty (x : JBRingComapSurjective) : Prop := by
  rcases x with ⟨R,S,f,c,h,y⟩
  exact let E := c.comapQuotientEquivOfSurj f h.down rfl; E (E.symm y) = y
/-- nested congruences with a marked element of the coarser quotient -/
abbrev JBRingNestedQuotient : Type _ := Σ R : CommRingCat.{0}, Σ c : RingCon R, Σ d : RingCon R, PLift (c ≤ d) × d.Quotient
noncomputable abbrev JBRingNestedQuotientProperty (x : JBRingNestedQuotient) : Prop := by
  rcases x with ⟨R,c,d,h,x⟩
  exact let E := RingCon.quotientQuotientEquivQuotient c d h.down; E (E.symm x) = x
/-- a ring map with a chosen right inverse and an element of its target -/
abbrev JBRingSplitQuotient : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, Σ g : S → R, PLift (Function.RightInverse g f) × S
noncomputable abbrev JBRingSplitQuotientProperty (x : JBRingSplitQuotient) : Prop := by
  rcases x with ⟨R,S,f,g,h,y⟩
  exact let E := RingCon.quotientKerEquivOfRightInverse f g h.down; E (E.symm y) = y
/-- a ring equivalence and a quotient element of the target -/
abbrev JBRingCongruenceIso : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, (R ≃+* S) × Σ d : RingCon S, d.Quotient
noncomputable abbrev JBRingCongruenceIsoProperty (x : JBRingCongruenceIso) : Prop := by
  rcases x with ⟨R,S,f,d,y⟩
  exact let E := RingCon.congr (d := d) f rfl; E (E.symm y) = y
/-- a surjective ring map and a congruence containing its kernel -/
abbrev JBRingConImage : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ f : R →+* S, Σ c : RingCon R, PLift (RingCon.ker f ≤ c) × PLift (Function.Surjective f)
noncomputable abbrev JBRingConImageProperty (x : JBRingConImage) : Prop := by
  rcases x with ⟨R,S,f,c,h,k⟩
  exact ⇑(RingCon.mapGen (c := c) f) = Relation.Map c f f
/-- a congruence on a ring -/
abbrev JBRingConInsertion : Type _ := Σ R : CommRingCat.{0}, RingCon R
noncomputable abbrev JBRingConInsertionProperty (x : JBRingConInsertion) : Prop := by
  rcases x with ⟨R,c⟩
  exact (RingCon.gi R).choice (⇑c) (le_of_eq (congrArg (fun d : RingCon R => ⇑d) ((RingCon.gi R).l_u_eq c))) = c
/-- a congruence and two ring elements -/
abbrev JBRingConScalar : Type _ := Σ R : CommRingCat.{0}, RingCon R × R × R
noncomputable abbrev JBRingConScalarProperty (x : JBRingConScalar) : Prop := by
  rcases x with ⟨R,c,r,x⟩
  exact c.smulAux (fun a x y h => c.mul (c.refl a) h) r (c.mk' x) = c.mk' (r * x)
/-- an algebra homomorphism constant on a congruence and a source element -/
abbrev JBAlgConLift : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Algebra R A, Σ b : Algebra R B, letI := a; letI := b; Σ f : A →ₐ[R] B, Σ c : RingCon A, PLift (c ≤ RingCon.ker f.toRingHom) × A
noncomputable abbrev JBAlgConLiftProperty (x : JBAlgConLift) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,c,h,x⟩
  exact letI := a; letI := b; c.liftₐ f h.down (c.mkₐ R x) = f x
/-- an algebra map and a source element -/
abbrev JBAlgConKerLift : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Algebra R A, Σ b : Algebra R B, letI := a; letI := b; (A →ₐ[R] B) × A
noncomputable abbrev JBAlgConKerLiftProperty (x : JBAlgConKerLift) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; RingCon.kerLiftₐ f ((RingCon.ker f.toRingHom).mkₐ R x) = f x
/-- an algebra map factoring through a congruence with a marked element -/
abbrev JBAlgConUniversal : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Algebra R A, Σ b : Algebra R B, letI := a; letI := b; Σ f : A →ₐ[R] B, Σ c : RingCon A, PLift (c ≤ RingCon.ker f.toRingHom) × A
noncomputable abbrev JBAlgConUniversalProperty (x : JBAlgConUniversal) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,c,h,x⟩
  exact letI := a; letI := b; let E := c.liftₐEquiv (R := R) (P := B); (E.symm (E ⟨f,h.down⟩)).val x = f x
/-- an element of the kernel congruence quotient of an algebra homomorphism -/
abbrev JBAlgConImage : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Algebra R A, Σ b : Algebra R B, letI := a; letI := b; Σ f : A →ₐ[R] B, (RingCon.ker f.toRingHom).Quotient
noncomputable abbrev JBAlgConImageProperty (x : JBAlgConImage) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; let E := RingCon.quotientKerEquivRangeₐ f; E.symm (E x) = x
/-- an element of a quotient by a congruence pulled back along an algebra homomorphism -/
abbrev JBAlgConComap : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Algebra R A, Σ b : Algebra R B, letI := a; letI := b; Σ f : A →ₐ[R] B, Σ c : RingCon B, (c.comap f).Quotient
noncomputable abbrev JBAlgConComapProperty (x : JBAlgConComap) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,c,x⟩
  exact letI := a; letI := b; let E := c.comapQuotientEquivRangeₐ f rfl; E.symm (E x) = x
/-- an algebra equivalence and a quotient element of the target -/
abbrev JBAlgConTransport : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Algebra R A, Σ b : Algebra R B, letI := a; letI := b; (A ≃ₐ[R] B) × Σ c : RingCon B, c.Quotient
noncomputable abbrev JBAlgConTransportProperty (x : JBAlgConTransport) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,c,x⟩
  exact letI := a; letI := b; let E := RingCon.congrₐ R (d := c) f rfl; E (E.symm x) = x
/-- nested algebra congruences and a source representative -/
abbrev JBAlgConFactor : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Algebra R A × Σ c : RingCon A, Σ d : RingCon A, PLift (c ≤ d) × A
noncomputable abbrev JBAlgConFactorProperty (x : JBAlgConFactor) : Prop := by
  rcases x with ⟨R,A,a,c,d,h,x⟩
  exact letI := a; RingCon.factorₐ R h.down (c.mkₐ R x) = d.mkₐ R x
/-- nested algebra congruences and an element of the coarser quotient -/
abbrev JBAlgConIterated : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Algebra R A × Σ c : RingCon A, Σ d : RingCon A, PLift (c ≤ d) × d.Quotient
noncomputable abbrev JBAlgConIteratedProperty (x : JBAlgConIterated) : Prop := by
  rcases x with ⟨R,A,a,c,d,h,x⟩
  exact letI := a; let E := RingCon.quotientQuotientEquivQuotientₐ R h.down; E (E.symm x) = x
/-- nested valuation rings and a field element -/
abbrev JBValuationCoarsening : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, Σ S : ValuationSubring K, PLift (R ≤ S) × K
noncomputable abbrev JBValuationCoarseningProperty (x : JBValuationCoarsening) : Prop := by
  rcases x with ⟨K,k,R,S,h,x⟩
  exact letI := k; R.mapOfLE S h.down (R.valuation x) = S.valuation x
/-- nested valuation rings and an element of the smaller ring -/
abbrev JBValuationInclusion : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, Σ S : ValuationSubring K, PLift (R ≤ S) × R
noncomputable abbrev JBValuationInclusionProperty (x : JBValuationInclusion) : Prop := by
  rcases x with ⟨K,k,R,S,h,x⟩
  exact letI := k; S.subtype (R.inclusion S h.down x) = R.subtype x
/-- nested valuation subrings of a field -/
abbrev JBValuationPrime : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, Σ S : ValuationSubring K, PLift (R ≤ S)
noncomputable abbrev JBValuationPrimeProperty (x : JBValuationPrime) : Prop := by
  rcases x with ⟨K,k,R,S,h⟩
  exact letI := k; R.ofPrime (R.idealOfLE S h.down) = S
/-- a unit of a valuation ring as an ambient field unit -/
abbrev JBValuationUnit0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, R.unitGroup
noncomputable abbrev JBValuationUnit0Property (x : JBValuationUnit0) : Prop := by
  rcases x with ⟨K,k,R,x⟩
  exact letI := k; R.unitGroupMulEquiv.symm (R.unitGroupMulEquiv x) = x
/-- a principal unit in a valuation ring -/
abbrev JBValuationUnit1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, R.principalUnitGroup
noncomputable abbrev JBValuationUnit1Property (x : JBValuationUnit1) : Prop := by
  rcases x with ⟨K,k,R,x⟩
  exact letI := k; R.principalUnitGroupEquiv.symm (R.principalUnitGroupEquiv x) = x
/-- a unit of the residue field of a valuation ring -/
abbrev JBValuationUnitsResidue : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, (IsLocalRing.ResidueField R)ˣ
noncomputable abbrev JBValuationUnitsResidueProperty (x : JBValuationUnitsResidue) : Prop := by
  rcases x with ⟨K,k,R,x⟩
  exact letI := k; let E := R.unitsModPrincipalUnitsEquivResidueFieldUnits; E (E.symm x) = x
/-- two units of a valuation ring -/
abbrev JBValuationReductionUnit : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, R.unitGroup × R.unitGroup
noncomputable abbrev JBValuationReductionUnitProperty (x : JBValuationReductionUnit) : Prop := by
  rcases x with ⟨K,k,R,x,y⟩
  exact letI := k; R.unitGroupToResidueFieldUnits (x * y) = R.unitGroupToResidueFieldUnits x * R.unitGroupToResidueFieldUnits y
/-- two valuation subrings of the same field -/
abbrev JBValuationOrder0 : Type _ := Σ K : Type, Σ k : Field K, letI := k; ValuationSubring K × ValuationSubring K
noncomputable abbrev JBValuationOrder0Property (x : JBValuationOrder0) : Prop := by
  rcases x with ⟨K,k,R,S⟩
  exact letI := k; ValuationSubring.unitGroupOrderEmbedding R ≤ ValuationSubring.unitGroupOrderEmbedding S ↔ R ≤ S
/-- two valuation subrings of the same field -/
abbrev JBValuationOrder1 : Type _ := Σ K : Type, Σ k : Field K, letI := k; ValuationSubring K × ValuationSubring K
noncomputable abbrev JBValuationOrder1Property (x : JBValuationOrder1) : Prop := by
  rcases x with ⟨K,k,R,S⟩
  exact letI := k; ValuationSubring.nonunitsOrderEmbedding R ≤ ValuationSubring.nonunitsOrderEmbedding S ↔ R ≤ S
/-- two valuation subrings of the same field -/
abbrev JBValuationOrder2 : Type _ := Σ K : Type, Σ k : Field K, letI := k; ValuationSubring K × ValuationSubring K
noncomputable abbrev JBValuationOrder2Property (x : JBValuationOrder2) : Prop := by
  rcases x with ⟨K,k,R,S⟩
  exact letI := k; ValuationSubring.principalUnitGroupOrderEmbedding R ≤ ValuationSubring.principalUnitGroupOrderEmbedding S ↔ R ≤ S
/-- a prime ideal of a valuation ring -/
abbrev JBValuationPrimeSpectrum : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, PrimeSpectrum R
noncomputable abbrev JBValuationPrimeSpectrumProperty (x : JBValuationPrimeSpectrum) : Prop := by
  rcases x with ⟨K,k,R,p⟩
  exact letI := k; R.primeSpectrumEquiv.symm (R.primeSpectrumEquiv p) = p
/-- an overring of a valuation ring inside the field -/
abbrev JBValuationPrimeOrder : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, {S : ValuationSubring K // R ≤ S}
noncomputable abbrev JBValuationPrimeOrderProperty (x : JBValuationPrimeOrder) : Prop := by
  rcases x with ⟨K,k,R,S⟩
  exact letI := k; R.primeSpectrumOrderEquiv (R.primeSpectrumOrderEquiv.symm S) = S
/-- a subring containing each field element or its inverse -/
abbrev JBValuationOfSubring : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : Subring K, PLift (∀ x : K, x ∈ R ∨ x⁻¹ ∈ R)
noncomputable abbrev JBValuationOfSubringProperty (x : JBValuationOfSubring) : Prop := by
  rcases x with ⟨K,k,R,h⟩
  exact letI := k; (ValuationSubring.ofSubring R h.down).toSubring = R
/-- a subring containing a valuation ring of the field -/
abbrev JBValuationOfLE : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ R : ValuationSubring K, Σ S : Subring K, PLift (R.toSubring ≤ S)
noncomputable abbrev JBValuationOfLEProperty (x : JBValuationOfLE) : Prop := by
  rcases x with ⟨K,k,R,S,h⟩
  exact letI := k; (R.ofLE S h.down).toSubring = S
/-- a valuation subring of a field -/
abbrev JBValuationAsLocal : Type _ := Σ K : Type, Σ k : Field K, letI := k; ValuationSubring K
noncomputable abbrev JBValuationAsLocalProperty (x : JBValuationAsLocal) : Prop := by
  rcases x with ⟨K,k,R⟩
  exact letI := k; IsMax R.toLocalSubring
/-- a field map, a target valuation ring and a source element -/
abbrev JBValuationPreimage : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; (K →+* L) × ValuationSubring L × K
noncomputable abbrev JBValuationPreimageProperty (x : JBValuationPreimage) : Prop := by
  rcases x with ⟨K,k,L,l,f,R,x⟩
  exact letI := k; letI := l; x ∈ R.comap f ↔ f x ∈ R
/-- a valuation subring in a field extension, a stabilizing automorphism and a ring element -/
abbrev JBValuationStabilizer : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ a : Algebra K L, letI := a; Σ R : ValuationSubring L, R.decompositionSubgroup K × R
noncomputable abbrev JBValuationStabilizerProperty (x : JBValuationStabilizer) : Prop := by
  rcases x with ⟨K,k,L,l,a,R,g,x⟩
  exact letI := k; letI := l; letI := a; g • x.val ∈ R.subMulAction K
/-- a member of the inertia subgroup and a residue field element -/
abbrev JBValuationInertia : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ a : Algebra K L, letI := a; Σ R : ValuationSubring L, R.inertiaSubgroup K × IsLocalRing.ResidueField R
noncomputable abbrev JBValuationInertiaProperty (x : JBValuationInertia) : Prop := by
  rcases x with ⟨K,k,L,l,a,R,g,x⟩
  exact letI := k; letI := l; letI := a; g.val • x = x
/-- an additive valuation with a marked ring element -/
abbrev JBAdditiveValuationSupport : Type _ := Σ R : CommRingCat.{0}, Σ G : Type, Σ g : LinearOrderedAddCommMonoidWithTop G, letI := g; AddValuation R G × R
noncomputable abbrev JBAdditiveValuationSupportProperty (x : JBAdditiveValuationSupport) : Prop := by
  rcases x with ⟨R,G,g,v,x⟩
  exact letI := g; x ∈ v.supp ↔ v x = ⊤
/-- an additive valuation and an ideal contained in its support -/
abbrev JBAdditiveValuationQuotient : Type _ := Σ R : CommRingCat.{0}, Σ G : Type, Σ g : LinearOrderedAddCommMonoidWithTop G, letI := g; Σ v : AddValuation R G, Σ I : Ideal R, PLift (I ≤ v.supp)
noncomputable abbrev JBAdditiveValuationQuotientProperty (x : JBAdditiveValuationQuotient) : Prop := by
  rcases x with ⟨R,G,g,v,I,h⟩
  exact letI := g; (v.onQuot h.down).comap (Ideal.Quotient.mk I) = v
/-- a representative of a class modulo an ideal in the valuation support -/
abbrev JBAdditiveQuotientValue : Type _ := Σ R : CommRingCat.{0}, Σ G : Type, Σ g : LinearOrderedAddCommMonoidWithTop G, letI := g; Σ v : AddValuation R G, Σ I : Ideal R, PLift (I ≤ v.supp) × R
noncomputable abbrev JBAdditiveQuotientValueProperty (x : JBAdditiveQuotientValue) : Prop := by
  rcases x with ⟨R,G,g,v,I,h,x⟩
  exact letI := g; v.onQuotVal h.down (Ideal.Quotient.mk I x) = v x
/-- a monotone additive map preserving the top value, a valuation and an argument -/
abbrev JBAdditiveChangeValues : Type _ := Σ R : CommRingCat.{0}, Σ G : Type, Σ g : LinearOrderedAddCommMonoidWithTop G, letI := g; Σ H : Type, Σ j : LinearOrderedAddCommMonoidWithTop H, letI := j; Σ f : G →+ H, PLift (f ⊤ = ⊤) × PLift (Monotone f) × AddValuation R G × R
noncomputable abbrev JBAdditiveChangeValuesProperty (x : JBAdditiveChangeValues) : Prop := by
  rcases x with ⟨R,G,g,H,j,f,h,k,v,x⟩
  exact letI := g; letI := j; v.map f h.down k.down x = f (v x)
/-- a function satisfying the additive valuation axioms with a chosen argument -/
abbrev JBAdditiveConstruction : Type _ := Σ R : CommRingCat.{0}, Σ G : Type, Σ g : LinearOrderedAddCommMonoidWithTop G, letI := g; Σ f : R → G, PLift (f 0 = ⊤) × PLift (f 1 = 0) × PLift (∀ x y, min (f x) (f y) ≤ f (x + y)) × PLift (∀ x y, f (x * y) = f x + f y) × R
noncomputable abbrev JBAdditiveConstructionProperty (x : JBAdditiveConstruction) : Prop := by
  rcases x with ⟨R,G,g,f,h,k,l,m,x⟩
  exact letI := g; AddValuation.of f h.down k.down l.down m.down x = f x
/-- a compatible valuation and a ring element -/
abbrev JBValueGroupImage : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ v : ValuativeRel R, letI := v; Σ Γ : Type, Σ l : LinearOrderedCommGroupWithZero Γ, letI := l; Σ w : Valuation R Γ, PLift w.Compatible × R
noncomputable abbrev JBValueGroupImageProperty (x : JBValueGroupImage) : Prop := by
  rcases x with ⟨R,r,v,Γ,l,w,h,a⟩
  exact letI := r; letI := v; letI := l; letI := h.down; ValuativeRel.ValueGroupWithZero.embed w (ValuativeRel.valuation R a) = MonoidWithZeroHom.ValueGroup₀.restrict₀ (.ofClass w) a
/-- a compatible valuation and a ring element -/
abbrev JBValueIsoImage : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ v : ValuativeRel R, letI := v; Σ Γ : Type, Σ l : LinearOrderedCommGroupWithZero Γ, letI := l; Σ w : Valuation R Γ, PLift w.Compatible × R
noncomputable abbrev JBValueIsoImageProperty (x : JBValueIsoImage) : Prop := by
  rcases x with ⟨R,r,v,Γ,l,w,h,a⟩
  exact letI := r; letI := v; letI := l; letI := h.down; ValuativeRel.ValueGroupWithZero.orderMonoidIso w (ValuativeRel.valuation R a) = MonoidWithZeroHom.ValueGroup₀.restrict₀ (.ofClass w) a
/-- a ring with a discrete valuative relation -/
abbrev JBDiscreteRelUniformizer : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ v : ValuativeRel R, letI := v; PLift (ValuativeRel.IsDiscrete R)
noncomputable abbrev JBDiscreteRelUniformizerProperty (x : JBDiscreteRelUniformizer) : Prop := by
  rcases x with ⟨R,r,v,h⟩
  exact letI := r; letI := v; letI := h.down; ValuativeRel.uniformizer R < 1
/-- a map out of a value group and a representative -/
abbrev JBValueUnaryLift : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ v : ValuativeRel R, letI := v; Σ A : Type, (ValuativeRel.ValueGroupWithZero R → A) × R × ValuativeRel.posSubmonoid R
noncomputable abbrev JBValueUnaryLiftProperty (x : JBValueUnaryLift) : Prop := by
  rcases x with ⟨R,r,v,A,f,x,s⟩
  exact letI := r; letI := v; ValuativeRel.ValueGroupWithZero.lift (fun a b => f (ValuativeRel.ValueGroupWithZero.mk a b)) (by intro a b t u h k; exact congrArg f (ValuativeRel.ValueGroupWithZero.mk_eq_mk.mpr ⟨h,k⟩)) (ValuativeRel.ValueGroupWithZero.mk x s) = f (ValuativeRel.ValueGroupWithZero.mk x s)
/-- a binary map on a value group and two representatives -/
abbrev JBValueBinaryLift : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ v : ValuativeRel R, letI := v; Σ A : Type, (ValuativeRel.ValueGroupWithZero R → ValuativeRel.ValueGroupWithZero R → A) × (R × ValuativeRel.posSubmonoid R) × R × ValuativeRel.posSubmonoid R
noncomputable abbrev JBValueBinaryLiftProperty (x : JBValueBinaryLift) : Prop := by
  rcases x with ⟨R,r,v,A,f,⟨x,s⟩,y,t⟩
  exact letI := r; letI := v; ValuativeRel.ValueGroupWithZero.lift₂ (fun a b c d => f (ValuativeRel.ValueGroupWithZero.mk a b) (ValuativeRel.ValueGroupWithZero.mk c d)) (by intro a b c d i j k l h m n o; exact congrArg₂ f (ValuativeRel.ValueGroupWithZero.mk_eq_mk.mpr ⟨h,m⟩) (ValuativeRel.ValueGroupWithZero.mk_eq_mk.mpr ⟨n,o⟩)) (ValuativeRel.ValueGroupWithZero.mk x s) (ValuativeRel.ValueGroupWithZero.mk y t) = f (ValuativeRel.ValueGroupWithZero.mk x s) (ValuativeRel.ValueGroupWithZero.mk y t)
section JBDayFunctorComparisonModels
open CategoryTheory CategoryTheory.MonoidalCategory
open scoped MonoidalCategory
/-- an arrow between two Day functors -/
abbrev JBDayEquivalenceArrow : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ F : DayFunctor C V, Σ G : DayFunctor C V, (F ⟶ G)
noncomputable abbrev JBDayEquivalenceArrowProperty (x : JBDayEquivalenceArrow) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,F,G,f⟩
  exact (DayFunctor.equiv C V).functor.map f = f.natTrans
/-- two Day functors with cocomplete target whose tensor preserves colimits separately -/
abbrev JBDayExtensionLaw : Type _ := Σ C : Type, Σ _c : Category.{0} C, Σ _m : MonoidalCategory C, Σ V : Type, Σ _v : Category.{0} V, Σ _w : MonoidalCategory V, Σ _l : PLift (Limits.HasColimitsOfSize.{0,0} V), Σ _p : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorLeft a)), Σ _q : PLift (∀ a : V, Limits.PreservesColimitsOfSize.{0,0} (tensorRight a)), DayFunctor C V × DayFunctor C V
noncomputable abbrev JBDayExtensionLawProperty (x : JBDayExtensionLaw) : Prop := by
  rcases x with ⟨C,c,m,V,v,w,⟨l⟩,⟨p⟩,⟨q⟩,F,G⟩
  exact (F ⊗ G).functor.IsLeftKanExtension (DayFunctor.η F G)
end JBDayFunctorComparisonModels
/-- a change of value group and a valuation at a point -/
abbrev JBValuationIsoAction : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ G : Type, Σ g : LinearOrderedCommGroupWithZero G, letI := g; Σ H : Type, Σ h : LinearOrderedCommGroupWithZero H, letI := h; (G ≃*o H) × Valuation R G × R
noncomputable abbrev JBValuationIsoActionProperty (x : JBValuationIsoAction) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,e,v,x⟩
  exact letI := r; letI := g; letI := h; Valuation.congr e v x = e (v x)
/-- two equivalent valuations evaluated at a ring element -/
abbrev JBValueGroupChange : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ G : Type, Σ g : LinearOrderedCommGroupWithZero G, letI := g; Σ H : Type, Σ h : LinearOrderedCommGroupWithZero H, letI := h; Σ v : Valuation R G, Σ w : Valuation R H, PLift (v.IsEquiv w) × R
noncomputable abbrev JBValueGroupChangeProperty (x : JBValueGroupChange) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,v,w,b,x⟩
  exact letI := r; letI := g; letI := h; b.down.orderMonoidIso (MonoidWithZeroHom.ValueGroup₀.restrict₀ (.ofClass v) x) = MonoidWithZeroHom.ValueGroup₀.restrict₀ (.ofClass w) x
/-- two equivalent valuations evaluated at a ring element -/
abbrev JBValueGroupFunction : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ G : Type, Σ g : LinearOrderedCommGroupWithZero G, letI := g; Σ H : Type, Σ h : LinearOrderedCommGroupWithZero H, letI := h; Σ v : Valuation R G, Σ w : Valuation R H, PLift (v.IsEquiv w) × R
noncomputable abbrev JBValueGroupFunctionProperty (x : JBValueGroupFunction) : Prop := by
  rcases x with ⟨R,r,G,g,H,h,v,w,b,x⟩
  exact letI := r; letI := g; letI := h; b.down.valueGroup₀Fun (MonoidWithZeroHom.ValueGroup₀.restrict₀ (.ofClass v) x) = MonoidWithZeroHom.ValueGroup₀.restrict₀ (.ofClass w) x
/-- an element of an integral closure over a valuation subring -/
abbrev JBIntegralValuationChange : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ v : Valuation K (WithZero (Multiplicative ℤ)), Σ L : Type, Σ l : Field L, letI := l; Σ a : Algebra K L, letI := a; Σ R : Type, Σ r : CommRing R, letI := r; Σ b : Algebra v.valuationSubring R, letI := b; Σ c : Algebra R L, letI := c; PLift (IsScalarTower v.valuationSubring R L) × PLift (IsIntegralClosure R v.valuationSubring L) × R
noncomputable abbrev JBIntegralValuationChangeProperty (x : JBIntegralValuationChange) : Prop := by
  rcases x with ⟨K,k,v,L,l,a,R,r,b,c,⟨s⟩,⟨h⟩,x⟩
  exact let e := ValuationSubring.equiv v L R; e (e.symm x) = x
/-- a decomposition group element and a point of the valuation ring -/
abbrev JBDecompositionElement : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ a : Algebra K L, letI := a; Σ A : ValuationSubring L, A.decompositionSubgroup K × A
noncomputable abbrev JBDecompositionElementProperty (x : JBDecompositionElement) : Prop := by
  rcases x with ⟨K,k,L,l,a,A,g,x⟩
  exact letI := k; letI := l; letI := a; g • (x : L) ∈ A.subMulAction K
/-- an inertia group element and a residue class -/
abbrev JBInertiaElement : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ L : Type, Σ l : Field L, letI := l; Σ a : Algebra K L, letI := a; Σ A : ValuationSubring L, A.inertiaSubgroup K × IsLocalRing.ResidueField A
noncomputable abbrev JBInertiaElementProperty (x : JBInertiaElement) : Prop := by
  rcases x with ⟨K,k,L,l,a,A,g,x⟩
  exact letI := k; letI := l; letI := a; g.val • x = x
/-- a prime and an element in an integral domain -/
abbrev JBPrimeMultiplicityValue : Type _ := Σ R : Type, Σ r : CommRing R, letI := r; Σ _d : PLift (IsDomain R), Σ p : R, PLift (Prime p) × R
noncomputable abbrev JBPrimeMultiplicityValueProperty (x : JBPrimeMultiplicityValue) : Prop := by
  rcases x with ⟨R,r,⟨d⟩,p,h,x⟩
  exact multiplicity_addValuation h.down x = emultiplicity p x
/-- an element of the base of a valuative extension -/
abbrev JBValuativeBaseValue : Type _ := Σ A : Type, Σ a : CommRing A, letI := a; Σ B : Type, Σ b : Ring B, letI := b; Σ r : ValuativeRel A, letI := r; Σ s : ValuativeRel B, letI := s; Σ l : Algebra A B, letI := l; PLift (ValuativeExtension A B) × A
noncomputable abbrev JBValuativeBaseValueProperty (x : JBValuativeBaseValue) : Prop := by
  rcases x with ⟨A,a,B,b,r,s,l,⟨e⟩,x⟩
  exact ValuativeExtension.mapValueGroupWithZero A B (ValuativeRel.valuation A x) = ValuativeRel.valuation B (algebraMap A B x)
/-- a rank one valuation and its chosen embedding -/
abbrev JBRankOneStrict : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ G : Type, Σ g : LinearOrderedCommGroupWithZero G, letI := g; Σ v : Valuation R G, v.RankOne
noncomputable abbrev JBRankOneStrictProperty (x : JBRankOneStrict) : Prop := by
  rcases x with ⟨R,r,G,g,v,h⟩
  exact StrictMono (Valuation.RankOne.hom v)
/-- a rank one structure on the canonical valuation -/
abbrev JBRankOneRelationStrict : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ v : ValuativeRel R, letI := v; (ValuativeRel.valuation R).RankOne
noncomputable abbrev JBRankOneRelationStrictProperty (x : JBRankOneRelationStrict) : Prop := by
  rcases x with ⟨R,r,v,h⟩
  exact StrictMono h.rankLeOneStruct.emb
/-- a discrete rank one valuation -/
abbrev JBDiscreteValueStrict : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ G : Type, Σ g : LinearOrderedCommGroupWithZero G, letI := g; Σ v : Valuation R G, PLift v.IsRankOneDiscrete
noncomputable abbrev JBDiscreteValueStrictProperty (x : JBDiscreteValueStrict) : Prop := by
  rcases x with ⟨R,r,G,g,v,⟨h⟩⟩
  exact StrictMono (Valuation.IsRankOneDiscrete.valueGroup₀_equiv_withZeroMulInt v)
/-- an element of the fraction field of a valuation ring -/
abbrev JBFractionRingIntegers : Type _ := Σ A : Type, Σ a : CommRing A, letI := a; Σ K : Type, Σ k : Field K, letI := k; Σ l : Algebra A K, letI := l; Σ d : PLift (IsDomain A), letI := d.down; PLift (ValuationRing A) × PLift (IsFractionRing A K) × K
noncomputable abbrev JBFractionRingIntegersProperty (x : JBFractionRingIntegers) : Prop := by
  rcases x with ⟨A,a,K,k,l,⟨d⟩,⟨v⟩,⟨f⟩,x⟩
  exact x ∈ (ValuationRing.valuation A K).integer ↔ ∃ y : A, algebraMap A K y = x
/-- an element satisfying the uniformizer criterion for a discrete rank one valuation -/
abbrev JBUniformizerBundle : Type _ := Σ R : Type, Σ r : Ring R, letI := r; Σ G : Type, Σ g : LinearOrderedCommGroupWithZero G, letI := g; Σ v : Valuation R G, Σ d : PLift v.IsRankOneDiscrete, letI := d.down; Σ x : R, PLift (v.IsUniformizer x)
noncomputable abbrev JBUniformizerBundleProperty (x : JBUniformizerBundle) : Prop := by
  rcases x with ⟨R,r,G,g,v,⟨d⟩,x,h⟩
  exact (Valuation.Uniformizer.mk' h.down).val.val = x
/-- A nonzero root and a marked weight of the adjoint representation. -/
structure AdjointWeightPair (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] where
  [fd : FiniteDimensional K L]
  [kl : LieAlgebra.IsKilling K L]
  H : LieSubalgebra K L
  [cartan : H.IsCartanSubalgebra]
  [tri : LieModule.IsTriangularizable K H L]
  α : LieModule.Weight K H L
  hn : α.IsNonZero
  β : LieModule.Weight K H L
/-- Marked adjoint root string. -/
noncomputable abbrev MarkedRootString (K L : Type) [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] : Type :=
  AdjointWeightPair K L
noncomputable abbrev MarkedRootCoroot {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : MarkedRootString K L) : L := letI := x.fd; letI := x.kl; letI := x.cartan; letI := x.tri; (LieAlgebra.IsKilling.coroot x.α).val
noncomputable abbrev MarkedRootCorootSet {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : MarkedRootString K L) : Set L := letI := x.fd; letI := x.kl; letI := x.cartan; letI := x.tri; ↑(LieAlgebra.IsKilling.corootSubmodule x.α)
noncomputable abbrev MarkedRootPairing {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : MarkedRootString K L) : K := letI := x.fd; letI := x.kl; letI := x.cartan; letI := x.tri; x.β (LieAlgebra.IsKilling.coroot x.α)
noncomputable abbrev MarkedRootBalance {L K : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] (x : MarkedRootString K L) : K := letI := x.fd; letI := x.kl; letI := x.cartan; letI := x.tri; ↑(LieAlgebra.IsKilling.chainLength x.α x.β - 2 * LieModule.chainTopCoeff x.α x.β : ℤ)
/-- Cartan matrix position. -/
noncomputable abbrev LieBasisPosition (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ b : LieBasisData R L, b.1.val × b.1.val
noncomputable abbrev LieBasisPositionOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieBasisData R L) (x : LieBasisPosition R L) : Prop := x.1 = d
noncomputable abbrev LieBasisOpposite {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (b : LieBasisData R L) : LieBasisData R L := letI := b.1.property; ⟨b.1,b.2.1,b.2.2.symm⟩
noncomputable abbrev LieBasisNilUpper {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (b : LieBasisData R L) : Set L := letI := b.1.property; ↑(b.2.2.borelUpper)
noncomputable abbrev LieBasisNilLower {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (b : LieBasisData R L) : Set L := letI := b.1.property; ↑(b.2.2.borelLower)
noncomputable abbrev LiePositionPair {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieBasisPosition R L) : R := letI := x.1.1.property; let b := x.1.2.2; letI := Fintype.ofFinite x.1.1.val; b.baseSupp x.2.1 (b.h' x.2.2)
noncomputable abbrev LiePositionCell {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieBasisPosition R L) : R := letI := x.1.1.property; let b := x.1.2.2; ↑(b.A x.2.1 x.2.2)
/-- Semidirect coordinate pair. -/
noncomputable abbrev LieSumCoordinates (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  Σ d : LieActionData R L, d.K × L
noncomputable abbrev LieSumCoordinatesOf {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (d : LieActionData R L) (x : LieSumCoordinates R L) : Prop := x.1 = d
noncomputable abbrev LieSumPartl {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieActionPoint R L) : LieActionPoint R L := letI := x.1.lieK; letI := x.1.algK; ⟨x.1,LieAlgebra.SemiDirectSum.inl x.1.act (LieAlgebra.SemiDirectSum.projl x.1.act x.2)⟩
noncomputable abbrev LieSumLiftl {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieActionPoint R L) : LieActionPoint R L := letI := x.1.lieK; letI := x.1.algK; ⟨x.1,LieAlgebra.SemiDirectSum.inl x.1.act ((LieAlgebra.SemiDirectSum.toProd x.2).1)⟩
noncomputable abbrev LieSumPartr {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieActionPoint R L) : LieActionPoint R L := letI := x.1.lieK; letI := x.1.algK; ⟨x.1,LieAlgebra.SemiDirectSum.inr x.1.act (LieAlgebra.SemiDirectSum.projr x.1.act x.2)⟩
noncomputable abbrev LieSumLiftr {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieActionPoint R L) : LieActionPoint R L := letI := x.1.lieK; letI := x.1.algK; ⟨x.1,LieAlgebra.SemiDirectSum.inr x.1.act ((LieAlgebra.SemiDirectSum.toProd x.2).2)⟩
noncomputable abbrev LieSumPair {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieActionPoint R L) : LieSumCoordinates R L := letI := x.1.lieK; letI := x.1.algK; ⟨x.1,LieAlgebra.SemiDirectSum.toProd x.2⟩
noncomputable abbrev LieSumLinear {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : LieActionPoint R L) : LieSumCoordinates R L := letI := x.1.lieK; letI := x.1.algK; ⟨x.1,LieAlgebra.SemiDirectSum.toProdl x.1.act x.2⟩
noncomputable abbrev AdjointModuleSquare {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (g : ChosenAdjointModuleMap R L) : ChosenAdjointModuleMap R L := LieModuleHom.comp g g
noncomputable abbrev AdjointModuleComp {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (g h : ChosenAdjointModuleMap R L) : ChosenAdjointModuleMap R L := LieModuleHom.comp h g
noncomputable abbrev AdjointModulePostId {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (g : ChosenAdjointModuleMap R L) : ChosenAdjointModuleMap R L := LieModuleHom.comp LieModuleHom.id g
noncomputable abbrev AdjointAutoSquare {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (g : AdjointModuleAutomorphism R L) : AdjointModuleAutomorphism R L := LieModuleEquiv.trans g g
noncomputable abbrev AdjointAutoComp {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (g h : AdjointModuleAutomorphism R L) : AdjointModuleAutomorphism R L := LieModuleEquiv.trans g h
noncomputable abbrev AdjointAutoPostId {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (g : AdjointModuleAutomorphism R L) : AdjointModuleAutomorphism R L := LieModuleEquiv.trans g LieModuleEquiv.refl
noncomputable abbrev AdjointInversePerm {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : L) (g : AdjointModuleAutomorphism R L) : L := (LieModuleEquiv.toEquiv g).symm x
noncomputable abbrev AdjointInverseLinear {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : L) (g : AdjointModuleAutomorphism R L) : L := (LieModuleEquiv.toLinearEquiv g).symm x
/-- A cocycle with abelian Lie algebra coefficients and marked coordinates. -/
structure MarkedAbelianCocycle (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] where
  M : Type
  [lieM : LieRing M]
  [algM : LieAlgebra R M]
  [abel : IsLieAbelian M]
  [rep : LieRingModule L M]
  [act : LieModule R L M]
  coc : LieModule.Cohomology.twoCocycle R L M
  base : L
  coeff : M
/-- Marked abelian extension cocycle. -/
noncomputable abbrev SplitCocycleEntry (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] : Type 1 :=
  MarkedAbelianCocycle R L
noncomputable abbrev SplitCocycleSequence {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : SplitCocycleEntry R L) : LieExtensionData R L := letI := x.lieM; letI := x.algM; letI := x.abel; letI := x.rep; letI := x.act; let e := LieAlgebra.Extension.ofTwoCocycle x.coc; ⟨x.M,e⟩
noncomputable abbrev SplitCocycleSequenceBundled {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : SplitCocycleEntry R L) : LieExtensionData R L := letI := x.lieM; letI := x.algM; letI := x.abel; letI := x.rep; letI := x.act; let e := LieAlgebra.Extension.ofTwoCocycle x.coc; ⟨x.M,LieAlgebra.IsExtension.extension e.IsExtension⟩
noncomputable abbrev SplitCocycleMarked {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : SplitCocycleEntry R L) : LieMiddlePoint R L := letI := x.lieM; letI := x.algM; letI := x.abel; letI := x.rep; letI := x.act; let e := LieAlgebra.Extension.ofTwoCocycle x.coc; ⟨⟨x.M,e⟩,LieAlgebra.Extension.ofAlg x.coc (LieAlgebra.ofProd x.coc (x.base,x.coeff))⟩
noncomputable abbrev SplitCocycleSum {L R : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (x : SplitCocycleEntry R L) : LieMiddlePoint R L := letI := x.lieM; letI := x.algM; letI := x.abel; letI := x.rep; letI := x.act; let e := LieAlgebra.Extension.ofTwoCocycle x.coc; ⟨⟨x.M,e⟩,LieAlgebra.Extension.ofAlg x.coc (LieAlgebra.ofProd x.coc (x.base,0)) + (LieAlgebra.Extension.toKer e x.coeff).val⟩
/-- Monotone semiring endomorphism. -/
noncomputable abbrev MonotoneSemiringEnd (X : Type) [Semiring X] [PartialOrder X] : Type :=
  OrderRingHom X X
noncomputable abbrev MonotoneSemiringComp {X : Type} [Semiring X] [PartialOrder X] (f g : MonotoneSemiringEnd X) : MonotoneSemiringEnd X := OrderRingHom.comp f g
noncomputable abbrev MonotoneSemiringSquare {X : Type} [Semiring X] [PartialOrder X] (f : MonotoneSemiringEnd X) : MonotoneSemiringEnd X := OrderRingHom.comp f f
noncomputable abbrev MonotoneSemiringId {X : Type} [Semiring X] [PartialOrder X] (x : X) : X := OrderRingHom.id X x
noncomputable abbrev MonotoneSemiringAdd {X : Type} [Semiring X] [PartialOrder X] (f : MonotoneSemiringEnd X) (x : X) : X := OrderRingHom.toOrderAddMonoidHom f x
noncomputable abbrev MonotoneSemiringMul {X : Type} [Semiring X] [PartialOrder X] (f : MonotoneSemiringEnd X) (x : X) : X := OrderRingHom.toOrderMonoidWithZeroHom f x
/-- Point of the multiplicative product square. -/
noncomputable abbrev OctMulPair (X : Type) [CommMonoid X] [PartialOrder X] : Type :=
  X × X
/-- Point of the multiplicative lexicographic square. -/
noncomputable abbrev OctMulLex (X : Type) [CommMonoid X] [PartialOrder X] : Type :=
  Lex (X × X)
noncomputable abbrev OctMulView {X : Type} [CommMonoid X] [PartialOrder X] (x : X × X) : Lex (X × X) := Prod.Lex.toLexOrderHom x
noncomputable abbrev OctMulId {X : Type} [CommMonoid X] [PartialOrder X] (x : X) : X := OrderMonoidHom.id X x
noncomputable abbrev OctMulLeft {X : Type} [CommMonoid X] [PartialOrder X] (x : X) : X × X := OrderMonoidHom.inl X X x
noncomputable abbrev OctMulLeftLex {X : Type} [CommMonoid X] [PartialOrder X] (x : X) : Lex (X × X) := OrderMonoidHom.inlₗ X X x
noncomputable abbrev OctMulLeftProj {X : Type} [CommMonoid X] [PartialOrder X] (x : X × X) : X := OrderMonoidHom.fst X X x
noncomputable abbrev OctMulRight {X : Type} [CommMonoid X] [PartialOrder X] (x : X) : X × X := OrderMonoidHom.inr X X x
noncomputable abbrev OctMulRightLex {X : Type} [CommMonoid X] [PartialOrder X] (x : X) : Lex (X × X) := OrderMonoidHom.inrₗ X X x
noncomputable abbrev OctMulRightProj {X : Type} [CommMonoid X] [PartialOrder X] (x : X × X) : X := OrderMonoidHom.snd X X x
noncomputable abbrev OctMulLexFirst {X : Type} [CommMonoid X] [PartialOrder X] (x : Lex (X × X)) : X := OrderMonoidHom.fstₗ X X x
/-- Point of the additive product square. -/
noncomputable abbrev OctAddPair (X : Type) [AddCommMonoid X] [PartialOrder X] : Type :=
  X × X
/-- Point of the additive lexicographic square. -/
noncomputable abbrev OctAddLex (X : Type) [AddCommMonoid X] [PartialOrder X] : Type :=
  Lex (X × X)
noncomputable abbrev OctAddView {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X × X) : Lex (X × X) := Prod.Lex.toLexOrderHom x
noncomputable abbrev OctAddId {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X) : X := OrderAddMonoidHom.id X x
noncomputable abbrev OctAddLeft {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X) : X × X := OrderAddMonoidHom.inl X X x
noncomputable abbrev OctAddLeftLex {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X) : Lex (X × X) := OrderAddMonoidHom.inlₗ X X x
noncomputable abbrev OctAddLeftProj {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X × X) : X := OrderAddMonoidHom.fst X X x
noncomputable abbrev OctAddRight {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X) : X × X := OrderAddMonoidHom.inr X X x
noncomputable abbrev OctAddRightLex {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X) : Lex (X × X) := OrderAddMonoidHom.inrₗ X X x
noncomputable abbrev OctAddRightProj {X : Type} [AddCommMonoid X] [PartialOrder X] (x : X × X) : X := OrderAddMonoidHom.snd X X x
noncomputable abbrev OctAddLexFirst {X : Type} [AddCommMonoid X] [PartialOrder X] (x : Lex (X × X)) : X := OrderAddMonoidHom.fstₗ X X x
/-- Order equivalence in additive notation. -/
noncomputable abbrev OctMulTagged (X Y : Type) [CommMonoid X] [PartialOrder X] [CommMonoid Y] [PartialOrder Y] : Type :=
  OrderAddMonoidIso (Additive X) (Additive Y)
noncomputable abbrev OctMulBoth {Y X : Type} [CommMonoid X] [PartialOrder X] [CommMonoid Y] [PartialOrder Y] (f : ChosenOrderMonoidIso X Y) : OctMulTagged X Y := OrderMonoidIso.toAdditive f
noncomputable abbrev OctMulSource {Y X : Type} [CommMonoid X] [PartialOrder X] [CommMonoid Y] [PartialOrder Y] (f : ChosenOrderMonoidIso X Y) : OctMulTagged X Y := OrderMonoidIso.toAdditiveLeft (OrderMonoidIso.trans f (OrderMonoidIso.toMultiplicative_toAdditive (G := Y)).symm)
noncomputable abbrev OctMulTarget {Y X : Type} [CommMonoid X] [PartialOrder X] [CommMonoid Y] [PartialOrder Y] (f : ChosenOrderMonoidIso X Y) : OctMulTagged X Y := OrderMonoidIso.toAdditiveRight (OrderMonoidIso.trans (OrderMonoidIso.toMultiplicative_toAdditive (G := X)) f)
noncomputable abbrev OctMulMap {Y X : Type} [CommMonoid X] [PartialOrder X] [CommMonoid Y] [PartialOrder Y] (f : ChosenOrderMonoidIso X Y) : X → Y := OrderMonoidIso.toOrderIso f
noncomputable abbrev OctMulPost {Y X : Type} [CommMonoid X] [PartialOrder X] [CommMonoid Y] [PartialOrder Y] (f : ChosenOrderMonoidIso X Y) : X → Y := OrderMonoidIso.trans (OrderMonoidIso.refl X) f
/-- Order equivalence in multiplicative notation. -/
noncomputable abbrev OctAddTagged (X Y : Type) [AddCommMonoid X] [PartialOrder X] [AddCommMonoid Y] [PartialOrder Y] : Type :=
  OrderMonoidIso (Multiplicative X) (Multiplicative Y)
noncomputable abbrev OctAddBoth {Y X : Type} [AddCommMonoid X] [PartialOrder X] [AddCommMonoid Y] [PartialOrder Y] (f : ChosenOrderAddMonoidIso X Y) : OctAddTagged X Y := OrderAddMonoidIso.toMultiplicative f
noncomputable abbrev OctAddSource {Y X : Type} [AddCommMonoid X] [PartialOrder X] [AddCommMonoid Y] [PartialOrder Y] (f : ChosenOrderAddMonoidIso X Y) : OctAddTagged X Y := OrderAddMonoidIso.toMultiplicativeLeft (OrderAddMonoidIso.trans f (OrderAddMonoidIso.toAdditive_toMultiplicative (G := Y)).symm)
noncomputable abbrev OctAddTarget {Y X : Type} [AddCommMonoid X] [PartialOrder X] [AddCommMonoid Y] [PartialOrder Y] (f : ChosenOrderAddMonoidIso X Y) : OctAddTagged X Y := OrderAddMonoidIso.toMultiplicativeRight (OrderAddMonoidIso.trans (OrderAddMonoidIso.toAdditive_toMultiplicative (G := X)) f)
noncomputable abbrev OctAddMap {Y X : Type} [AddCommMonoid X] [PartialOrder X] [AddCommMonoid Y] [PartialOrder Y] (f : ChosenOrderAddMonoidIso X Y) : X → Y := OrderAddMonoidIso.toOrderIso f
noncomputable abbrev OctAddPost {Y X : Type} [AddCommMonoid X] [PartialOrder X] [AddCommMonoid Y] [PartialOrder Y] (f : ChosenOrderAddMonoidIso X Y) : X → Y := OrderAddMonoidIso.trans (OrderAddMonoidIso.refl X) f
/-- Centroid map. -/
noncomputable abbrev SemiringCentroidElement (X : Type) [Semiring X] : Type :=
  CentroidHom X
/-- Element of the semiring center. -/
noncomputable abbrev SemiringCenterElement (X : Type) [Semiring X] : Type :=
  ↥(Subsemiring.center X)
noncomputable abbrev SemiringCentroidComp {X : Type} [Semiring X] (f g : SemiringCentroidElement X) : SemiringCentroidElement X := CentroidHom.comp f g
noncomputable abbrev SemiringCentroidVal {X : Type} [Semiring X] (f : SemiringCentroidElement X) (x : X) : X := CentroidHom.toEndRingHom X f x
noncomputable abbrev SemiringCentroidId {X : Type} [Semiring X] (x : X) : X := CentroidHom.id X x
noncomputable abbrev SemiringCentroidMult {X : Type} [Semiring X] (z : SemiringCenterElement X) : SemiringCentroidElement X := CentroidHom.centerToCentroid z
noncomputable abbrev SemiringCentroidCentral {X : Type} [Semiring X] (z : SemiringCenterElement X) : SemiringCentroidElement X := (CentroidHom.centerToCentroidCenter z).val
noncomputable abbrev SemiringCentroidIso {X : Type} [Semiring X] (z : SemiringCenterElement X) : SemiringCentroidElement X := CentroidHom.centerIsoCentroid z
noncomputable abbrev SemiringCentroidSquare {X : Type} [Semiring X] (f : SemiringCentroidElement X) : SemiringCentroidElement X := CentroidHom.comp f f
/-- Element of the star center. -/
noncomputable abbrev StarCenterScalar (X : Type) [Ring X] [StarRing X] : Type :=
  ↥(StarSubsemiring.center X)
noncomputable abbrev StarMultiplier {X : Type} [Ring X] [StarRing X] (z : StarCenterScalar X) : X → X := CentroidHom.starCenterToCentroid z
noncomputable abbrev StarCentralMap {X : Type} [Ring X] [StarRing X] (z : StarCenterScalar X) : X → X := CentroidHom.centerStarEmbedding (CentroidHom.starCenterToCentroidCenter z)
noncomputable abbrev StarCentroidImage {X : Type} [Ring X] [StarRing X] (z : StarCenterScalar X) : X → X := CentroidHom.starCenterIsoCentroid z
section JBEquipartiteSubgraphSizesModels
open SimpleGraph
/-- a copy of a complete equipartite graph -/
abbrev JBEquipartiteSize : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ r : ℕ, Σ t : ℕ, SimpleGraph.Copy (completeEquipartiteGraph r t) G
noncomputable abbrev JBEquipartiteSizeProperty (x : JBEquipartiteSize) : Prop := by
  rcases x with ⟨V,G,r,t,f⟩
  exact (SimpleGraph.CompleteEquipartiteSubgraph.ofCopy f).verts.card = r * t
/-- a complete equipartite subgraph -/
abbrev JBEquipartiteInjection : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ r : ℕ, Σ t : ℕ, G.CompleteEquipartiteSubgraph r t
noncomputable abbrev JBEquipartiteInjectionProperty (x : JBEquipartiteInjection) : Prop := by
  rcases x with ⟨V,G,r,t,K⟩
  exact Function.Injective K.toCopy
/-- a finite Turan maximal graph with its part bound -/
abbrev JBTuranPartitionSize : Type _ := Σ V : Type, Σ v : Fintype V, letI := v; DecidableEq V × Σ G : SimpleGraph V, Σ a : DecidableRel G.Adj, letI := a; Σ r : ℕ, PLift (G.IsTuranMaximal r)
noncomputable abbrev JBTuranPartitionSizeProperty (x : JBTuranPartitionSize) : Prop := by
  rcases x with ⟨V,v,d,G,a,r,h⟩
  exact letI := v; letI := d; letI := a; h.down.finpartition.parts.card = min (Fintype.card V) r
end JBEquipartiteSubgraphSizesModels
section JBGraphPatternEmbeddingsModels
open SimpleGraph
/-- a path graph with at least two vertices and a position among the first two -/
abbrev JBGraphPathStart : Type _ := Σ n : ℕ, PLift (2 ≤ n) × Fin 2
noncomputable abbrev JBGraphPathStartProperty (x : JBGraphPathStart) : Prop := by
  rcases x with ⟨n,h,x⟩
  exact (pathGraph_two_embedding n h.down x).val = x.val
/-- a graph that is not free of cliques of the given size -/
abbrev JBGraphCliqueWitness : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ n : ℕ, PLift (¬ G.CliqueFree n)
noncomputable abbrev JBGraphCliqueWitnessProperty (x : JBGraphCliqueWitness) : Prop := by
  rcases x with ⟨V,G,n,h⟩
  exact Function.Injective (topEmbeddingOfNotCliqueFree h.down)
/-- a graph that is not complete multipartite -/
abbrev JBGraphMultipartiteObstruction : Type _ := Σ V : Type, Σ G : SimpleGraph V, PLift (¬ G.IsCompleteMultipartite)
noncomputable abbrev JBGraphMultipartiteObstructionProperty (x : JBGraphMultipartiteObstruction) : Prop := by
  rcases x with ⟨V,G,h⟩
  exact Function.Injective (pathGraph3ComplEmbeddingOf h.down)
end JBGraphPatternEmbeddingsModels
section JBForestComponentColoursModels
open SimpleGraph
/-- a forest with one chosen vertex in each component and a marked vertex -/
abbrev JBGraphForestColour : Type _ := Σ V : Type, Σ G : SimpleGraph V, PLift G.IsAcyclic × Σ f : G.ConnectedComponent → V, PLift (∀ c, f c ∈ c) × V
noncomputable abbrev JBGraphForestColourProperty (x : JBGraphForestColour) : Prop := by
  rcases x with ⟨V,G,h,f,k,v⟩
  exact (h.down.coloringTwoOfVerts f k.down v).val = G.dist (f (G.connectedComponentMk v)) v % 2
/-- three vertices inducing the complement of a three vertex path -/
abbrev JBGraphInducedTriple : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, Σ k : V, PLift (G.IsPathGraph3Compl i j k)
noncomputable abbrev JBGraphInducedTripleProperty (x : JBGraphInducedTriple) : Prop := by
  rcases x with ⟨V,G,i,j,k,h⟩
  exact Function.Injective h.down.pathGraph3ComplEmbedding
end JBForestComponentColoursModels
section JBUnitDistanceTransportModels
open SimpleGraph
/-- a unit distance embedding, a graph isomorphism and a target vertex -/
abbrev JBUnitDistanceIso : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, Σ E : Type, Σ a : MetricSpace E, letI := a; G.UnitDistEmbedding E × (G ≃g H) × W
noncomputable abbrev JBUnitDistanceIsoProperty (x : JBUnitDistanceIso) : Prop := by
  rcases x with ⟨V,W,G,H,E,a,U,f,x⟩
  exact letI := a; (U.iso f).p x = U.p (f.symm x)
/-- a graph with a unique vertex and a chosen point of a metric space -/
abbrev JBUnitDistancePoint : Type _ := Σ V : Type, PLift (Subsingleton V) × SimpleGraph V × Σ E : Type, MetricSpace E × E × V
noncomputable abbrev JBUnitDistancePointProperty (x : JBUnitDistancePoint) : Prop := by
  rcases x with ⟨V,h,G,E,a,x,v⟩
  exact letI := h.down; letI := a; (SimpleGraph.UnitDistEmbedding.subsingleton G x).p v = x
end JBUnitDistanceTransportModels
section JBComponentLaplacianBasisModels
open SimpleGraph
/-- a finite graph with a marked vertex -/
abbrev JBLaplacianIndicator : Type _ := Σ V : Type, Fintype V × DecidableEq V × Σ G : SimpleGraph V, DecidableRel G.Adj × DecidableEq G.ConnectedComponent × V
noncomputable abbrev JBLaplacianIndicatorProperty (x : JBLaplacianIndicator) : Prop := by
  rcases x with ⟨V,v,d,G,a,b,x⟩
  exact letI := v; letI := d; letI := a; letI := b; (G.lapMatrix_ker_basis_aux (G.connectedComponentMk x)).val x = 1
/-- a finite graph with a chosen component -/
abbrev JBLaplacianBasis : Type _ := Σ V : Type, Fintype V × DecidableEq V × Σ G : SimpleGraph V, DecidableRel G.Adj × DecidableEq G.ConnectedComponent × G.ConnectedComponent
noncomputable abbrev JBLaplacianBasisProperty (x : JBLaplacianBasis) : Prop := by
  rcases x with ⟨V,v,d,G,a,b,c⟩
  exact letI := v; letI := d; letI := a; letI := b; G.lapMatrix_ker_basis c = G.lapMatrix_ker_basis_aux c
end JBComponentLaplacianBasisModels
section JBBipartiteCopyTestsModels
open SimpleGraph
/-- two finite vertex sets with every cross pair adjacent -/
abbrev JBBipartiteCopy : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ s : Finset V, Σ t : Finset V, PLift (G.IsCompleteBetween s t)
noncomputable abbrev JBBipartiteCopyProperty (x : JBBipartiteCopy) : Prop := by
  rcases x with ⟨V,G,s,t,h⟩
  exact Function.Injective (SimpleGraph.Copy.completeBipartiteGraph (α := Fin s.card) (β := Fin t.card) s t (Fintype.card_fin _).symm (Fintype.card_fin _).symm h.down)
end JBBipartiteCopyTestsModels
/-- a derangement on a type with one extra point -/
abbrev JBDerangement0 : Type _ := Σ A : Type, DecidableEq A × derangements (Option A)
noncomputable abbrev JBDerangement0Property (x : JBDerangement0) : Prop := by
  rcases x with ⟨A,d,x⟩
  exact letI := d; let E := derangements.derangementsOptionEquivSigmaAtMostOneFixedPoint (α := A); E.symm (E x) = x
/-- a derangement on a type with one extra point -/
abbrev JBDerangement1 : Type _ := Σ A : Type, DecidableEq A × derangements (Option A)
noncomputable abbrev JBDerangement1Property (x : JBDerangement1) : Prop := by
  rcases x with ⟨A,d,x⟩
  exact letI := d; let E := derangements.derangementsRecursionEquiv (α := A); E.symm (E x) = x
/-- an alphabet with decidable equality -/
abbrev JBDerangementEmptyFiber : Type _ := Σ A : Type, DecidableEq A
noncomputable abbrev JBDerangementEmptyFiberProperty (x : JBDerangementEmptyFiber) : Prop := by
  rcases x with ⟨A,d⟩
  exact letI := d; derangements.Equiv.RemoveNone.fiber (@none A) = ∅
/-- a combinatorial line and a parameter indexed by the singleton type -/
abbrev JBCombinatorialUnit : Type _ := Σ A : Type, Σ I : Type, Combinatorics.Line A I × (Unit → A)
noncomputable abbrev JBCombinatorialUnitProperty (x : JBCombinatorialUnit) : Prop := by
  rcases x with ⟨A,I,l,f⟩
  exact l.toSubspaceUnit.toFun f = l (f ())
/-- a combinatorial line of words, a parameter and a pair of indices -/
abbrev JBCombinatorialFlatten : Type _ := Σ A : Type, Σ I : Type, Σ J : Type, Combinatorics.Line (J → A) I × (J → A) × I × J
noncomputable abbrev JBCombinatorialFlattenProperty (x : JBCombinatorialFlatten) : Prop := by
  rcases x with ⟨A,I,J,l,f,i,j⟩
  exact l.toSubspace.toFun f (i,j) = l f i j
/-- a natural index for a finite set in colexicographic order -/
abbrev JBColexNatural : Type _ := ℕ
noncomputable abbrev JBColexNaturalProperty (x : JBColexNatural) : Prop := by
  let n := x
  exact Finset.orderIsoColex.symm (Finset.orderIsoColex n) = n
/-- a numbering with a prescribed initial segment -/
abbrev JBPrefixNumbering : Type _ := Σ V : Type, Σ v : Fintype V, Σ d : DecidableEq V, letI := v; letI := d; Σ s : Finset V, Numbering.prefixed s
noncomputable abbrev JBPrefixNumberingProperty (x : JBPrefixNumbering) : Prop := by
  rcases x with ⟨V,v,d,s,f⟩
  exact letI := v; letI := d; let E := Numbering.prefixedEquiv s; E.symm (E f) = f
/-- two boolean adjacency functions on the same vertex type -/
abbrev JBDigraphBoolean : Type _ := Σ V : Type, (V → V → Bool) × (V → V → Bool)
noncomputable abbrev JBDigraphBooleanProperty (x : JBDigraphBoolean) : Prop := by
  rcases x with ⟨V,f,g⟩
  exact Digraph.mk' f = Digraph.mk' g → f = g
/-- a semistandard tableau and a function equal to its array of entries -/
abbrev JBTableauCopy : Type _ := Σ D : YoungDiagram, Σ T : SemistandardYoungTableau D, Σ f : ℕ → ℕ → ℕ, PLift (f = ⇑T)
noncomputable abbrev JBTableauCopyProperty (x : JBTableauCopy) : Prop := by
  rcases x with ⟨D,T,f,h⟩
  exact T.copy f h.down = T
/-- an independence presentation and a candidate subset -/
abbrev JBIndependencePresentation : Type _ := Σ A : Type, IndepMatroid A × Set A
noncomputable abbrev JBIndependencePresentationProperty (x : JBIndependencePresentation) : Prop := by
  rcases x with ⟨A,M,I⟩
  exact M.matroid.Indep I ↔ M.Indep I
/-- a matroid and a candidate set for dual independence -/
abbrev JBIndependenceDual : Type _ := Σ A : Type, Matroid A × Set A
noncomputable abbrev JBIndependenceDualProperty (x : JBIndependenceDual) : Prop := by
  rcases x with ⟨A,M,I⟩
  exact M.dualIndepMatroid.Indep I ↔ I ⊆ M.E ∧ ∃ B, M.IsBase B ∧ Disjoint I B
/-- a matroid, a restriction set and a candidate subset -/
abbrev JBIndependenceRestriction : Type _ := Σ A : Type, Matroid A × Set A × Set A
noncomputable abbrev JBIndependenceRestrictionProperty (x : JBIndependenceRestriction) : Prop := by
  rcases x with ⟨A,M,R,I⟩
  exact (M.restrictIndepMatroid R).Indep I ↔ M.Indep I ∧ I ⊆ R
/-- an independence predicate on a ground set with the finitary matroid hypotheses -/
abbrev JBIndepofFinitary : Type _ := Σ A : Type, Σ E : Set A, Σ P : Set A → Prop, PLift (P ∅) × PLift (∀ ⦃I J⦄, P J → I ⊆ J → P I) × PLift (∀ ⦃I B⦄, P I → ¬ Maximal P I → Maximal P B → ∃ x ∈ B \ I, P (insert x I)) × PLift (∀ I, (∀ J, J ⊆ I → J.Finite → P J) → P I) × PLift (∀ I, P I → I ⊆ E)
noncomputable abbrev JBIndepofFinitaryProperty (x : JBIndepofFinitary) : Prop := by
  rcases x with ⟨A,E,P,z,s,h,r,t⟩
  exact (IndepMatroid.ofFinitary E P z.down s.down h.down r.down t.down).E = E
/-- an independence predicate on a ground set with the finitary cardinal augmentation hypotheses -/
abbrev JBIndepofFinitaryCardAugment : Type _ := Σ A : Type, Σ E : Set A, Σ P : Set A → Prop, PLift (P ∅) × PLift (∀ ⦃I J⦄, P J → I ⊆ J → P I) × PLift (∀ ⦃I J⦄, P I → I.Finite → P J → J.Finite → I.ncard < J.ncard → ∃ x ∈ J, x ∉ I ∧ P (insert x I)) × PLift (∀ I, (∀ J, J ⊆ I → J.Finite → P J) → P I) × PLift (∀ I, P I → I ⊆ E)
noncomputable abbrev JBIndepofFinitaryCardAugmentProperty (x : JBIndepofFinitaryCardAugment) : Prop := by
  rcases x with ⟨A,E,P,z,s,h,r,t⟩
  exact (IndepMatroid.ofFinitaryCardAugment E P z.down s.down h.down r.down t.down).E = E
/-- an independence predicate on a ground set with the bounded independence hypotheses -/
abbrev JBIndepofBdd : Type _ := Σ A : Type, Σ E : Set A, Σ P : Set A → Prop, PLift (P ∅) × PLift (∀ ⦃I J⦄, P J → I ⊆ J → P I) × PLift (∀ ⦃I B⦄, P I → ¬ Maximal P I → Maximal P B → ∃ x ∈ B \ I, P (insert x I)) × PLift (∀ I, P I → I ⊆ E) × PLift (∃ n : ℕ, ∀ I, P I → I.encard ≤ n)
noncomputable abbrev JBIndepofBddProperty (x : JBIndepofBdd) : Prop := by
  rcases x with ⟨A,E,P,z,s,h,t,r⟩
  exact (IndepMatroid.ofBdd E P z.down s.down h.down t.down r.down).E = E
/-- an independence predicate on a ground set with the bounded cardinal augmentation hypotheses -/
abbrev JBIndepofBddAugment : Type _ := Σ A : Type, Σ E : Set A, Σ P : Set A → Prop, PLift (P ∅) × PLift (∀ ⦃I J⦄, P J → I ⊆ J → P I) × PLift (∀ ⦃I J⦄, P I → P J → I.encard < J.encard → ∃ x ∈ J, x ∉ I ∧ P (insert x I)) × PLift (∃ n : ℕ, ∀ I, P I → I.encard ≤ n) × PLift (∀ I, P I → I ⊆ E)
noncomputable abbrev JBIndepofBddAugmentProperty (x : JBIndepofBddAugment) : Prop := by
  rcases x with ⟨A,E,P,z,s,h,r,t⟩
  exact (IndepMatroid.ofBddAugment E P z.down s.down h.down r.down t.down).E = E
/-- an independence predicate on a ground set with the finite ground matroid hypotheses -/
abbrev JBIndepofFinite : Type _ := Σ A : Type, Σ E : Set A, Σ P : Set A → Prop, PLift (E.Finite) × PLift (P ∅) × PLift (∀ ⦃I J⦄, P J → I ⊆ J → P I) × PLift (∀ ⦃I J⦄, P I → P J → I.ncard < J.ncard → ∃ x ∈ J, x ∉ I ∧ P (insert x I)) × PLift (∀ ⦃I⦄, P I → I ⊆ E)
noncomputable abbrev JBIndepofFiniteProperty (x : JBIndepofFinite) : Prop := by
  rcases x with ⟨A,E,P,r,z,s,h,t⟩
  exact (IndepMatroid.ofFinite r.down P z.down s.down h.down t.down).E = E
/-- an independence predicate on a ground set with the finite subset matroid hypotheses -/
abbrev JBIndepofFinset : Type _ := Σ A : Type, Σ d : DecidableEq A, letI := d; Σ E : Set A, Σ P : Finset A → Prop, PLift (P ∅) × PLift (∀ ⦃I J⦄, P J → I ⊆ J → P I) × PLift (∀ ⦃I J⦄, P I → P J → I.card < J.card → ∃ x ∈ J, x ∉ I ∧ P (insert x I)) × PLift (∀ ⦃I⦄, P I → (I : Set A) ⊆ E)
noncomputable abbrev JBIndepofFinsetProperty (x : JBIndepofFinset) : Prop := by
  rcases x with ⟨A,d,E,P,z,s,h,t⟩
  exact letI := d; (IndepMatroid.ofFinset E P z.down s.down h.down t.down).E = E
/-- a placed prototile under a group action -/
abbrev JBTileNonempty : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ X : Type, Σ a : MulAction G X, letI := a; Σ I : Type, Σ P : DiscreteTiling.Protoset G X I, DiscreteTiling.PlacedTile P
noncomputable abbrev JBTileNonemptyProperty (x : JBTileNonempty) : Prop := by
  rcases x with ⟨G,g,X,a,I,P,t⟩
  exact letI := g; letI := a; (DiscreteTiling.PlacedTile.coeSet t).Nonempty ↔ (P t.index : Set X).Nonempty
section JBSchemeDirectedGluingModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a locally directed thin diagram of open immersions with a marked chart -/
abbrev JBDirectedOverlapUnit : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ F : J ⥤ Scheme.{0}, PLift (∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u)) × PLift (F ⋙ Scheme.forget).IsLocallyDirected × PLift (Quiver.IsThin J) × J
noncomputable abbrev JBDirectedOverlapUnitProperty (x : JBDirectedOverlapUnit) : Prop := by
  rcases x with ⟨J,k,F,h,d,t,i⟩
  exact letI := k; letI : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down; letI := d.down; letI := t.down; Scheme.IsLocallyDirected.t F i i = 𝟙 _
/-- a locally directed thin diagram of open immersions -/
abbrev JBDirectedGluingColimit : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ F : J ⥤ Scheme.{0}, PLift (∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u)) × PLift (F ⋙ Scheme.forget).IsLocallyDirected × PLift (Quiver.IsThin J)
noncomputable abbrev JBDirectedGluingColimitProperty (x : JBDirectedGluingColimit) : Prop := by
  rcases x with ⟨J,k,F,h,d,t⟩
  exact letI := k; letI : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down; letI := d.down; letI := t.down; let C := Scheme.IsLocallyDirected.cocone F; (Scheme.IsLocallyDirected.isColimit F).desc C = 𝟙 C.pt
/-- a locally directed thin diagram of open immersions -/
abbrev JBDirectedSchemeCover : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ F : J ⥤ Scheme.{0}, PLift (∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u)) × PLift (F ⋙ Scheme.forget).IsLocallyDirected × PLift (Quiver.IsThin J)
noncomputable abbrev JBDirectedSchemeCoverProperty (x : JBDirectedSchemeCover) : Prop := by
  rcases x with ⟨J,k,F,h,d,t⟩
  exact letI := k; letI : ∀ {i j : J} (u : i ⟶ j), IsOpenImmersion (F.map u) := h.down; letI := d.down; letI := t.down; let U := Scheme.IsLocallyDirected.openCover F; ∀ x : (colimit F : Scheme.{0}), x ∈ Set.range (U.f (U.idx x))
end JBSchemeDirectedGluingModels
section JBAffineIdealAdjunctionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open immersion of schemes and a target open -/
abbrev JBSchemeRestrictionSection : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × Y.Opens
noncomputable abbrev JBSchemeRestrictionSectionProperty (x : JBSchemeRestrictionSection) : Prop := by
  rcases x with ⟨X,Y,f,h,U⟩
  exact letI := h.down; (Y.ofRestrict f.isOpenEmbedding).app U = Y.presheaf.map (f.isOpenEmbedding.isOpenMap.adjunction.counit.app U).op
/-- an integral cycle and a natural weight on the scheme -/
abbrev JBGraphCycleIdentity : Type _ := Σ X : Scheme.{0}, (X → ℕ) × AlgebraicCycle X ℤ
noncomputable abbrev JBGraphCycleIdentityProperty (x : JBGraphCycleIdentity) : Prop := by
  rcases x with ⟨X,w,c⟩
  exact AlgebraicCycle.map (𝟙 X) w w c = c
/-- two ideal sheaves on a scheme -/
abbrev JBSchemeIdealOrder : Type _ := Σ X : Scheme.{0}, X.IdealSheafData × X.IdealSheafData
noncomputable abbrev JBSchemeIdealOrderProperty (x : JBSchemeIdealOrder) : Prop := by
  rcases x with ⟨X,I,J⟩
  exact I.ideal ≤ J.ideal ↔ I ≤ Scheme.IdealSheafData.ofIdeals J.ideal
end JBAffineIdealAdjunctionsModels
section JBProjectiveSpectrumLocalDataModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a point of the projective spectrum of a graded ring -/
abbrev JBProjAffineCharts : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; AlgebraicGeometry.Proj A
noncomputable abbrev JBProjAffineChartsProperty (x : JBProjAffineCharts) : Prop := by
  rcases x with ⟨R,A,g,x⟩
  exact letI := g; let U := (Proj.affineOpenCover A).openCover; x ∈ Set.range (U.f (U.idx x))
/-- a projective spectrum point with its local ring -/
abbrev JBProjStalkComparison : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; AlgebraicGeometry.Proj A
noncomputable abbrev JBProjStalkComparisonProperty (x : JBProjStalkComparison) : Prop := by
  rcases x with ⟨R,A,g,x⟩
  exact letI := g; let e := Proj.stalkIso A x; e.hom ≫ e.inv = 𝟙 _
/-- a point of a basic open and a homogeneous fraction with denominator a power of its defining element -/
abbrev JBProjCarrierFractions : Type _ := Σ R : CommRingCat.{0}, Σ A : ℕ → AddSubgroup R, Σ g : GradedRing A, letI := g; Σ f : R, (ProjectiveSpectrum.basicOpen A f) × HomogeneousLocalization.NumDenSameDeg A (.powers f)
noncomputable abbrev JBProjCarrierFractionsProperty (x : JBProjCarrierFractions) : Prop := by
  rcases x with ⟨R,A,g,f,x,z⟩
  exact letI := g; HomogeneousLocalization.mk z ∈ ProjIsoSpecTopComponent.ToSpec.carrier x ↔ z.num.1 ∈ x.val.asHomogeneousIdeal
end JBProjectiveSpectrumLocalDataModels
/-- a nonsingular point of an affine Weierstrass curve -/
abbrev JBNonsingularCoordinates : Type _ := Σ R : CommRingCat.{0}, Σ W : WeierstrassCurve.Affine R, W.Point
noncomputable abbrev JBNonsingularCoordinatesProperty (x : JBNonsingularCoordinates) : Prop := by
  rcases x with ⟨R,W,P⟩
  exact let E := W.nonsingularPointEquiv; E.symm (E P) = P
/-- a nonsingular point satisfying a condition that includes the point at infinity -/
abbrev JBSelectedCurvePoints : Type _ := Σ R : CommRingCat.{0}, Σ W : WeierstrassCurve.Affine R, Σ p : W.Point → Prop, PLift (p .zero) × {P : W.Point // p P}
noncomputable abbrev JBSelectedCurvePointsProperty (x : JBSelectedCurvePoints) : Prop := by
  rcases x with ⟨R,W,p,h,P⟩
  exact let E := WeierstrassCurve.Affine.nonsingularPointEquivSubtype (W' := W) (p := p) h.down; E.symm (E P) = P
/-- a nonsingular coordinate pair on a Weierstrass curve -/
abbrev JBCurveXCoordinate : Type _ := Σ R : CommRingCat.{0}, Σ W : WeierstrassCurve.Affine R, Σ x : R, Σ y : R, PLift (W.Nonsingular x y)
noncomputable abbrev JBCurveXCoordinateProperty (x : JBCurveXCoordinate) : Prop := by
  rcases x with ⟨R,W,x,y,h⟩
  exact (WeierstrassCurve.Affine.Point.some x y h.down).xRep 0 = x
/-- a point on an elliptic Weierstrass curve over a nontrivial ring -/
abbrev JBEllipticCoordinates : Type _ := Σ R : CommRingCat.{0}, Σ W : WeierstrassCurve.Affine R, PLift (Nontrivial R) × PLift W.IsElliptic × W.Point
noncomputable abbrev JBEllipticCoordinatesProperty (x : JBEllipticCoordinates) : Prop := by
  rcases x with ⟨R,W,a,b,P⟩
  exact letI := a.down; letI := b.down; let E := W.pointEquiv; E.symm (E P) = P
/-- a selected point on an elliptic Weierstrass curve over a nontrivial ring with the point at infinity also selected -/
abbrev JBSelectedEllipticCoordinates : Type _ := Σ R : CommRingCat.{0}, Σ W : WeierstrassCurve.Affine R, PLift (Nontrivial R) × PLift W.IsElliptic × Σ p : W.Point → Prop, PLift (p .zero) × {P : W.Point // p P}
noncomputable abbrev JBSelectedEllipticCoordinatesProperty (x : JBSelectedEllipticCoordinates) : Prop := by
  rcases x with ⟨R,W,a,b,p,h,P⟩
  exact letI := a.down; letI := b.down; let E := WeierstrassCurve.Affine.pointEquivSubtype (W' := W) (p := p) h.down; E.symm (E P) = P
/-- a solution of an elliptic Weierstrass equation over a nontrivial ring -/
abbrev JBEllipticCoordinatePair : Type _ := Σ R : CommRingCat.{0}, Σ W : WeierstrassCurve.Affine R, PLift (Nontrivial R) × PLift W.IsElliptic × Σ x : R, Σ y : R, PLift (W.Equation x y)
noncomputable abbrev JBEllipticCoordinatePairProperty (x : JBEllipticCoordinatePair) : Prop := by
  rcases x with ⟨R,W,a,b,x,y,h⟩
  exact letI := a.down; letI := b.down; W.pointEquiv.symm (.some ⟨⟨x,y⟩,h.down⟩) = WeierstrassCurve.Affine.Point.mk h.down
/-- two nonsingular points of a Weierstrass curve in Projective coordinates -/
abbrev JBProjectivePointAddition : Type _ := Σ K : Type, Σ k : Field K, letI := k; DecidableEq K × Σ W : WeierstrassCurve.Projective K, W.Point × W.Point
noncomputable abbrev JBProjectivePointAdditionProperty (x : JBProjectivePointAddition) : Prop := by
  rcases x with ⟨K,k,d,W,P,Q⟩
  exact letI := k; letI := d; (P + Q).point = W.addMap P.point Q.point
/-- a nonsingular point of a Weierstrass curve in Projective coordinates -/
abbrev JBProjectivePointNegation : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ W : WeierstrassCurve.Projective K, W.Point
noncomputable abbrev JBProjectivePointNegationProperty (x : JBProjectivePointNegation) : Prop := by
  rcases x with ⟨K,k,W,P⟩
  exact letI := k; (-P).point = W.negMap P.point
/-- an affine point and its Projective representative -/
abbrev JBProjectivePointRecovery : Type _ := Σ K : Type, Σ k : Field K, letI := k; DecidableEq K × Σ W : WeierstrassCurve.Affine K, W.Point
noncomputable abbrev JBProjectivePointRecoveryProperty (x : JBProjectivePointRecovery) : Prop := by
  rcases x with ⟨K,k,d,W,P⟩
  exact letI := k; letI := d; WeierstrassCurve.Projective.Point.toAffineAddEquiv W.toProjective P.toProjective = P
/-- two nonsingular points of a Weierstrass curve in Jacobian coordinates -/
abbrev JBJacobianPointAddition : Type _ := Σ K : Type, Σ k : Field K, letI := k; DecidableEq K × Σ W : WeierstrassCurve.Jacobian K, W.Point × W.Point
noncomputable abbrev JBJacobianPointAdditionProperty (x : JBJacobianPointAddition) : Prop := by
  rcases x with ⟨K,k,d,W,P,Q⟩
  exact letI := k; letI := d; (P + Q).point = W.addMap P.point Q.point
/-- a nonsingular point of a Weierstrass curve in Jacobian coordinates -/
abbrev JBJacobianPointNegation : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ W : WeierstrassCurve.Jacobian K, W.Point
noncomputable abbrev JBJacobianPointNegationProperty (x : JBJacobianPointNegation) : Prop := by
  rcases x with ⟨K,k,W,P⟩
  exact letI := k; (-P).point = W.negMap P.point
/-- an affine point and its Jacobian representative -/
abbrev JBJacobianPointRecovery : Type _ := Σ K : Type, Σ k : Field K, letI := k; DecidableEq K × Σ W : WeierstrassCurve.Affine K, W.Point
noncomputable abbrev JBJacobianPointRecoveryProperty (x : JBJacobianPointRecovery) : Prop := by
  rcases x with ⟨K,k,d,W,P⟩
  exact letI := k; letI := d; WeierstrassCurve.Jacobian.Point.toAffineAddEquiv W.toJacobian P.toJacobian = P
/-- a solution obtained by polynomial substitution on a Weierstrass curve and a marked scalar -/
abbrev JBAffineCoordinateQuotient : Type _ := Σ R : CommRingCat.{0}, Σ W : WeierstrassCurve.Affine R, Σ x : R, Σ y : Polynomial R, PLift ((W.polynomial.eval y).eval x = 0) × R
noncomputable abbrev JBAffineCoordinateQuotientProperty (x : JBAffineCoordinateQuotient) : Prop := by
  rcases x with ⟨R,W,x,y,h,c⟩
  exact let E := WeierstrassCurve.Affine.CoordinateRing.quotientXYIdealEquiv h.down; E (E.symm c) = c
/-- a nonsingular affine point on a Weierstrass curve over a field -/
abbrev JBAffinePointIdeal : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ W : WeierstrassCurve.Affine K, Σ x : K, Σ y : K, PLift (W.Nonsingular x y)
noncomputable abbrev JBAffinePointIdealProperty (x : JBAffinePointIdeal) : Prop := by
  rcases x with ⟨K,k,W,x,y,h⟩
  exact letI := k; let I := WeierstrassCurve.Affine.CoordinateRing.XYIdeal' h.down; I * I⁻¹ = 1
/-- a minimal Weierstrass equation over the fraction field of a discrete valuation ring -/
abbrev JBWeierstrassReduction : Type _ := Σ R : CommRingCat.{0}, Σ d : PLift (IsDomain R), letI := d.down; Σ v : PLift (IsDiscreteValuationRing R), letI := v.down; Σ K : Type, Σ k : Field K, letI := k; Σ a : Algebra R K, letI := a; Σ l : PLift (IsFractionRing R K), letI := l.down; Σ W : WeierstrassCurve K, PLift (WeierstrassCurve.IsMinimal R W)
noncomputable abbrev JBWeierstrassReductionProperty (x : JBWeierstrassReduction) : Prop := by
  rcases x with ⟨R,d,v,K,k,a,l,W,h⟩
  exact letI := d.down; letI := v.down; letI := k; letI := a; letI := l.down; letI := h.down; WeierstrassCurve.HasGoodReduction R W ↔ (W.reduction R).IsElliptic
/-- an affine point after base change to the original field -/
abbrev JBAffineIdentityPoint : Type _ := Σ K : Type, Σ k : Field K, letI := k; DecidableEq K × Σ W : WeierstrassCurve.Affine K, (W.baseChange K).toAffine.Point
noncomputable abbrev JBAffineIdentityPointProperty (x : JBAffineIdentityPoint) : Prop := by
  rcases x with ⟨K,k,d,W,P⟩
  exact letI := k; letI := d; WeierstrassCurve.Affine.Point.map (W' := W) (Algebra.ofId K K) P = P
section JBBialgebraForgetfulMapsModels
open TensorProduct
/-- a commutative bialgebra equivalence and an element of its source -/
abbrev JBBialgebraEquivFunction : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A ≃ₐc[R] B) × A
noncomputable abbrev JBBialgebraEquivFunctionProperty (x : JBBialgebraEquivFunction) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; f.toEquiv x = f.toBialgHom x
/-- a commutative bialgebra equivalence and an element of its source -/
abbrev JBBialgebraEquivProduct : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A ≃ₐc[R] B) × A
noncomputable abbrev JBBialgebraEquivProductProperty (x : JBBialgebraEquivProduct) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; f.toMulEquiv x = f x
/-- a commutative bialgebra equivalence and an element of its source -/
abbrev JBBialgebraEquivInverse : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A ≃ₐc[R] B) × A
noncomputable abbrev JBBialgebraEquivInverseProperty (x : JBBialgebraEquivInverse) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; BialgEquiv.Simps.symm_apply f (BialgEquiv.Simps.apply f x) = x
end JBBialgebraForgetfulMapsModels
section JBBialgebraMorphismsModels
open TensorProduct
/-- a commutative bialgebra homomorphism and a source element -/
abbrev JBBialgebraHomFunction : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A →ₐc[R] B) × A
noncomputable abbrev JBBialgebraHomFunctionProperty (x : JBBialgebraHomFunction) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; BialgHom.Simps.apply f x = f.toMonoidHom x
/-- a bialgebra map with an equal replacement function and a marked argument -/
abbrev JBBialgebraHomCopy : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; Σ f : A →ₐc[R] B, Σ g : A → B, PLift (g = ⇑f) × A
noncomputable abbrev JBBialgebraHomCopyProperty (x : JBBialgebraHomCopy) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,g,h,x⟩
  exact letI := a; letI := b; f.copy g h.down x = f x
/-- a bijective bialgebra map and an element of its source -/
abbrev JBBialgebraHomBijective : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; Σ f : A →ₐc[R] B, PLift (Function.Bijective f) × A
noncomputable abbrev JBBialgebraHomBijectiveProperty (x : JBBialgebraHomBijective) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,h,x⟩
  exact letI := a; letI := b; BialgEquiv.ofBijective f h.down x = f x
end JBBialgebraMorphismsModels
section JBBialgebraEquivalenceLawsModels
open TensorProduct
/-- a bialgebra equivalence and a source element -/
abbrev JBBialgebraEquivUnit : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A ≃ₐc[R] B) × A
noncomputable abbrev JBBialgebraEquivUnitProperty (x : JBBialgebraEquivUnit) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; (f.trans (BialgEquiv.refl R B)) x = f x
/-- two mutually inverse bialgebra maps and a marked source element -/
abbrev JBBialgebraEquivPair : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; Σ f : A →ₐc[R] B, Σ g : B →ₐc[R] A, PLift (f.comp g = BialgHom.id R B) × PLift (g.comp f = BialgHom.id R A) × A
noncomputable abbrev JBBialgebraEquivPairProperty (x : JBBialgebraEquivPair) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,g,h,k,x⟩
  exact letI := a; letI := b; BialgEquiv.ofBialgHom f g h.down k.down x = f x
/-- a bialgebra equivalence and a source element -/
abbrev JBBialgebraEquivClass : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A ≃ₐc[R] B) × A
noncomputable abbrev JBBialgebraEquivClassProperty (x : JBBialgebraEquivClass) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; BialgEquivClass.toBialgEquiv (R := R) f x = f x
end JBBialgebraEquivalenceLawsModels
section JBBialgebraCompatibilityModels
open TensorProduct
/-- an algebra homomorphism preserving counit and comultiplication with a marked argument -/
abbrev JBCompatibleAlgebraHom : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; Σ f : A →ₐ[R] B, PLift ((Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R A) × PLift ((Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom R A) = (Bialgebra.comulAlgHom R B).comp f) × A
noncomputable abbrev JBCompatibleAlgebraHomProperty (x : JBCompatibleAlgebraHom) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,h,k,x⟩
  exact letI := a; letI := b; BialgHom.ofAlgHom f h.down k.down x = f x
/-- an algebra equivalence preserving counit and comultiplication with a marked argument -/
abbrev JBCompatibleAlgebraEquiv : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; Σ f : A ≃ₐ[R] B, PLift ((Bialgebra.counitAlgHom R B).comp f = Bialgebra.counitAlgHom R A) × PLift ((Algebra.TensorProduct.map f f).comp (Bialgebra.comulAlgHom R A) = (Bialgebra.comulAlgHom R B).comp f) × A
noncomputable abbrev JBCompatibleAlgebraEquivProperty (x : JBCompatibleAlgebraEquiv) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,h,k,x⟩
  exact letI := a; letI := b; BialgEquiv.ofAlgEquiv f h.down k.down x = f x
end JBBialgebraCompatibilityModels
section JBBialgebraTensorSymmetryModels
open TensorProduct
/-- two elements of commutative bialgebras over a common ring -/
abbrev JBBialgebraTensorSwap : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; A × B
noncomputable abbrev JBBialgebraTensorSwapProperty (x : JBBialgebraTensorSwap) : Prop := by
  rcases x with ⟨R,A,B,a,b,x,y⟩
  exact letI := a; letI := b; Bialgebra.TensorProduct.comm R A B (x ⊗ₜ[R] y) = y ⊗ₜ[R] x
/-- three elements of two commutative bialgebras over a common ring -/
abbrev JBBialgebraTensorAssoc : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; A × B × B
noncomputable abbrev JBBialgebraTensorAssocProperty (x : JBBialgebraTensorAssoc) : Prop := by
  rcases x with ⟨R,A,B,a,b,x,y,z⟩
  exact letI := a; letI := b; Bialgebra.TensorProduct.assoc R R A B B ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x ⊗ₜ[R] (y ⊗ₜ[R] z)
/-- two bialgebra maps and an element of each source -/
abbrev JBBialgebraTensorPair : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A →ₐc[R] B) × (B →ₐc[R] A) × A × B
noncomputable abbrev JBBialgebraTensorPairProperty (x : JBBialgebraTensorPair) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,g,x,y⟩
  exact letI := a; letI := b; Bialgebra.TensorProduct.map f g (x ⊗ₜ[R] y) = f x ⊗ₜ[R] g y
end JBBialgebraTensorSymmetryModels
section JBTensoringBialgebraMapsModels
open TensorProduct
/-- a homomorphism of commutative bialgebras and two source elements -/
abbrev JBBialgebraExtendl : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A →ₐc[R] B) × A × A
noncomputable abbrev JBBialgebraExtendlProperty (x : JBBialgebraExtendl) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x,y⟩
  exact letI := a; letI := b; BialgHom.lTensor A f (x ⊗ₜ[R] y) = x ⊗ₜ[R] f y
/-- a homomorphism of commutative bialgebras and two source elements -/
abbrev JBBialgebraExtendr : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Bialgebra R A, Σ b : Bialgebra R B, letI := a; letI := b; (A →ₐc[R] B) × A × A
noncomputable abbrev JBBialgebraExtendrProperty (x : JBBialgebraExtendr) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x,y⟩
  exact letI := a; letI := b; BialgHom.rTensor A f (x ⊗ₜ[R] y) = f x ⊗ₜ[R] y
end JBTensoringBialgebraMapsModels
section JBBialgebraUnitTensorsModels
open TensorProduct
/-- a scalar and an element of a commutative bialgebra -/
abbrev JBUnitTensorlid : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; R × A
noncomputable abbrev JBUnitTensorlidProperty (x : JBUnitTensorlid) : Prop := by
  rcases x with ⟨R,A,a,r,x⟩
  exact letI := a; Bialgebra.TensorProduct.lid R A (r ⊗ₜ[R] x) = r • x
/-- a scalar and an element of a commutative bialgebra -/
abbrev JBUnitTensorrid : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; R × A
noncomputable abbrev JBUnitTensorridProperty (x : JBUnitTensorrid) : Prop := by
  rcases x with ⟨R,A,a,r,x⟩
  exact letI := a; Bialgebra.TensorProduct.rid R R A (x ⊗ₜ[R] r) = r • x
/-- two elements of a commutative bialgebra -/
abbrev JBUnitTensorMultiplication : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; A × A
noncomputable abbrev JBUnitTensorMultiplicationProperty (x : JBUnitTensorMultiplication) : Prop := by
  rcases x with ⟨R,A,a,x,y⟩
  exact letI := a; Bialgebra.mulCoalgHom R A (x ⊗ₜ[R] y) = x * y
/-- a scalar for a commutative bialgebra -/
abbrev JBUnitBialgHom : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; R
noncomputable abbrev JBUnitBialgHomProperty (x : JBUnitBialgHom) : Prop := by
  rcases x with ⟨R,A,a,r⟩
  exact letI := a; Bialgebra.unitBialgHom R A r = algebraMap R A r
end JBBialgebraUnitTensorsModels
section JBCoalgebraExpansionIndicesModels
open TensorProduct
/-- two coalgebra expansions of elements in a commutative bialgebra -/
abbrev JBExpansionIndices0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; Σ x : A, Σ y : A, Σ I : Type, Σ J : Type, Coalgebra.Repr R x I × Coalgebra.Repr R y J
noncomputable abbrev JBExpansionIndices0Property (x : JBExpansionIndices0) : Prop := by
  rcases x with ⟨R,A,a,x,y,I,J,p,q⟩
  exact letI := a; (p.tmul q).index = p.index.product q.index
/-- two coalgebra expansions of elements in a commutative bialgebra -/
abbrev JBExpansionIndices1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; Σ x : A, Σ y : A, Σ I : Type, Σ J : Type, Coalgebra.Repr R x I × Coalgebra.Repr R y J
noncomputable abbrev JBExpansionIndices1Property (x : JBExpansionIndices1) : Prop := by
  rcases x with ⟨R,A,a,x,y,I,J,p,q⟩
  exact letI := a; (p.mul q).index = p.index.product q.index
end JBCoalgebraExpansionIndicesModels
section JBMonoidAlgebraBialgebraMapsModels
open TensorProduct
/-- a monoid homomorphism, a basis index and a coefficient -/
abbrev JBMonoidBialgMap : Type _ := Σ R : CommRingCat.{0}, Σ M : Type, Σ N : Type, Σ m : Monoid M, Σ n : Monoid N, letI := m; letI := n; (M →* N) × M × R
noncomputable abbrev JBMonoidBialgMapProperty (x : JBMonoidBialgMap) : Prop := by
  rcases x with ⟨R,M,N,m,n,f,x,r⟩
  exact letI := m; letI := n; MonoidAlgebra.mapDomainBialgHom R f (MonoidAlgebra.single x r) = MonoidAlgebra.single (f x) r
/-- a monoid isomorphism and a monoid algebra element -/
abbrev JBMonoidBialgEquiv : Type _ := Σ R : CommRingCat.{0}, Σ M : Type, Σ N : Type, Σ m : Monoid M, Σ n : Monoid N, letI := m; letI := n; (M ≃* N) × MonoidAlgebra R M
noncomputable abbrev JBMonoidBialgEquivProperty (x : JBMonoidBialgEquiv) : Prop := by
  rcases x with ⟨R,M,N,m,n,f,x⟩
  exact letI := m; letI := n; let E := MonoidAlgebra.domCongrBialgEquiv R R f; E.symm (E x) = x
end JBMonoidAlgebraBialgebraMapsModels
section JBAddMonoidAlgebraBialgebraMapsModels
open TensorProduct
/-- an additive monoid homomorphism, a basis index and a coefficient -/
abbrev JBAddMonoidBialgMap : Type _ := Σ R : CommRingCat.{0}, Σ M : Type, Σ N : Type, Σ m : AddMonoid M, Σ n : AddMonoid N, letI := m; letI := n; (M →+ N) × M × R
noncomputable abbrev JBAddMonoidBialgMapProperty (x : JBAddMonoidBialgMap) : Prop := by
  rcases x with ⟨R,M,N,m,n,f,x,r⟩
  exact letI := m; letI := n; AddMonoidAlgebra.mapDomainBialgHom R f (AddMonoidAlgebra.single x r) = AddMonoidAlgebra.single (f x) r
/-- an additive monoid isomorphism and a monoid algebra element -/
abbrev JBAddMonoidBialgEquiv : Type _ := Σ R : CommRingCat.{0}, Σ M : Type, Σ N : Type, Σ m : AddMonoid M, Σ n : AddMonoid N, letI := m; letI := n; (M ≃+ N) × AddMonoidAlgebra R M
noncomputable abbrev JBAddMonoidBialgEquivProperty (x : JBAddMonoidBialgEquiv) : Prop := by
  rcases x with ⟨R,M,N,m,n,f,x⟩
  exact letI := m; letI := n; let E := AddMonoidAlgebra.domCongrBialgEquiv R R f; E.symm (E x) = x
end JBAddMonoidAlgebraBialgebraMapsModels
section JBGroupAlgebraMapRecoveryModels
open TensorProduct
/-- a homomorphism of groups with a coefficient domain -/
abbrev JBGroupBialgebra : Type _ := Σ R : CommRingCat.{0}, PLift (IsDomain R) × Σ G : Type, Σ H : Type, Σ g : Group G, Σ h : Group H, letI := g; letI := h; G →* H
noncomputable abbrev JBGroupBialgebraProperty (x : JBGroupBialgebra) : Prop := by
  rcases x with ⟨R,d,G,H,g,h,f⟩
  exact letI := g; letI := h; letI := d.down; let E := MonoidAlgebra.mapDomainBialgHomEquiv (R := R) (G := G) (H := H); E.symm (E f) = f
/-- a homomorphism of commutative groups with a coefficient domain -/
abbrev JBGroupBialgebraMul : Type _ := Σ R : CommRingCat.{0}, PLift (IsDomain R) × Σ G : Type, Σ H : Type, Σ g : CommGroup G, Σ h : CommGroup H, letI := g; letI := h; G →* H
noncomputable abbrev JBGroupBialgebraMulProperty (x : JBGroupBialgebraMul) : Prop := by
  rcases x with ⟨R,d,G,H,g,h,f⟩
  exact letI := g; letI := h; letI := d.down; let E := MonoidAlgebra.mapDomainBialgHomMulEquiv (R := R) (G := G) (H := H); E.symm (E f) = f
end JBGroupAlgebraMapRecoveryModels
section JBTrivialMonoidBialgebrasModels
open TensorProduct
/-- an element of the algebra of a trivial monoid -/
abbrev JBTrivialMonoidBialgebra : Type _ := Σ R : CommRingCat.{0}, Σ M : Type, Σ m : Monoid M, letI := m; PLift (Subsingleton M) × MonoidAlgebra R M
noncomputable abbrev JBTrivialMonoidBialgebraProperty (x : JBTrivialMonoidBialgebra) : Prop := by
  rcases x with ⟨R,M,m,h,x⟩
  exact letI := m; letI := h.down; let E := MonoidAlgebra.bialgEquivOfSubsingleton (R := R) M; E.symm (E x) = x
/-- an element of the algebra of a trivial additive monoid -/
abbrev JBTrivialAddMonoidBialgebra : Type _ := Σ R : CommRingCat.{0}, Σ M : Type, Σ m : AddMonoid M, letI := m; PLift (Subsingleton M) × AddMonoidAlgebra R M
noncomputable abbrev JBTrivialAddMonoidBialgebraProperty (x : JBTrivialAddMonoidBialgebra) : Prop := by
  rcases x with ⟨R,M,m,h,x⟩
  exact letI := m; letI := h.down; let E := AddMonoidAlgebra.bialgEquivOfSubsingleton (R := R) M; E.symm (E x) = x
/-- a monoid algebra element -/
abbrev JBBialgebraAdditiveLabels : Type _ := Σ R : CommRingCat.{0}, Σ M : Type, Σ m : Monoid M, letI := m; MonoidAlgebra R M
noncomputable abbrev JBBialgebraAdditiveLabelsProperty (x : JBBialgebraAdditiveLabels) : Prop := by
  rcases x with ⟨R,M,m,x⟩
  exact letI := m; let E := MonoidAlgebra.toAdditiveBialgEquiv R R M; E.symm (E x) = x
end JBTrivialMonoidBialgebrasModels
section JBBialgebraCanonicalArrowsModels
open TensorProduct
/-- an element of a commutative bialgebra and an ideal that is also a coideal -/
abbrev JBBialgebraIdeal : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; Σ I : Ideal A, PLift (I.restrictScalars R).IsCoideal × A
noncomputable abbrev JBBialgebraIdealProperty (x : JBBialgebraIdeal) : Prop := by
  rcases x with ⟨R,A,a,I,h,x⟩
  exact letI := a; letI := h.down; Bialgebra.Quotient.mkBialgHom (R := R) I x = Ideal.Quotient.mk I x
/-- a group-like element of a commutative bialgebra -/
abbrev JBBialgebraGroupLike : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; GroupLike R A
noncomputable abbrev JBBialgebraGroupLikeProperty (x : JBBialgebraGroupLike) : Prop := by
  rcases x with ⟨R,A,a,x⟩
  exact letI := a; GroupLike.valMonoidHom R A x = x.val
/-- a group-like element and its basis vector -/
abbrev JBBialgebraGroupLikeUnit : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; GroupLike R A
noncomputable abbrev JBBialgebraGroupLikeUnitProperty (x : JBBialgebraGroupLikeUnit) : Prop := by
  rcases x with ⟨R,A,a,x⟩
  exact letI := a; MonoidAlgebra.liftGroupLikeBialgHom (R := R) (A := A) (MonoidAlgebra.single x 1) = x.val
end JBBialgebraCanonicalArrowsModels
section JBCoalgebraEquivalenceLawsModels
open TensorProduct
/-- a coalgebra equivalence and a source element -/
abbrev JBCoalgebraEquivUnit : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; (A ≃ₗc[R] B) × A
noncomputable abbrev JBCoalgebraEquivUnitProperty (x : JBCoalgebraEquivUnit) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; (f.trans (CoalgEquiv.refl R B)) x = f.toEquiv x
/-- a coalgebra equivalence and a source element -/
abbrev JBCoalgebraEquivInverse : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; (A ≃ₗc[R] B) × A
noncomputable abbrev JBCoalgebraEquivInverseProperty (x : JBCoalgebraEquivInverse) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; CoalgEquiv.Simps.symm_apply f (CoalgEquiv.Simps.apply f x) = x
/-- two mutually inverse coalgebra maps and a marked source element -/
abbrev JBCoalgebraEquivPair : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; Σ f : A →ₗc[R] B, Σ g : B →ₗc[R] A, PLift (f.comp g = CoalgHom.id R B) × PLift (g.comp f = CoalgHom.id R A) × A
noncomputable abbrev JBCoalgebraEquivPairProperty (x : JBCoalgebraEquivPair) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,g,h,k,x⟩
  exact letI := a; letI := b; CoalgEquiv.ofCoalgHom f g h.down k.down x = f x
end JBCoalgebraEquivalenceLawsModels
section JBCoalgebraMapActionsModels
open TensorProduct
/-- a coalgebra map, an equal replacement function and a marked argument -/
abbrev JBCoalgebraHomCopy : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; Σ f : A →ₗc[R] B, Σ g : A → B, PLift (g = ⇑f) × A
noncomputable abbrev JBCoalgebraHomCopyProperty (x : JBCoalgebraHomCopy) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,g,h,x⟩
  exact letI := a; letI := b; f.copy g h.down x = CoalgHom.Simps.apply f x
/-- a bijective coalgebra map with a chosen argument -/
abbrev JBCoalgebraBijective : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; Σ f : A →ₗc[R] B, PLift (Function.Bijective f) × A
noncomputable abbrev JBCoalgebraBijectiveProperty (x : JBCoalgebraBijective) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,h,x⟩
  exact letI := a; letI := b; CoalgEquiv.ofBijective h.down x = f x
/-- a coalgebra homomorphism and an element of its source -/
abbrev JBCoalgebraInduced : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; (A →ₗc[R] B) × A
noncomputable abbrev JBCoalgebraInducedProperty (x : JBCoalgebraInduced) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x⟩
  exact letI := a; letI := b; let p := Coalgebra.Repr.arbitrary R x; (p.induced (R := R) f).index = p.index
end JBCoalgebraMapActionsModels
section JBCoalgebraTensorMapsModels
open TensorProduct
/-- three elements of two coalgebras over a common ring -/
abbrev JBCoalgebraAssoc : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; A × B × B
noncomputable abbrev JBCoalgebraAssocProperty (x : JBCoalgebraAssoc) : Prop := by
  rcases x with ⟨R,A,B,a,b,x,y,z⟩
  exact letI := a; letI := b; Coalgebra.TensorProduct.assoc R R A B B ((x ⊗ₜ[R] y) ⊗ₜ[R] z) = x ⊗ₜ[R] (y ⊗ₜ[R] z)
/-- two coalgebra maps and an element of each source -/
abbrev JBCoalgebraTensorPair : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; (A →ₗc[R] B) × (B →ₗc[R] A) × A × B
noncomputable abbrev JBCoalgebraTensorPairProperty (x : JBCoalgebraTensorPair) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,g,x,y⟩
  exact letI := a; letI := b; Coalgebra.TensorProduct.map f g (x ⊗ₜ[R] y) = f x ⊗ₜ[R] g y
/-- a coalgebra homomorphism and two source elements -/
abbrev JBCoalgebraExtendl : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; (A →ₗc[R] B) × A × A
noncomputable abbrev JBCoalgebraExtendlProperty (x : JBCoalgebraExtendl) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x,y⟩
  exact letI := a; letI := b; CoalgHom.lTensor A f (x ⊗ₜ[R] y) = x ⊗ₜ[R] f y
/-- a coalgebra homomorphism and two source elements -/
abbrev JBCoalgebraExtendr : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ a : Coalgebra R A, Σ b : Coalgebra R B, letI := a; letI := b; (A →ₗc[R] B) × A × A
noncomputable abbrev JBCoalgebraExtendrProperty (x : JBCoalgebraExtendr) : Prop := by
  rcases x with ⟨R,A,B,a,b,f,x,y⟩
  exact letI := a; letI := b; CoalgHom.rTensor A f (x ⊗ₜ[R] y) = f x ⊗ₜ[R] y
end JBCoalgebraTensorMapsModels
section JBCoalgebraCanonicalMapsModels
open TensorProduct
/-- a scalar and an element of a coalgebra -/
abbrev JBCoUnitTensorlid : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ a : Coalgebra R A, letI := a; R × A
noncomputable abbrev JBCoUnitTensorlidProperty (x : JBCoUnitTensorlid) : Prop := by
  rcases x with ⟨R,A,a,r,x⟩
  exact letI := a; Coalgebra.TensorProduct.lid R A (r ⊗ₜ[R] x) = r • x
/-- a scalar and an element of a coalgebra -/
abbrev JBCoUnitTensorrid : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ a : Coalgebra R A, letI := a; R × A
noncomputable abbrev JBCoUnitTensorridProperty (x : JBCoUnitTensorrid) : Prop := by
  rcases x with ⟨R,A,a,r,x⟩
  exact letI := a; Coalgebra.TensorProduct.rid R R A (x ⊗ₜ[R] r) = r • x
/-- a coalgebra element and a coideal -/
abbrev JBCoQuotient : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ a : Coalgebra R A, letI := a; Σ I : Submodule R A, PLift I.IsCoideal × A
noncomputable abbrev JBCoQuotientProperty (x : JBCoQuotient) : Prop := by
  rcases x with ⟨R,A,a,I,h,x⟩
  exact letI := a; letI := h.down; Coalgebra.Quotient.mkQCoalgHom (R := R) I x = I.mkQ x
/-- an element of a coalgebra -/
abbrev JBCoCounit : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ a : Coalgebra R A, letI := a; A
noncomputable abbrev JBCoCounitProperty (x : JBCoCounit) : Prop := by
  rcases x with ⟨R,A,a,x⟩
  exact letI := a; Coalgebra.counitCoalgHom R A x = Coalgebra.counit (R := R) x
end JBCoalgebraCanonicalMapsModels
section JBCocommutativeStructureMapsModels
open TensorProduct
/-- an element of a cocommutative bialgebra -/
abbrev JBBialgebraComultiplication : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; PLift (Coalgebra.IsCocomm R A) × A
noncomputable abbrev JBBialgebraComultiplicationProperty (x : JBBialgebraComultiplication) : Prop := by
  rcases x with ⟨R,A,a,h,x⟩
  exact letI := a; letI := h.down; Bialgebra.comulBialgHom R A x = Coalgebra.comulCoalgHom R A x
/-- a group-like element of a bialgebra -/
abbrev JBCoalgebraGroupLike : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ a : Bialgebra R A, letI := a; GroupLike R A
noncomputable abbrev JBCoalgebraGroupLikeProperty (x : JBCoalgebraGroupLike) : Prop := by
  rcases x with ⟨R,A,a,x⟩
  exact letI := a; let E := GroupLike.valEquiv (R := R) (A := A); E.symm (E x) = x
end JBCocommutativeStructureMapsModels
/-- a ring homomorphism killing a congruence and an element of the source -/
abbrev JBRingConLift : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ c : RingCon R, Σ f : R →+* S, PLift (c ≤ RingCon.ker f) × R
noncomputable abbrev JBRingConLiftProperty (x : JBRingConLift) : Prop := by
  rcases x with ⟨R,S,c,f,h,x⟩
  exact c.lift f h.down (c.mk' x) = f x
/-- a ring map and a chosen source element -/
abbrev JBRingConKerLift : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, (R →+* S) × R
noncomputable abbrev JBRingConKerLiftProperty (x : JBRingConKerLift) : Prop := by
  rcases x with ⟨R,S,f,x⟩
  exact RingCon.kerLift f ((RingCon.ker f).mk' x) = f x
/-- nested ring congruences and a chosen representative -/
abbrev JBRingConMap : Type _ := Σ R : CommRingCat.{0}, Σ c : RingCon R, Σ d : RingCon R, PLift (c ≤ d) × R
noncomputable abbrev JBRingConMapProperty (x : JBRingConMap) : Prop := by
  rcases x with ⟨R,c,d,h,x⟩
  exact RingCon.map c d h.down (c.mk' x) = d.mk' x
/-- Marked multiplicative automorphism action. -/
noncomputable abbrev MulDistributiveMark (G M : Type) [Group G] [Monoid M] : Type :=
  MulDistribMulAction G M × G × M
noncomputable abbrev MulDistributiveViaAut {M G : Type} [Group G] [Monoid M] (x : MulDistributiveMark G M) : M := letI := x.1; (MulDistribMulAction.toMulAut G M x.2.1) x.2.2
noncomputable abbrev MulDistributiveViaEnd {M G : Type} [Group G] [Monoid M] (x : MulDistributiveMark G M) : M := letI := x.1; (MulDistribMulAction.toMonoidEnd (M := G) (A := M) x.2.1) x.2.2
noncomputable abbrev MulDistributiveViaHom {M G : Type} [Group G] [Monoid M] (x : MulDistributiveMark G M) : M := letI := x.1; Monoid.End.equiv M (MulDistribMulAction.toMonoidEnd (M := G) (A := M) x.2.1) x.2.2
/-- Marked additive automorphism action. -/
noncomputable abbrev AddDistributiveMark (G M : Type) [Group G] [AddMonoid M] : Type :=
  DistribMulAction G M × G × M
noncomputable abbrev AddDistributiveViaAut {M G : Type} [Group G] [AddMonoid M] (x : AddDistributiveMark G M) : M := letI := x.1; (DistribMulAction.toAddAut G M x.2.1).toAdd x.2.2
noncomputable abbrev AddDistributiveViaEnd {M G : Type} [Group G] [AddMonoid M] (x : AddDistributiveMark G M) : M := letI := x.1; (DistribMulAction.toAddMonoidEnd (M := G) (A := M) x.2.1) x.2.2
noncomputable abbrev AddDistributiveViaHom {M G : Type} [Group G] [AddMonoid M] (x : AddDistributiveMark G M) : M := letI := x.1; AddMonoid.End.equiv M (DistribMulAction.toAddMonoidEnd (M := G) (A := M) x.2.1) x.2.2
/-- An equivariant bijection of a monoid action, with a point. -/
structure MulActionInverseData (M X : Type) [Monoid M] where
  [action : MulAction M X]
  f : MulActionHom (@id M) X X
  g : X → X
  left : Function.LeftInverse g f
  right : Function.RightInverse g f
  u : X
/-- Marked equivariant bijection. -/
noncomputable abbrev MulEquivariantInverseMark (M X : Type) [Monoid M] : Type :=
  MulActionInverseData M X
noncomputable abbrev MulEquivariantInverseValue {X M : Type} [Monoid M] (x : MulEquivariantInverseMark M X) : X := letI := x.action; MulActionHom.inverse x.f x.g x.left x.right x.u
noncomputable abbrev MulEquivariantInverseScalar {X M : Type} [Monoid M] (x : MulEquivariantInverseMark M X) : X := letI := x.action; MulActionHom.inverse' x.f x.g (φ' := @id M) (congrFun rfl) x.left x.right x.u
/-- An equivariant bijection of a monoid action, with a point. -/
structure AddActionInverseData (M X : Type) [AddMonoid M] where
  [action : AddAction M X]
  f : AddActionHom (@id M) X X
  g : X → X
  left : Function.LeftInverse g f
  right : Function.RightInverse g f
  u : X
/-- Marked additive equivariant bijection. -/
noncomputable abbrev AddEquivariantInverseMark (M X : Type) [AddMonoid M] : Type :=
  AddActionInverseData M X
noncomputable abbrev AddEquivariantInverseValue {X M : Type} [AddMonoid M] (x : AddEquivariantInverseMark M X) : X := letI := x.action; AddActionHom.inverse x.f x.g x.left x.right x.u
noncomputable abbrev AddEquivariantInverseScalar {X M : Type} [AddMonoid M] (x : AddEquivariantInverseMark M X) : X := letI := x.action; AddActionHom.inverse' x.f x.g (φ' := @id M) (congrFun rfl) x.left x.right x.u
/-- A monoid action and a self map equivariant over a scalar automorphism followed by its inverse. -/
structure MulActionScalarData (M X : Type) [Monoid M] where
  [action : MulAction M X]
  e : MulAut M
  f : MulActionHom (fun t => e.symm (e t)) X X
  u : X
/-- Marked equivariant map after a change of scalars. -/
noncomputable abbrev MulActionRetagMark (M X : Type) [Monoid M] : Type :=
  MulActionScalarData M X
noncomputable abbrev MulActionRetagValue {X M : Type} [Monoid M] (x : MulActionRetagMark M X) : X := letI := x.action; MulActionHom.ofEq (show (fun t => x.e.symm (x.e t)) = @id M by funext t; exact x.e.symm_apply_apply t) x.f x.u
noncomputable abbrev MulActionRetagBundled {X M : Type} [Monoid M] (x : MulActionRetagMark M X) : X := letI := x.action; MulActionSemiHomClass.toMulActionHom x.f x.u
/-- A monoid action and a self map equivariant over a scalar automorphism followed by its inverse. -/
structure AddActionScalarData (M X : Type) [AddMonoid M] where
  [action : AddAction M X]
  e : AddAut M
  f : AddActionHom (fun t => e.symm (e t)) X X
  u : X
/-- Marked additive equivariant map after a change of scalars. -/
noncomputable abbrev AddActionRetagMark (M X : Type) [AddMonoid M] : Type :=
  AddActionScalarData M X
noncomputable abbrev AddActionRetagValue {X M : Type} [AddMonoid M] (x : AddActionRetagMark M X) : X := letI := x.action; AddActionHom.ofEq (show (fun t => x.e.symm (x.e t)) = @id M by funext t; exact x.e.symm_apply_apply t) x.f x.u
noncomputable abbrev AddActionRetagBundled {X M : Type} [AddMonoid M] (x : AddActionRetagMark M X) : X := letI := x.action; AddActionSemiHomClass.toAddActionHom x.f x.u
/-- Marked square action. -/
noncomputable abbrev MulProductActionMark (M X : Type) [Monoid M] : Type :=
  MulAction (M × M) X × M × X
noncomputable abbrev MulFactorActionValue {X M : Type} [Monoid M] (x : MulProductActionMark M X) : X := letI := (MulAction.prodEquiv M M X x.1).1; x.2.1 • x.2.2
noncomputable abbrev MulFactorActionRestriction {X M : Type} [Monoid M] (x : MulProductActionMark M X) : X := letI := x.1; (x.2.1, (1 : M)) • x.2.2
/-- Marked additive square action. -/
noncomputable abbrev AddProductActionMark (M X : Type) [AddMonoid M] : Type :=
  AddAction (M × M) X × M × X
noncomputable abbrev AddFactorActionValue {X M : Type} [AddMonoid M] (x : AddProductActionMark M X) : X := letI := (AddAction.prodEquiv M M X x.1).1; x.2.1 +ᵥ x.2.2
noncomputable abbrev AddFactorActionRestriction {X M : Type} [AddMonoid M] (x : AddProductActionMark M X) : X := letI := x.1; (x.2.1, (0 : M)) +ᵥ x.2.2
/-- Marked distributive square action. -/
noncomputable abbrev DistProductActionMark (M X : Type) [Monoid M] [AddMonoid X] : Type :=
  DistribMulAction (M × M) X × M × X
noncomputable abbrev DistFactorActionValue {X M : Type} [Monoid M] [AddMonoid X] (x : DistProductActionMark M X) : X := letI := (DistribMulAction.prodEquiv M M X x.1).1; x.2.1 • x.2.2
noncomputable abbrev DistFactorActionRestriction {X M : Type} [Monoid M] [AddMonoid X] (x : DistProductActionMark M X) : X := letI := x.1; (x.2.1, (1 : M)) • x.2.2
/-- Marked group action. -/
noncomputable abbrev MarkedGroupOrbit (G X : Type) [Group G] : Type :=
  MulAction G X × X
noncomputable abbrev OrbitRegionFromDecomposition {X G : Type} [Group G] (x : MarkedGroupOrbit G X) : Set X := letI := x.1; (MulAction.selfEquivSigmaOrbits' G X x.2).1.orbit
noncomputable abbrev OrbitRegionFromRepresentative {X G : Type} [Group G] (x : MarkedGroupOrbit G X) : Set X := letI := x.1; MulAction.orbit G (MulAction.selfEquivSigmaOrbits G X x.2).1.out
/-- Marked additive group action. -/
noncomputable abbrev AddMarkedGroupOrbit (G X : Type) [AddGroup G] : Type :=
  AddAction G X × X
noncomputable abbrev AddOrbitRegionFromDecomposition {X G : Type} [AddGroup G] (x : AddMarkedGroupOrbit G X) : Set X := letI := x.1; (AddAction.selfEquivSigmaOrbits' G X x.2).1.orbit
noncomputable abbrev AddOrbitRegionFromRepresentative {X G : Type} [AddGroup G] (x : AddMarkedGroupOrbit G X) : Set X := letI := x.1; AddAction.orbit G (AddAction.selfEquivSigmaOrbits G X x.2).1.out
noncomputable abbrev PassToBooleanAlgebra {X : Type} [BooleanRing X] (x : X) : AsBoolAlgPoint X := toBoolAlg x
noncomputable abbrev PassToBooleanAlgebraAfter {X : Type} [BooleanRing X] (x y : X) : AsBoolAlgPoint X := toBoolAlg (x * y)
noncomputable abbrev PassToBooleanAlgebraBefore {X : Type} [BooleanRing X] (x y : X) : AsBoolAlgPoint X := toBoolAlg x ⊓ toBoolAlg y
noncomputable abbrev PassToBooleanRing {X : Type} [BooleanAlgebra X] (x : X) : AsBoolRingPoint X := toBoolRing x
noncomputable abbrev PassToBooleanRingAfter {X : Type} [BooleanAlgebra X] (x y : X) : AsBoolRingPoint X := toBoolRing (x ⊓ y)
noncomputable abbrev PassToBooleanRingBefore {X : Type} [BooleanAlgebra X] (x y : X) : AsBoolRingPoint X := toBoolRing x * toBoolRing y
noncomputable abbrev ArchFiniteSubringSum {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : ArchFiniteElement K) : ArchFiniteElement K := x + y
noncomputable abbrev ArchFiniteFieldSum {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : ArchFiniteElement K) : ArchFiniteElement K := have hx : 0 ≤ ArchimedeanClass.mk x.1 := x.2; have hy : 0 ≤ ArchimedeanClass.mk y.1 := y.2; ArchimedeanClass.FiniteElement.mk (x.1 + y.1) ((le_min hx hy).trans <| ArchimedeanClass.min_le_mk_add ..)
noncomputable abbrev ArchFiniteSubringDifference {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : ArchFiniteElement K) : ArchFiniteElement K := x - y
noncomputable abbrev ArchFiniteFieldDifference {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : ArchFiniteElement K) : ArchFiniteElement K := have hx : 0 ≤ ArchimedeanClass.mk x.1 := x.2; have hy : 0 ≤ ArchimedeanClass.mk y.1 := y.2; ArchimedeanClass.FiniteElement.mk (x.1 - y.1) ((le_min hx hy).trans <| ArchimedeanClass.min_le_mk_sub ..)
noncomputable abbrev ArchFiniteSubringProduct {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : ArchFiniteElement K) : ArchFiniteElement K := x * y
noncomputable abbrev ArchFiniteFieldProduct {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] (x y : ArchFiniteElement K) : ArchFiniteElement K := have hx : 0 ≤ ArchimedeanClass.mk x.1 := x.2; have hy : 0 ≤ ArchimedeanClass.mk y.1 := y.2; ArchimedeanClass.FiniteElement.mk (x.1 * y.1) (add_nonneg hx hy)
/-- Nonempty tuple of product one. -/
noncomputable abbrev ProductOneTuple (G : Type) [Group G] : Type :=
  Σ n : ℕ, ↥(Equiv.Perm.vectorsProdEqOne G (n + 1))
noncomputable abbrev ProductOneCompletion {G : Type} [Group G] (x : SizedListVector G) : ProductOneTuple G := ⟨x.1,Equiv.Perm.VectorsProdEqOne.vectorEquiv G x.1 x.2⟩
noncomputable abbrev ProductOneTail {G : Type} [Group G] (x : ProductOneTuple G) : SizedListVector G := ⟨x.1,(Equiv.Perm.VectorsProdEqOne.vectorEquiv G x.1).symm x.2⟩
noncomputable abbrev ProductOneRestored {G : Type} [Group G] (x : ProductOneTuple G) : ProductOneTuple G := ProductOneCompletion (ProductOneTail x)
section JBQuiverStarMapsModels
open Quiver
/-- a quiver map and an arrow at its source -/
abbrev JBQuiverSourceStar : Type _ := Σ V : Type, Σ W : Type, Σ a : Quiver.{0} V, Σ b : Quiver.{0} W, letI := a; letI := b; (V ⥤q W) × Σ i : V, Σ j : V, i ⟶ j
noncomputable abbrev JBQuiverSourceStarProperty (x : JBQuiverSourceStar) : Prop := by
  rcases x with ⟨V,W,a,b,F,i,j,e⟩
  exact letI := a; letI := b; F.star i (Quiver.Star.mk e) = Quiver.Star.mk (F.map e)
/-- a quiver map and an arrow at its target -/
abbrev JBQuiverTargetStar : Type _ := Σ V : Type, Σ W : Type, Σ a : Quiver.{0} V, Σ b : Quiver.{0} W, letI := a; letI := b; (V ⥤q W) × Σ i : V, Σ j : V, i ⟶ j
noncomputable abbrev JBQuiverTargetStarProperty (x : JBQuiverTargetStar) : Prop := by
  rcases x with ⟨V,W,a,b,F,i,j,e⟩
  exact letI := a; letI := b; F.costar j (Quiver.Costar.mk e) = Quiver.Costar.mk (F.map e)
/-- a quiver map and a path in its source -/
abbrev JBQuiverPathStar : Type _ := Σ V : Type, Σ W : Type, Σ a : Quiver.{0} V, Σ b : Quiver.{0} W, letI := a; letI := b; (V ⥤q W) × Σ i : V, Σ j : V, Path i j
noncomputable abbrev JBQuiverPathStarProperty (x : JBQuiverPathStar) : Prop := by
  rcases x with ⟨V,W,a,b,F,i,j,e⟩
  exact letI := a; letI := b; F.pathStar i (Quiver.PathStar.mk e) = Quiver.PathStar.mk (F.mapPath e)
end JBQuiverStarMapsModels
section JBReversingQuiverPathsModels
open Quiver
/-- an outgoing arrow in a quiver with involutive reversal -/
abbrev JBQuiverReversedStar : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ _h : HasInvolutiveReverse V, Σ i : V, Quiver.Star i
noncomputable abbrev JBQuiverReversedStarProperty (x : JBQuiverReversedStar) : Prop := by
  rcases x with ⟨V,a,h,i,x⟩
  exact letI := a; letI := h; let E := starEquivCostar i; E.symm (E x) = x
/-- a path in a quiver with involutive reversal -/
abbrev JBQuiverReversedPath : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ _h : HasInvolutiveReverse V, Σ i : V, Σ j : V, Path i j
noncomputable abbrev JBQuiverReversedPathProperty (x : JBQuiverReversedPath) : Prop := by
  rcases x with ⟨V,a,h,i,j,e⟩
  exact letI := a; letI := h; e.reverse.reverse = e
end JBReversingQuiverPathsModels
section JBQuiverPathCompositionModels
open Quiver
/-- two consecutive paths in a quiver -/
abbrev JBQuiverPathList : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ i : V, Σ j : V, Σ k : V, Path i j × Path j k
noncomputable abbrev JBQuiverPathListProperty (x : JBQuiverPathList) : Prop := by
  rcases x with ⟨V,a,i,j,k,p,q⟩
  exact letI := a; (p.comp q).toList = q.toList ++ p.toList
/-- two consecutive paths with natural edge weights -/
abbrev JBQuiverPathWeight : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; (∀ {u v : V}, (u ⟶ v) → ℕ) × Σ i : V, Σ j : V, Σ k : V, Path i j × Path j k
noncomputable abbrev JBQuiverPathWeightProperty (x : JBQuiverPathWeight) : Prop := by
  rcases x with ⟨V,a,w,i,j,k,p,q⟩
  exact letI := a; Path.weight w (p.comp q) = Path.weight w p * Path.weight w q
/-- two consecutive paths with natural edge weights -/
abbrev JBQuiverPathSum : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; (∀ {u v : V}, (u ⟶ v) → ℕ) × Σ i : V, Σ j : V, Σ k : V, Path i j × Path j k
noncomputable abbrev JBQuiverPathSumProperty (x : JBQuiverPathSum) : Prop := by
  rcases x with ⟨V,a,w,i,j,k,p,q⟩
  exact letI := a; Path.addWeight w (p.comp q) = Path.addWeight w p + Path.addWeight w q
end JBQuiverPathCompositionModels
section JBRootedQuiverDistancesModels
open Quiver
/-- a path starting at a root from which all vertices are reachable -/
abbrev JBRootedQuiverMin : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ r : V, Σ i : V, PLift (RootedConnected r) × Path r i
noncomputable abbrev JBRootedQuiverMinProperty (x : JBRootedQuiverMin) : Prop := by
  rcases x with ⟨V,a,r,i,h,p⟩
  exact letI := a; letI := h.down; (shortestPath r i).length ≤ p.length
/-- a quiver with a root from which every vertex is reachable -/
abbrev JBQuiverGeodesicTree : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ r : V, PLift (RootedConnected r)
noncomputable abbrev JBQuiverGeodesicTreeProperty (x : JBQuiverGeodesicTree) : Prop := by
  rcases x with ⟨V,a,r,h⟩
  exact letI := a; letI := h.down; Nonempty (Arborescence (geodesicSubtree r))
/-- a path followed by an edge in a quiver -/
abbrev JBPathEndChart : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ i : V, Σ j : V, Σ k : V, Path i j × (j ⟶ k)
noncomputable abbrev JBPathEndChartProperty (x : JBPathEndChart) : Prop := by
  rcases x with ⟨V,a,i,j,k,p,e⟩
  exact letI := a; (p.cons e).end = k
end JBRootedQuiverDistancesModels
section JBQuiverPushMapsModels
open Quiver
/-- a quiver map with a chosen factorization of its vertex function -/
abbrev JBQuiverPushFactor : Type _ := Σ V : Type, Σ W : Type, Σ T : Type, Σ a : Quiver.{0} V, Σ b : Quiver.{0} T, letI := a; letI := b; Σ s : V → W, Σ F : V ⥤q T, Σ t : W → T, PLift (∀ x, F.obj x = t (s x))
noncomputable abbrev JBQuiverPushFactorProperty (x : JBQuiverPushFactor) : Prop := by
  rcases x with ⟨V,W,T,a,b,s,F,t,h⟩
  exact letI := a; letI := b; (Push.of s ⋙q Push.lift s F t h.down) = F
/-- a wide subquiver -/
abbrev JBQuiverTotalEdges : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; WideSubquiver V
noncomputable abbrev JBQuiverTotalEdgesProperty (x : JBQuiverTotalEdges) : Prop := by
  rcases x with ⟨V,a,H⟩
  exact letI := a; wideSubquiverEquivSetTotal.symm (wideSubquiverEquivSetTotal H) = H
end JBQuiverPushMapsModels
section JBForgettingEdgeDirectionsModels
open Quiver
/-- a wide subquiver of a symmetrization and an original edge -/
abbrev JBQuiverWideOrientations : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; WideSubquiver (Symmetrify V) × Σ i : V, Σ j : V, i ⟶ j
noncomputable abbrev JBQuiverWideOrientationsProperty (x : JBQuiverWideOrientations) : Prop := by
  rcases x with ⟨V,a,H,i,j,e⟩
  exact letI := a; e ∈ wideSubquiverSymmetrify H i j ↔ Quiver.Hom.toPos e ∈ H i j ∨ Quiver.Hom.toNeg e ∈ H j i
/-- a map of reflexive quivers -/
abbrev JBQuiverReflexiveUnit : Type _ := Σ V : Type, Σ W : Type, Σ a : CategoryTheory.ReflQuiver.{0} V, Σ b : CategoryTheory.ReflQuiver.{0} W, letI := a; letI := b; CategoryTheory.ReflPrefunctor V W
noncomputable abbrev JBQuiverReflexiveUnitProperty (x : JBQuiverReflexiveUnit) : Prop := by
  rcases x with ⟨V,W,a,b,F⟩
  exact letI := a; letI := b; CategoryTheory.ReflPrefunctor.comp F (CategoryTheory.ReflPrefunctor.id W) = F
end JBForgettingEdgeDirectionsModels
section JBSymmetricQuiverStarsModels
open Quiver
/-- an outgoing arrow of the symmetrized quiver -/
abbrev JBQuiverSymmetricStar : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ i : V, Quiver.Star (Symmetrify.of.obj i)
noncomputable abbrev JBQuiverSymmetricStarProperty (x : JBQuiverSymmetricStar) : Prop := by
  rcases x with ⟨V,a,i,e⟩
  exact letI := a; let E := symmetrifyStar i; E.symm (E e) = e
/-- an incoming arrow of the symmetrized quiver -/
abbrev JBQuiverSymmetricCostar : Type _ := Σ V : Type, Σ a : Quiver.{0} V, letI := a; Σ i : V, Quiver.Costar (Symmetrify.of.obj i)
noncomputable abbrev JBQuiverSymmetricCostarProperty (x : JBQuiverSymmetricCostar) : Prop := by
  rcases x with ⟨V,a,i,e⟩
  exact letI := a; let E := symmetrifyCostar i; E.symm (E e) = e
end JBSymmetricQuiverStarsModels
section JBSymmetricQuiverMapsModels
open Quiver
/-- a quiver map and a forward arrow -/
abbrev JBSymmetricForwardMap : Type _ := Σ V : Type, Σ W : Type, Σ a : Quiver.{0} V, Σ b : Quiver.{0} W, letI := a; letI := b; (V ⥤q W) × Σ i : V, Σ j : V, i ⟶ j
noncomputable abbrev JBSymmetricForwardMapProperty (x : JBSymmetricForwardMap) : Prop := by
  rcases x with ⟨V,W,a,b,F,i,j,e⟩
  exact letI := a; letI := b; F.symmetrify.map (Symmetrify.of.map e) = Symmetrify.of.map (F.map e)
/-- a quiver map into a quiver with reversal and an original edge -/
abbrev JBSymmetricBackwardMap : Type _ := Σ V : Type, Σ W : Type, Σ a : Quiver.{0} V, Σ b : Quiver.{0} W, letI := a; letI := b; HasReverse W × (V ⥤q W) × Σ i : V, Σ j : V, i ⟶ j
noncomputable abbrev JBSymmetricBackwardMapProperty (x : JBSymmetricBackwardMap) : Prop := by
  rcases x with ⟨V,W,a,b,h,F,i,j,e⟩
  exact letI := a; letI := b; letI := h; (Symmetrify.lift F).map (X := Symmetrify.of.obj j) (Y := Symmetrify.of.obj i) (.inr e) = Quiver.reverse (F.map e)
end JBSymmetricQuiverMapsModels
section JBSchreierGraphLabelsModels
open Quiver
/-- an outgoing edge of a Schreier graph of a group action -/
abbrev JBSchreierStar : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ a : MulAction G V, letI := a; Σ S : Type, Σ u : S → G, Σ x : SchreierGraph V u, Quiver.Star x
noncomputable abbrev JBSchreierStarProperty (x : JBSchreierStar) : Prop := by
  rcases x with ⟨G,g,V,a,S,u,x,e⟩
  exact letI := g; letI := a; (SchreierGraph.labellingStarEquiv u x).symm ((SchreierGraph.labelling V u).star x e) = e
/-- an incoming edge of a Schreier graph of a group action -/
abbrev JBSchreierCostar : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ a : MulAction G V, letI := a; Σ S : Type, Σ u : S → G, Σ x : SchreierGraph V u, Quiver.Costar x
noncomputable abbrev JBSchreierCostarProperty (x : JBSchreierCostar) : Prop := by
  rcases x with ⟨G,g,V,a,S,u,x,e⟩
  exact letI := g; letI := a; (SchreierGraph.labellingCostarEquiv u x).symm ((SchreierGraph.labelling V u).costar x e) = e
end JBSchreierGraphLabelsModels
section JBSchreierGraphWordsModels
open Quiver
/-- a vertex of a group action equipped with a family of labels -/
abbrev JBSchreierVertex : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ a : MulAction G V, letI := a; Σ S : Type, Σ _u : S → G, V
noncomputable abbrev JBSchreierVertexProperty (x : JBSchreierVertex) : Prop := by
  rcases x with ⟨G,g,V,a,S,u,x⟩
  exact letI := g; letI := a; (SchreierGraph.equiv V u).symm (SchreierGraph.equiv V u x) = x
/-- two signed words on a family of group elements -/
abbrev JBSchreierWord : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ S : Type, (S → G) × List (S × Bool) × List (S × Bool)
noncomputable abbrev JBSchreierWordProperty (x : JBSchreierWord) : Prop := by
  rcases x with ⟨G,g,S,u,p,q⟩
  exact letI := g; SchreierGraph.evalWord u (p ++ q) = SchreierGraph.evalWord u p * SchreierGraph.evalWord u q
/-- a starting vertex and a signed word in a Schreier graph -/
abbrev JBSchreierEndpoint : Type _ := Σ G : Type, Σ g : Group G, letI := g; Σ V : Type, Σ a : MulAction G V, letI := a; Σ S : Type, Σ u : S → G, SchreierGraph V u × List (S × Bool)
noncomputable abbrev JBSchreierEndpointProperty (x : JBSchreierEndpoint) : Prop := by
  rcases x with ⟨G,g,V,a,S,u,x,w⟩
  exact letI := g; letI := a; (SchreierGraph.pathFromWord u x w).end = Symmetrify.of.obj (SchreierGraph.evalWord u w • x)
end JBSchreierGraphWordsModels
/-- a composition and a position in the interval it partitions -/
abbrev JBCompositionPosition : Type _ := Σ n : ℕ, Composition n × Fin n
noncomputable abbrev JBCompositionPositionProperty (x : JBCompositionPosition) : Prop := by
  rcases x with ⟨n,c,j⟩
  exact c.embedding (c.index j) (c.invEmbedding j) = j
/-- a composition and a position in the interval it partitions -/
abbrev JBCompositionTotalPosition : Type _ := Σ n : ℕ, Composition n × Fin n
noncomputable abbrev JBCompositionTotalPositionProperty (x : JBCompositionTotalPosition) : Prop := by
  rcases x with ⟨n,c,j⟩
  exact c.blocksFinEquiv (c.blocksFinEquiv.symm j) = j
/-- a composition of a natural number -/
abbrev JBCompositionFirstBoundary : Type _ := Σ n : ℕ, Composition n
noncomputable abbrev JBCompositionFirstBoundaryProperty (x : JBCompositionFirstBoundary) : Prop := by
  rcases x with ⟨n,c⟩
  exact c.boundary 0 = 0
/-- a composition given by its boundary set -/
abbrev JBCompositionLastBoundary : Type _ := Σ n : ℕ, CompositionAsSet n
noncomputable abbrev JBCompositionLastBoundaryProperty (x : JBCompositionLastBoundary) : Prop := by
  rcases x with ⟨n,c⟩
  exact c.boundary ⟨c.length, c.length_lt_card_boundaries⟩ = Fin.last n
/-- a composition presented by block sizes -/
abbrev JBCompositionSetConversion : Type _ := Σ n : ℕ, Composition n
noncomputable abbrev JBCompositionSetConversionProperty (x : JBCompositionSetConversion) : Prop := by
  rcases x with ⟨n,c⟩
  exact c.toCompositionAsSet.blocks = c.blocks
/-- a composition presented by boundaries -/
abbrev JBCompositionBlockConversion : Type _ := Σ n : ℕ, CompositionAsSet n
noncomputable abbrev JBCompositionBlockConversionProperty (x : JBCompositionBlockConversion) : Prop := by
  rcases x with ⟨n,c⟩
  exact c.toComposition.length = c.length
/-- a list and a composition of its length -/
abbrev JBCompositionSplitSizes : Type _ := Σ A : Type, Σ l : List A, Composition l.length
noncomputable abbrev JBCompositionSplitSizesProperty (x : JBCompositionSplitSizes) : Prop := by
  rcases x with ⟨A,l,c⟩
  exact (l.splitWrtComposition c).map List.length = c.blocks
/-- a composition and an equality of its total size with another number -/
abbrev JBCompositionTransport : Type _ := Σ m : ℕ, Σ n : ℕ, Composition m × PLift (m = n)
noncomputable abbrev JBCompositionTransportProperty (x : JBCompositionTransport) : Prop := by
  rcases x with ⟨m,n,c,h⟩
  exact HEq (c.cast h.down) c
/-- a marked block in a boundary set composition -/
abbrev JBCompositionInterval : Type _ := Σ n : ℕ, Σ c : CompositionAsSet n, Fin c.length
noncomputable abbrev JBCompositionIntervalProperty (x : JBCompositionInterval) : Prop := by
  rcases x with ⟨n,c,i⟩
  exact 0 < c.blocksFun i
/-- a composition presented by its boundary set -/
abbrev JBCompositionInterior : Type _ := Σ n : ℕ, CompositionAsSet n
noncomputable abbrev JBCompositionInteriorProperty (x : JBCompositionInterior) : Prop := by
  rcases x with ⟨n,c⟩
  exact (compositionAsSetEquiv n).symm (compositionAsSetEquiv n c) = c
/-- an integer partition -/
abbrev JBPartitionDiagramSize : Type _ := Σ n : ℕ, Nat.Partition n
noncomputable abbrev JBPartitionDiagramSizeProperty (x : JBPartitionDiagramSize) : Prop := by
  rcases x with ⟨n,p⟩
  exact (YoungDiagram.ofPartition p).card = n
/-- a Young diagram -/
abbrev JBDiagramPartitionRecovery : Type _ := YoungDiagram
noncomputable abbrev JBDiagramPartitionRecoveryProperty (x : JBDiagramPartitionRecovery) : Prop := by
  let D := x
  exact YoungDiagram.ofPartition (D.toPartition rfl) = D
/-- a partition of the specified number of boxes -/
abbrev JBPartitionDiagramEquiv : Type _ := Σ n : ℕ, Nat.Partition n
noncomputable abbrev JBPartitionDiagramEquivProperty (x : JBPartitionDiagramEquiv) : Prop := by
  rcases x with ⟨n,p⟩
  exact YoungDiagram.equivPartition (YoungDiagram.equivPartition.symm p) = p
/-- a multiset of nonnegative summands with prescribed sum and a nonzero part size -/
abbrev JBPartitionPositiveCount : Type _ := Σ n : ℕ, Σ l : Multiset ℕ, PLift (l.sum = n) × {i : ℕ // i ≠ 0}
noncomputable abbrev JBPartitionPositiveCountProperty (x : JBPartitionPositiveCount) : Prop := by
  rcases x with ⟨n,l,h,i,p⟩
  exact (Nat.Partition.ofSums n l h.down).parts.count i = l.count i
/-- a multiset of nonnegative summands -/
abbrev JBPartitionTotalSum : Type _ := Multiset ℕ
noncomputable abbrev JBPartitionTotalSumProperty (x : JBPartitionTotalSum) : Prop := by
  let l := x
  exact (Nat.Partition.ofMultiset l).parts.sum = l.sum
/-- two partitions of the same integer -/
abbrev JBPartitionWeightVector : Type _ := Σ n : ℕ, Nat.Partition n × Nat.Partition n
noncomputable abbrev JBPartitionWeightVectorProperty (x : JBPartitionWeightVector) : Prop := by
  rcases x with ⟨n,p,q⟩
  exact p.toFinsuppAntidiag = q.toFinsuppAntidiag → p = q
/-- a multiset of fixed size and a bijective relabelling of its alphabet -/
abbrev JBPartitionShapeMap : Type _ := Σ n : ℕ, Σ A : Type, Σ B : Type, Σ _a : DecidableEq A, Σ _b : DecidableEq B, (A ≃ B) × Sym A n
noncomputable abbrev JBPartitionShapeMapProperty (x : JBPartitionShapeMap) : Prop := by
  rcases x with ⟨n,A,B,a,b,e,s⟩
  exact letI := a; letI := b; Nat.Partition.ofSym (s.map e) = Nat.Partition.ofSym s
/-- a multiset with prescribed multiplicity partition and a bijection of alphabets -/
abbrev JBPartitionShapeRecovery : Type _ := Σ n : ℕ, Σ A : Type, Σ B : Type, Σ a : DecidableEq A, Σ _b : DecidableEq B, letI := a; (A ≃ B) × Σ p : Nat.Partition n, {s : Sym A n // Nat.Partition.ofSym s = p}
noncomputable abbrev JBPartitionShapeRecoveryProperty (x : JBPartitionShapeRecovery) : Prop := by
  rcases x with ⟨n,A,B,a,b,e,p,s⟩
  exact letI := a; letI := b; let E := Nat.Partition.ofSymShapeEquiv p e; E.symm (E s) = s
/-- a partition with a specified positive part -/
abbrev JBPartitionDeletion : Type _ := Σ n : ℕ, Σ i : ℕ, PLift (1 ≤ i) × PLift (i ≤ n) × {p : Nat.Partition n // i ∈ p.parts}
noncomputable abbrev JBPartitionDeletionProperty (x : JBPartitionDeletion) : Prop := by
  rcases x with ⟨n,i,h,k,p⟩
  exact let E := Nat.Partition.partitionWithPartEquiv h.down k.down; E.symm (E p) = p
/-- a Dyck word cut at a balanced prefix -/
abbrev JBDyckCut : Type _ := Σ p : DyckWord, Σ i : ℕ, PLift ((p.toList.take i).count DyckStep.U = (p.toList.take i).count DyckStep.D)
noncomputable abbrev JBDyckCutProperty (x : JBDyckCut) : Prop := by
  rcases x with ⟨p,i,h⟩
  exact p.take i h.down + p.drop i h.down = p
/-- the initial index of the enumeration of Dyck steps -/
abbrev JBDyckInitialStep : Type _ := {i : ℕ // i = 0}
noncomputable abbrev JBDyckInitialStepProperty (x : JBDyckInitialStep) : Prop := by
  let i := x.val
  exact DyckStep.ofNat i = DyckStep.U ∧ instInhabitedDyckStep.default = DyckStep.U
/-- a composition of an integer into positive parts -/
abbrev JBCompositionCountSingleAppend : Type _ := Σ n : ℕ, Composition n
noncomputable abbrev JBCompositionCountSingleAppendProperty (x : JBCompositionCountSingleAppend) : Prop := by
  rcases x with ⟨n,c⟩
  exact (Composition.recOnSingleAppend (motive := fun _ c => {a : ℕ // a = c.length}) c ⟨0,rfl⟩ (fun _ _ _ a => ⟨a.val + 1, by rw [a.property]; simp [Composition.length, Composition.append, Composition.single]⟩)).val = c.length
/-- a composition of an integer into positive parts -/
abbrev JBCompositionCountAppendSingle : Type _ := Σ n : ℕ, Composition n
noncomputable abbrev JBCompositionCountAppendSingleProperty (x : JBCompositionCountAppendSingle) : Prop := by
  rcases x with ⟨n,c⟩
  exact (Composition.recOnAppendSingle (motive := fun _ c => {a : ℕ // a = c.length}) c ⟨0,rfl⟩ (fun _ _ _ a => ⟨a.val + 1, by rw [a.property]; simp [Composition.length, Composition.append, Composition.single]⟩)).val = c.length
section JBGraphVertexRelabellingsModels
open SimpleGraph
/-- a simple graph with a marked vertex and a bijective relabelling -/
abbrev JBGraphMapRelabel : Type _ := Σ V : Type, Σ W : Type, (V ≃ W) × SimpleGraph V × V
noncomputable abbrev JBGraphMapRelabelProperty (x : JBGraphMapRelabel) : Prop := by
  rcases x with ⟨V,W,f,G,x⟩
  exact SimpleGraph.Iso.map f G x = f x
/-- a simple graph and a marked vertex of its pullback by a bijection -/
abbrev JBGraphComapRelabel : Type _ := Σ V : Type, Σ W : Type, (V ≃ W) × SimpleGraph W × V
noncomputable abbrev JBGraphComapRelabelProperty (x : JBGraphComapRelabel) : Prop := by
  rcases x with ⟨V,W,f,G,x⟩
  exact SimpleGraph.Iso.comap f G x = f x
/-- an inclusion of vertex types and a marked source vertex -/
abbrev JBCompleteGraphLabel : Type _ := Σ V : Type, Σ W : Type, (V ↪ W) × V
noncomputable abbrev JBCompleteGraphLabelProperty (x : JBCompleteGraphLabel) : Prop := by
  rcases x with ⟨V,W,f,x⟩
  exact SimpleGraph.Embedding.completeGraph f x = f x
end JBGraphVertexRelabellingsModels
section JBInducedGraphRestrictionsModels
open SimpleGraph
/-- a graph homomorphism mapping one vertex set into another and a marked source vertex -/
abbrev JBInducedGraphArrow : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, Σ s : Set V, Σ t : Set W, Σ f : G →g H, PLift (Set.MapsTo f s t) × s
noncomputable abbrev JBInducedGraphArrowProperty (x : JBInducedGraphArrow) : Prop := by
  rcases x with ⟨V,W,G,H,s,t,f,h,x⟩
  exact (induceHom f h.down x).val = f x.val
/-- a graph isomorphism inducing a bijection of marked subsets and a vertex in the first -/
abbrev JBInducedGraphIso : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, Σ s : Set V, Σ t : Set W, Σ f : G ≃g H, PLift (Set.BijOn f s t) × s
noncomputable abbrev JBInducedGraphIsoProperty (x : JBInducedGraphIso) : Prop := by
  rcases x with ⟨V,W,G,H,s,t,f,h,x⟩
  exact (SimpleGraph.Iso.induce f h.down x).val = f x.val
/-- a graph with nested vertex sets and a vertex in the smaller set -/
abbrev JBInducedGraphInclusion : Type _ := Σ V : Type, SimpleGraph V × Σ s : Set V, Σ t : Set V, PLift (s ⊆ t) × s
noncomputable abbrev JBInducedGraphInclusionProperty (x : JBInducedGraphInclusion) : Prop := by
  rcases x with ⟨V,G,s,t,h,x⟩
  exact (G.induceHomOfLE h.down x).val = x.val
end JBInducedGraphRestrictionsModels
section JBWalkEdgeRemovalModels
open SimpleGraph
/-- a walk disjoint from a specified set of edges -/
abbrev JBWalkDeleteMany : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, Σ p : G.Walk i j, Σ s : Set (Sym2 V), PLift (∀ e, e ∈ p.edges → e ∉ s)
noncomputable abbrev JBWalkDeleteManyProperty (x : JBWalkDeleteMany) : Prop := by
  rcases x with ⟨V,G,i,j,p,s,h⟩
  exact (p.toDeleteEdges s h.down).mapLe (G.deleteEdges_le s) = p
/-- a walk and a single edge outside it -/
abbrev JBWalkDeleteOne : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, Σ p : G.Walk i j, Σ e : Sym2 V, PLift (e ∉ p.edges)
noncomputable abbrev JBWalkDeleteOneProperty (x : JBWalkDeleteOne) : Prop := by
  rcases x with ⟨V,G,i,j,p,e,h⟩
  exact (p.toDeleteEdge e h.down).mapLe (G.deleteEdges_le {e}) = p
end JBWalkEdgeRemovalModels
section JBGraphWalkRestrictionsModels
open SimpleGraph
/-- a walk in a simple graph -/
abbrev JBWalkInSupport : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, G.Walk i j
noncomputable abbrev JBWalkInSupportProperty (x : JBWalkInSupport) : Prop := by
  rcases x with ⟨V,G,i,j,p⟩
  exact p.mapToSubgraph.map p.toSubgraph.hom = p
/-- a walk and a set containing every vertex on the walk -/
abbrev JBWalkInduced : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, Σ p : G.Walk i j, Σ s : Set V, PLift (∀ x ∈ p.support, x ∈ s)
noncomputable abbrev JBWalkInducedProperty (x : JBWalkInduced) : Prop := by
  rcases x with ⟨V,G,i,j,p,s,h⟩
  exact (p.induce s h.down).map (SimpleGraph.Embedding.induce _).toHom = p
/-- the excess of a cycle size over three -/
abbrev JBCycleGraphClosed : Type _ := ℕ
noncomputable abbrev JBCycleGraphClosedProperty (x : JBCycleGraphClosed) : Prop := by
  let n := x
  exact (cycleGraph.cycle n).IsCycle
end JBGraphWalkRestrictionsModels
section JBSubgraphVertexSetsModels
open SimpleGraph
/-- a graph homomorphism and a subgraph of its target -/
abbrev JBGraphPullbackVertices : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, (G →g H) × H.Subgraph
noncomputable abbrev JBGraphPullbackVerticesProperty (x : JBGraphPullbackVertices) : Prop := by
  rcases x with ⟨V,W,G,H,f,K⟩
  exact (SimpleGraph.Subgraph.comap f K).verts = f ⁻¹' K.verts
/-- two nested subgraphs -/
abbrev JBGraphSubInclusion : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ H : G.Subgraph, Σ K : G.Subgraph, PLift (H ≤ K)
noncomputable abbrev JBGraphSubInclusionProperty (x : JBGraphSubInclusion) : Prop := by
  rcases x with ⟨V,G,H,K,h⟩
  exact Function.Injective (SimpleGraph.Subgraph.inclusion h.down)
/-- a subgraph and a marked vertex of a subset of its vertices -/
abbrev JBSubgraphInduceIso : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ H : G.Subgraph, Σ s : Set V, PLift (s ⊆ H.verts) × s
noncomputable abbrev JBSubgraphInduceIsoProperty (x : JBSubgraphInduceIso) : Prop := by
  rcases x with ⟨V,G,H,s,h,x⟩
  exact let E := H.coeInduceIso s h.down; E.symm (E x) = x
end JBSubgraphVertexSetsModels
section JBGraphCopyRestrictionsModels
open SimpleGraph
/-- an induced graph and a marked vertex -/
abbrev JBCopyInducedGraph : Type _ := Σ V : Type, SimpleGraph V × Σ s : Set V, s
noncomputable abbrev JBCopyInducedGraphProperty (x : JBCopyInducedGraph) : Prop := by
  rcases x with ⟨V,G,s,x⟩
  exact SimpleGraph.Copy.induce G s x = x.val
/-- a graph with an embedding of the vertices of an edgeless graph and a marked vertex -/
abbrev JBCopyEmptyEdges : Type _ := Σ V : Type, Σ W : Type, SimpleGraph V × (W ↪ V) × W
noncomputable abbrev JBCopyEmptyEdgesProperty (x : JBCopyEmptyEdges) : Prop := by
  rcases x with ⟨V,W,G,f,x⟩
  exact SimpleGraph.Copy.bot (G := G) f x = f x
/-- a graph copy with a subgraph in its source and a marked vertex -/
abbrev JBCopySubgraphImage : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, SimpleGraph.Copy H G × Σ K : H.Subgraph, K.verts
noncomputable abbrev JBCopySubgraphImageProperty (x : JBCopySubgraphImage) : Prop := by
  rcases x with ⟨V,W,G,H,f,K,x⟩
  exact let E := f.isoSubgraphMap K; E.symm (E x) = x
end JBGraphCopyRestrictionsModels
section JBFiniteGraphRestrictionsModels
open SimpleGraph
/-- two adjacent vertices of a simple graph -/
abbrev JBFiniteEdgeEndpoints : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, PLift (G.Adj i j)
noncomputable abbrev JBFiniteEdgeEndpointsProperty (x : JBFiniteEdgeEndpoints) : Prop := by
  rcases x with ⟨V,G,i,j,h⟩
  exact singletonFinsubgraph i ≤ finsubgraphOfAdj h.down ∧ singletonFinsubgraph j ≤ finsubgraphOfAdj h.down
/-- a homomorphism on a finite subgraph -/
abbrev JBFiniteHomRestrict : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, Σ K : G.Finsubgraph, FinsubgraphHom K H
noncomputable abbrev JBFiniteHomRestrictProperty (x : JBFiniteHomRestrict) : Prop := by
  rcases x with ⟨V,W,G,H,K,f⟩
  exact FinsubgraphHom.restrict (le_refl K) f = f
/-- a target graph and a finite subgraph of a source graph -/
abbrev JBFiniteHomFunctor : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, SimpleGraph W × G.Finsubgraph
noncomputable abbrev JBFiniteHomFunctorProperty (x : JBFiniteHomFunctor) : Prop := by
  rcases x with ⟨V,W,G,H,K⟩
  exact (finsubgraphHomFunctor G H).obj (Opposite.op K) = FinsubgraphHom K H
end JBFiniteGraphRestrictionsModels
section JBGraphComponentFunctionsModels
open SimpleGraph
/-- a function constant along paths and a chosen vertex -/
abbrev JBGraphComponentLift : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ A : Type, Σ f : V → A, PLift (∀ i j : V, ∀ p : G.Walk i j, p.IsPath → f i = f j) × V
noncomputable abbrev JBGraphComponentLiftProperty (x : JBGraphComponentLift) : Prop := by
  rcases x with ⟨V,G,A,f,h,x⟩
  exact SimpleGraph.ConnectedComponent.lift f h.down (G.connectedComponentMk x) = f x
/-- a connected component of a graph -/
abbrev JBGraphComponentSubgraph : Type _ := Σ V : Type, Σ G : SimpleGraph V, G.ConnectedComponent
noncomputable abbrev JBGraphComponentSubgraphProperty (x : JBGraphComponentSubgraph) : Prop := by
  rcases x with ⟨V,G,C⟩
  exact C.toSubgraph.coe = C.toSimpleGraph
/-- a graph isomorphism and a marked point in a component of the source -/
abbrev JBGraphComponentTransport : Type _ := Σ V : Type, Σ W : Type, Σ G : SimpleGraph V, Σ H : SimpleGraph W, (G ≃g H) × Σ C : G.ConnectedComponent, C.supp
noncomputable abbrev JBGraphComponentTransportProperty (x : JBGraphComponentTransport) : Prop := by
  rcases x with ⟨V,W,G,H,f,C,x⟩
  exact let E := SimpleGraph.ConnectedComponent.isoEquivSupp f C; E.symm (E x) = x
end JBGraphComponentFunctionsModels
section JBGraphWalkLengthsModels
open SimpleGraph
/-- two walks with a common initial vertex -/
abbrev JBWalkReverseJoin : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, Σ k : V, G.Walk i j × G.Walk i k
noncomputable abbrev JBWalkReverseJoinProperty (x : JBWalkReverseJoin) : Prop := by
  rcases x with ⟨V,G,i,j,k,p,q⟩
  exact (p.reverseAux q).length = p.length + q.length
/-- an initial edge and a walk from its target -/
abbrev JBWalkExplicitCons : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, Σ k : V, PLift (G.Adj i j) × G.Walk j k
noncomputable abbrev JBWalkExplicitConsProperty (x : JBWalkExplicitCons) : Prop := by
  rcases x with ⟨V,G,i,j,k,h,p⟩
  exact (SimpleGraph.Walk.cons' i j k h.down p).length = p.length + 1
/-- a graph with a starting vertex -/
abbrev JBWalkExplicitNil : Type _ := Σ V : Type, SimpleGraph V × V
noncomputable abbrev JBWalkExplicitNilProperty (x : JBWalkExplicitNil) : Prop := by
  rcases x with ⟨V,G,i⟩
  exact (SimpleGraph.Walk.nil' (G := G) i).length = 0
end JBGraphWalkLengthsModels
section JBWalkRecursiveCountsModels
open SimpleGraph
/-- a walk in a simple graph -/
abbrev JBWalkRecursiveconcatRec : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, G.Walk i j
noncomputable abbrev JBWalkRecursiveconcatRecProperty (x : JBWalkRecursiveconcatRec) : Prop := by
  rcases x with ⟨V,G,i,j,p⟩
  exact (SimpleGraph.Walk.concatRec (motive := fun _ _ p => {n : ℕ // n = p.length}) ⟨0,rfl⟩ (fun _ _ a => ⟨a.val + 1, by rw [a.property, SimpleGraph.Walk.length_concat]⟩) p).val = p.length
/-- a walk in a simple graph -/
abbrev JBWalkRecursiveconcatRecAux : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, G.Walk i j
noncomputable abbrev JBWalkRecursiveconcatRecAuxProperty (x : JBWalkRecursiveconcatRecAux) : Prop := by
  rcases x with ⟨V,G,i,j,p⟩
  exact (SimpleGraph.Walk.concatRecAux (motive := fun _ _ p => {n : ℕ // n = p.length}) ⟨0,rfl⟩ (fun _ _ a => ⟨a.val + 1, by rw [a.property, SimpleGraph.Walk.length_concat]⟩) p).val = p.reverse.length
end JBWalkRecursiveCountsModels
section JBGraphWalkEndpointsModels
open SimpleGraph
/-- a nonempty walk in a simple graph -/
abbrev JBWalkFirstStep : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ i : V, Σ j : V, Σ p : G.Walk i j, PLift (¬ p.Nil)
noncomputable abbrev JBWalkFirstStepProperty (x : JBWalkFirstStep) : Prop := by
  rcases x with ⟨V,G,i,j,p,h⟩
  exact SimpleGraph.Walk.notNilRec (motive := fun _ _ => ℕ) (fun _ q => q.length + 1) p h.down = p.length
/-- a graph on a subset of a vertex type and a marked vertex -/
abbrev JBSpanningGraphVertex : Type _ := Σ V : Type, Σ s : Set V, SimpleGraph s × s
noncomputable abbrev JBSpanningGraphVertexProperty (x : JBSpanningGraphVertex) : Prop := by
  rcases x with ⟨V,s,G,x⟩
  exact SimpleGraph.Embedding.spanningCoe G x = x.val
end JBGraphWalkEndpointsModels
section JBSubmatrixGraphMapsModels
open SimpleGraph
/-- a natural adjacency matrix with an index function and a marked new index -/
abbrev JBAdjacencySubmatrixHom : Type _ := Σ V : Type, Σ W : Type, Σ A : Matrix V V ℕ, PLift A.IsAdjMatrix × (W → V) × W
noncomputable abbrev JBAdjacencySubmatrixHomProperty (x : JBAdjacencySubmatrixHom) : Prop := by
  rcases x with ⟨V,W,A,h,f,x⟩
  exact Matrix.IsAdjMatrix.toGraphSubmatrixHom A h.down f x = f x
/-- a natural adjacency matrix with an injective index map and a marked new index -/
abbrev JBAdjacencySubmatrixEmbedding : Type _ := Σ V : Type, Σ W : Type, Σ A : Matrix V V ℕ, PLift A.IsAdjMatrix × (W ↪ V) × W
noncomputable abbrev JBAdjacencySubmatrixEmbeddingProperty (x : JBAdjacencySubmatrixEmbedding) : Prop := by
  rcases x with ⟨V,W,A,h,f,x⟩
  exact Matrix.IsAdjMatrix.toGraphSubmatrixEmbedding A h.down f x = f x
/-- a natural adjacency matrix with a bijective change of indices and a marked new index -/
abbrev JBAdjacencyReindexIso : Type _ := Σ V : Type, Σ W : Type, Σ A : Matrix V V ℕ, PLift A.IsAdjMatrix × (V ≃ W) × W
noncomputable abbrev JBAdjacencyReindexIsoProperty (x : JBAdjacencyReindexIso) : Prop := by
  rcases x with ⟨V,W,A,h,f,x⟩
  exact Matrix.IsAdjMatrix.toGraphReindexIso A h.down f x = f.symm x
end JBSubmatrixGraphMapsModels
section JBGraphProductDistributionsModels
open SimpleGraph
/-- three graphs and a vertex of the product with the disjoint sum in the second factor -/
abbrev JBGraphDistribution0 : Type _ := Σ V : Type, Σ W : Type, Σ T : Type, SimpleGraph V × SimpleGraph W × SimpleGraph T × (V × (W ⊕ T))
noncomputable abbrev JBGraphDistribution0Property (x : JBGraphDistribution0) : Prop := by
  rcases x with ⟨V,W,T,G,H,K,x⟩
  exact let E := SimpleGraph.Iso.boxProdSumDistrib G H K; E.symm (E x) = x
/-- three graphs and a vertex of the product with the disjoint sum in the first factor -/
abbrev JBGraphDistribution1 : Type _ := Σ V : Type, Σ W : Type, Σ T : Type, SimpleGraph V × SimpleGraph W × SimpleGraph T × ((V ⊕ W) × T)
noncomputable abbrev JBGraphDistribution1Property (x : JBGraphDistribution1) : Prop := by
  rcases x with ⟨V,W,T,G,H,K,x⟩
  exact let E := SimpleGraph.Iso.sumBoxProdDistrib G H K; E.symm (E x) = x
end JBGraphProductDistributionsModels
section JBGraphAdjacencyLabelsModels
open SimpleGraph
/-- a graph with decidable adjacency -/
abbrev JBAdjacencyLabelling : Type _ := Σ V : Type, Σ G : SimpleGraph V, DecidableRel G.Adj
noncomputable abbrev JBAdjacencyLabellingProperty (x : JBAdjacencyLabelling) : Prop := by
  rcases x with ⟨V,G,h⟩
  exact letI := h; G.toTopEdgeLabeling.labelGraph 1 = G
/-- an edge labelling of a complete graph, an injection and two distinct vertices in its domain -/
abbrev JBEdgeLabelRestriction : Type _ := Σ V : Type, Σ W : Type, Σ A : Type, TopEdgeLabeling V A × (W ↪ V) × Σ x : W, Σ y : W, PLift (x ≠ y)
noncomputable abbrev JBEdgeLabelRestrictionProperty (x : JBEdgeLabelRestriction) : Prop := by
  rcases x with ⟨V,W,A,C,f,x,y,h⟩
  exact (TopEdgeLabeling.pullback C f).get x y h.down = C.get (f x) (f y) (f.injective.ne h.down)
end JBGraphAdjacencyLabelsModels
section JBGraphEndSectionsModels
open SimpleGraph CategoryTheory
/-- an end of a graph and two finite vertex sets ordered by reverse inclusion -/
abbrev JBGraphEndSection : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ _s : G.end, Σ K : (Finset V)ᵒᵖ, Σ L : (Finset V)ᵒᵖ, L ⟶ K
noncomputable abbrev JBGraphEndSectionProperty (x : JBGraphEndSection) : Prop := by
  rcases x with ⟨V,G,s,K,L,h⟩
  exact G.componentComplFunctor.map h (s.val L) = s.val K
end JBGraphEndSectionsModels
section JBGraphRegularityThresholdsModels
open SimpleGraph
/-- a partition of a finite vertex set and two ordered density thresholds -/
abbrev JBGraphSparsePairs : Type _ := Σ V : Type, Σ d : DecidableEq V, letI := d; Σ G : SimpleGraph V, DecidableRel G.Adj × Σ s : Finset V, Finpartition s × Σ ε : ℚ, Σ δ : ℚ, PLift (ε ≤ δ)
noncomputable abbrev JBGraphSparsePairsProperty (x : JBGraphSparsePairs) : Prop := by
  rcases x with ⟨V,d,G,a,s,P,e,r,h⟩
  exact letI := d; letI := a; P.sparsePairs G e ⊆ P.sparsePairs G r
/-- a partition of a finite vertex set and two ordered regularity tolerances -/
abbrev JBGraphUniformPairs : Type _ := Σ V : Type, Σ d : DecidableEq V, letI := d; Σ G : SimpleGraph V, DecidableRel G.Adj × Σ s : Finset V, Finpartition s × Σ ε : ℚ, Σ δ : ℚ, PLift (ε ≤ δ)
noncomputable abbrev JBGraphUniformPairsProperty (x : JBGraphUniformPairs) : Prop := by
  rcases x with ⟨V,d,G,a,s,P,e,r,h⟩
  exact letI := d; letI := a; P.nonUniforms G r ⊆ P.nonUniforms G e
/-- a graph with a partition and two rational regularity parameters -/
abbrev JBGraphRegularityReduced : Type _ := Σ V : Type, Σ d : DecidableEq V, letI := d; Σ G : SimpleGraph V, DecidableRel G.Adj × Σ s : Finset V, Finpartition s × ℚ × ℚ
noncomputable abbrev JBGraphRegularityReducedProperty (x : JBGraphRegularityReduced) : Prop := by
  rcases x with ⟨V,d,G,a,s,P,e,r⟩
  exact letI := d; letI := a; G.regularityReduced P e r ≤ G
end JBGraphRegularityThresholdsModels
section JBRegularityPartitionSizesModels
open SimpleGraph
/-- a finite partition and a size decomposition into parts of two consecutive sizes -/
abbrev JBEquitabiliseParts : Type _ := Σ V : Type, Σ d : DecidableEq V, letI := d; Σ s : Finset V, Finpartition s × Σ m : ℕ, Σ a : ℕ, Σ b : ℕ, PLift (a * m + b * (m + 1) = s.card)
noncomputable abbrev JBEquitabilisePartsProperty (x : JBEquitabiliseParts) : Prop := by
  rcases x with ⟨V,d,s,P,m,a,b,h⟩
  exact letI := d; (P.equitabilise h.down).IsEquipartition
/-- a partition, a graph, a rational tolerance and a finite vertex set -/
abbrev JBNonuniformWitnesses : Type _ := Σ V : Type, Σ d : DecidableEq V, letI := d; Σ s : Finset V, Finpartition s × Σ G : SimpleGraph V, DecidableRel G.Adj × ℚ × Finset V
noncomputable abbrev JBNonuniformWitnessesProperty (x : JBNonuniformWitnesses) : Prop := by
  rcases x with ⟨V,d,s,P,G,a,e,U⟩
  exact letI := d; letI := a; (P.nonuniformWitnesses G e U).card ≤ P.parts.card
end JBRegularityPartitionSizesModels
section JBGraphRegularityRefinementModels
open SimpleGraph
/-- an equipartition of a finite graph and a real tolerance -/
abbrev JBRegularityIncrement : Type _ := Σ V : Type, Σ v : Fintype V, Σ d : DecidableEq V, letI := v; letI := d; Σ P : Finpartition (Finset.univ : Finset V), PLift P.IsEquipartition × Σ G : SimpleGraph V, DecidableRel G.Adj × ℝ
noncomputable abbrev JBRegularityIncrementProperty (x : JBRegularityIncrement) : Prop := by
  rcases x with ⟨V,v,d,P,h,G,a,e⟩
  exact letI := v; letI := d; letI := a; (SzemerediRegularity.increment h.down G e).IsEquipartition
/-- an equipartition of a finite graph with a real tolerance and a selected part -/
abbrev JBRegularityChunk : Type _ := Σ V : Type, Σ v : Fintype V, Σ d : DecidableEq V, letI := v; letI := d; Σ P : Finpartition (Finset.univ : Finset V), PLift P.IsEquipartition × Σ G : SimpleGraph V, DecidableRel G.Adj × ℝ × {U : Finset V // U ∈ P.parts}
noncomputable abbrev JBRegularityChunkProperty (x : JBRegularityChunk) : Prop := by
  rcases x with ⟨V,v,d,P,h,G,a,e,U⟩
  exact letI := v; letI := d; letI := a; let m := Fintype.card V / SzemerediRegularity.stepBound P.parts.card; ∀ s ∈ (SzemerediRegularity.chunk h.down G e U.property).parts, s.card = m ∨ s.card = m + 1
end JBGraphRegularityRefinementModels
section JBEquipartiteCoordinatesModels
open SimpleGraph
/-- a marked vertex in a complete multipartite graph -/
abbrev JBMultipartiteIso : Type _ := Σ V : Type, Σ G : SimpleGraph V, PLift G.IsCompleteMultipartite × V
noncomputable abbrev JBMultipartiteIsoProperty (x : JBMultipartiteIso) : Prop := by
  rcases x with ⟨V,G,h,x⟩
  exact h.down.iso.symm (h.down.iso x) = x
/-- a marked vertex in a graph with equally sized parts -/
abbrev JBEquipartiteIso0 : Type _ := Σ r : ℕ, Σ t : ℕ, Fin r × Fin t
noncomputable abbrev JBEquipartiteIso0Property (x : JBEquipartiteIso0) : Prop := by
  rcases x with ⟨r,t,x⟩
  exact let E := completeEquipartiteGraph.completeMultipartiteGraph (r := r) (t := t); E.symm (E x) = x
/-- a marked vertex in a graph with equally sized parts -/
abbrev JBEquipartiteIso1 : Type _ := Σ r : ℕ, Σ t : ℕ, Fin r × Fin t
noncomputable abbrev JBEquipartiteIso1Property (x : JBEquipartiteIso1) : Prop := by
  rcases x with ⟨r,t,x⟩
  exact let E := completeEquipartiteGraph.turanGraph (r := r) (t := t); E.symm (E x) = x
end JBEquipartiteCoordinatesModels
/-- Marked automorphism after adjoining a zero. -/
noncomputable abbrev MarkedPointedGroupAuto (G : Type) [Group G] : Type :=
  (WithZero G ≃* WithZero G) × G
noncomputable abbrev PointedGroupRestriction {G : Type} [Group G] (x : MarkedPointedGroupAuto G) : G := MulEquiv.unzero x.1 x.2
noncomputable abbrev PointedGroupUnits {G : Type} [Group G] (x : MarkedPointedGroupAuto G) : G := WithZero.unitsWithZeroEquiv (Units.map x.1.toMonoidHom (WithZero.unitsWithZeroEquiv.symm x.2))
noncomputable abbrev PointedGroupExtended {G : Type} [Group G] (x : MarkedPointedGroupAuto G) : G := MulEquiv.unzero (MulEquiv.withZero (MulEquiv.unzero x.1)) x.2
/-- Element of the unit group enlarged by zero. -/
noncomputable abbrev UnitOrZero (G : Type) [GroupWithZero G] : Type :=
  WithZero Gˣ
noncomputable abbrev RecoveredFromUnits {G : Type} [GroupWithZero G] (x : UnitOrZero G) : G := by classical exact WithZero.withZeroUnitsEquiv x
noncomputable abbrev RecoveryByCases {G : Type} [GroupWithZero G] (x : UnitOrZero G) : G := WithZero.recZeroCoe (motive := fun _ => G) 0 Units.val x
/-- Element of the enlarged unit square. -/
noncomputable abbrev ZeroProductElement (G : Type) [GroupWithZero G] : Type :=
  WithZero (Gˣ × Gˣ)
noncomputable abbrev ZeroProductFirst {G : Type} [GroupWithZero G] (x : ZeroProductElement G) : G := MonoidWithZeroHom.fst G G x
noncomputable abbrev ZeroProductFirstDirect {G : Type} [GroupWithZero G] (x : ZeroProductElement G) : G := WithZero.recZeroCoe (motive := fun _ => G) 0 (fun y => y.1.val) x
noncomputable abbrev ZeroProductSecond {G : Type} [GroupWithZero G] (x : ZeroProductElement G) : G := MonoidWithZeroHom.snd G G x
noncomputable abbrev ZeroProductSecondDirect {G : Type} [GroupWithZero G] (x : ZeroProductElement G) : G := WithZero.recZeroCoe (motive := fun _ => G) 0 (fun y => y.2.val) x
/-- Element of the formal exponential group enlarged by zero. -/
noncomputable abbrev FormalPowerOrZero (G : Type) [AddGroup G] : Type :=
  WithZero (Multiplicative G)
noncomputable abbrev ExponentWithBottom {G : Type} [AddGroup G] (x : FormalPowerOrZero G) : WithBot G := by classical exact WithZero.expRecOn (motive := fun _ => WithBot G) x ⊥ (fun a => ↑a)
noncomputable abbrev ExponentByUnits {G : Type} [AddGroup G] (x : FormalPowerOrZero G) : WithBot G := by classical exact if hx : x = 0 then ⊥ else ↑(WithZero.logEquiv (Units.mk0 x hx))
/-- Pair of an equidecomposition and a region. -/
noncomputable abbrev MotionAndRegion : Type 1 :=
  Σ e : PiecewiseMotion, Set e.1.X
noncomputable abbrev MotionRestricted (x : MotionAndRegion) : PiecewiseMotion := letI := x.1.1.group; letI := x.1.1.action; ⟨x.1.1,Equidecomp.restr x.1.2 x.2⟩
noncomputable abbrev MotionPrecomposed (x : MotionAndRegion) : PiecewiseMotion := letI := x.1.1.group; letI := x.1.1.action; ⟨x.1.1,Equidecomp.trans ((Equidecomp.refl _ _).restr x.2) x.1.2⟩
noncomputable abbrev MotionSourceIntersection (x : MotionAndRegion) : ActionRegion := letI := x.1.1.group; letI := x.1.1.action; ⟨x.1.1,x.1.2.source ∩ x.2⟩
/-- Equidecomposition marked at a source point. -/
noncomputable abbrev MarkedMotionSource : Type 1 :=
  Σ e : PiecewiseMotion, letI := e.1.group; letI := e.1.action; ↥(Equidecomp.toPartialEquiv e.2).source
noncomputable abbrev MarkedMotionImage (x : MarkedMotionSource) : ActionRegion := letI := x.1.1.group; letI := x.1.1.action; ⟨x.1.1,{x.1.2 x.2.val}⟩
noncomputable abbrev MarkedMotionChosen (x : MarkedMotionSource) : ActionRegion := letI := x.1.1.group; letI := x.1.1.action; let h : ∃ g ∈ Equidecomp.witness x.1.2, x.1.2 x.2.val = g • x.2.val := Equidecomp.isDecompOn x.1.2 x.2.val x.2.property; ⟨x.1.1,{Classical.choose h • x.2.val}⟩
/-- Marked left shift of functions. -/
noncomputable abbrev FunctionShiftMark (G M : Type) [Group G] [Monoid M] : Type :=
  G × (G → M) × G
noncomputable abbrev FunctionShiftAutomorphism {M G : Type} [Group G] [Monoid M] (x : FunctionShiftMark G M) : M := mulAutArrow x.1 x.2.1 x.2.2
noncomputable abbrev FunctionShiftAction {M G : Type} [Group G] [Monoid M] (x : FunctionShiftMark G M) : M := letI : MulDistribMulAction G (G → M) := arrowMulDistribMulAction; MulDistribMulAction.toMulAut G (G → M) x.1 x.2.1 x.2.2
noncomputable abbrev FunctionShiftEndomorphism {M G : Type} [Group G] [Monoid M] (x : FunctionShiftMark G M) : M := letI : MulDistribMulAction G (G → M) := arrowMulDistribMulAction; MulDistribMulAction.toMonoidEnd (M := G) (A := G → M) x.1 x.2.1 x.2.2
noncomputable abbrev FunctionShiftFormula {M G : Type} [Group G] [Monoid M] (x : FunctionShiftMark G M) : M := x.2.1 (x.1⁻¹ * x.2.2)
/-- Marked group automorphism. -/
noncomputable abbrev MulGroupAutoMark (G : Type) [Group G] : Type :=
  MulAut G × G
noncomputable abbrev MulTaggedAutoValue {G : Type} [Group G] (x : MulGroupAutoMark G) : G := (AddAutAdditive G (MulEquiv.toAdditive x.1)).toMul x.2
noncomputable abbrev MulTaggedAutoEnd {G : Type} [Group G] (x : MulGroupAutoMark G) : G := (MulEquiv.monoidEnd G x.1.toMonoidHom (Additive.ofMul x.2)).toMul
noncomputable abbrev MulTaggedAutoPerm {G : Type} [Group G] (x : MulGroupAutoMark G) : G := MulAut.toPerm G x.1 x.2
/-- Marked additive group automorphism. -/
noncomputable abbrev AddGroupAutoMark (G : Type) [AddGroup G] : Type :=
  AddAut G × G
noncomputable abbrev AddTaggedAutoValue {G : Type} [AddGroup G] (x : AddGroupAutoMark G) : G := (MulAutMultiplicative G (AddEquiv.toMultiplicative x.1)).toAdd x.2
noncomputable abbrev AddTaggedAutoEnd {G : Type} [AddGroup G] (x : AddGroupAutoMark G) : G := (MulEquiv.addMonoidEnd G x.1.toAddMonoidHom (Multiplicative.ofAdd x.2)).toAdd
noncomputable abbrev AddTaggedAutoPerm {G : Type} [AddGroup G] (x : AddGroupAutoMark G) : G := (AddAut.toPerm G x.1).toMul x.2
/-- Marked left translation of the regular action. -/
noncomputable abbrev MulRegularActionPair (G : Type) [Group G] : Type :=
  G × G
noncomputable abbrev MulRegularEnd {G : Type} [Group G] (x : MulRegularActionPair G) : G := ((MulAction.toEndHom (M := G) (α := G)) x.1) x.2
noncomputable abbrev MulRegularUnits {G : Type} [Group G] (x : MulRegularActionPair G) : G := (Equiv.Perm.equivUnitsEnd (MulAction.toPermHom G G x.1)).val x.2
noncomputable abbrev MulRegularPerm {G : Type} [Group G] (x : MulRegularActionPair G) : G := MonoidHom.toHomPerm (MulAction.toEndHom (M := G) (α := G)) x.1 x.2
/-- Marked left translation of the additive regular action. -/
noncomputable abbrev AddRegularActionPair (G : Type) [AddGroup G] : Type :=
  G × G
noncomputable abbrev AddRegularEnd {G : Type} [AddGroup G] (x : AddRegularActionPair G) : G := ((AddAction.toEndHom (M := G) (α := G)) x.1).toMul x.2
noncomputable abbrev AddRegularUnits {G : Type} [AddGroup G] (x : AddRegularActionPair G) : G := (Equiv.Perm.equivUnitsEnd (AddAction.toPermHom G G x.1).toMul).val x.2
/-- Two automorphisms, a characteristic subgroup and a point in it. -/
structure MulCharacteristicData (G : Type) [Group G] where
  S : Subgroup G
  [characteristic : S.Characteristic]
  e : MulAut G
  f : MulAut G
  u : S
/-- Marked pair of automorphisms preserving a characteristic subgroup. -/
noncomputable abbrev MulCharacteristicMark (G : Type) [Group G] : Type :=
  MulCharacteristicData G
noncomputable abbrev MulRestrictedConjugate {G : Type} [Group G] (x : MulCharacteristicMark G) : G := letI := x.characteristic; (MulAut.characteristic x.S (MulAut.congr x.e x.f) x.u).val
noncomputable abbrev MulConjugatedRestrictions {G : Type} [Group G] (x : MulCharacteristicMark G) : G := letI := x.characteristic; let r := MulAut.characteristic x.S; (MulAut.congr (r x.e) (r x.f) x.u).val
noncomputable abbrev MulConjugatedAmbient {G : Type} [Group G] (x : MulCharacteristicMark G) : G := x.e (x.f (x.e.symm x.u.val))
/-- Two automorphisms, a characteristic subgroup and a point in it. -/
structure AddCharacteristicData (G : Type) [AddGroup G] where
  S : AddSubgroup G
  [characteristic : S.Characteristic]
  e : AddAut G
  f : AddAut G
  u : S
/-- Marked pair of automorphisms preserving a characteristic additive subgroup. -/
noncomputable abbrev AddCharacteristicMark (G : Type) [AddGroup G] : Type :=
  AddCharacteristicData G
noncomputable abbrev AddRestrictedConjugate {G : Type} [AddGroup G] (x : AddCharacteristicMark G) : G := letI := x.characteristic; (AddAut.characteristic x.S (AddAut.congr x.e x.f) x.u).val
noncomputable abbrev AddConjugatedRestrictions {G : Type} [AddGroup G] (x : AddCharacteristicMark G) : G := letI := x.characteristic; let r := AddAut.characteristic x.S; (AddAut.congr (r x.e) (r x.f) x.u).val
noncomputable abbrev AddConjugatedAmbient {G : Type} [AddGroup G] (x : AddCharacteristicMark G) : G := x.e (x.f (x.e.symm x.u.val))
/-- Marked conjugation on a normal subgroup. -/
noncomputable abbrev NormalConjugationMark (G : Type) [Group G] : Type :=
  Σ S : Subgroup G, PLift S.Normal × G × ↥S
noncomputable abbrev NormalConjugationValue {G : Type} [Group G] (x : NormalConjugationMark G) : G := letI := x.2.1.down; (MulAut.conjNormal x.2.2.1 x.2.2.2).val
noncomputable abbrev NormalConjugationAmbient {G : Type} [Group G] (x : NormalConjugationMark G) : G := x.2.2.1 * x.2.2.2.val * x.2.2.1⁻¹
/-- Pair of subgroups. -/
noncomputable abbrev MulSubgroupPair (G : Type) [Group G] : Type :=
  Subgroup G × Subgroup G
noncomputable abbrev MulSubgroupLifted {G : Type} [Group G] (x : MulSubgroupPair G) : Set G := let lifted : SemilatticeSup (Subgroup G) := (Subgroup.gi G).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev MulSubgroupUnion {G : Type} [Group G] (x : MulSubgroupPair G) : Set G := ↑(Subgroup.closure ((x.1 : Set G) ∪ x.2))
/-- Pair of additive subgroups. -/
noncomputable abbrev AddSubgroupPair (G : Type) [AddGroup G] : Type :=
  AddSubgroup G × AddSubgroup G
noncomputable abbrev AddSubgroupLifted {G : Type} [AddGroup G] (x : AddSubgroupPair G) : Set G := let lifted : SemilatticeSup (AddSubgroup G) := (AddSubgroup.gi G).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev AddSubgroupUnion {G : Type} [AddGroup G] (x : AddSubgroupPair G) : Set G := ↑(AddSubgroup.closure ((x.1 : Set G) ∪ x.2))
/-- Pair of submonoids. -/
noncomputable abbrev MulSubmonoidPair (G : Type) [Monoid G] : Type :=
  Submonoid G × Submonoid G
noncomputable abbrev MulSubmonoidLifted {G : Type} [Monoid G] (x : MulSubmonoidPair G) : Set G := let lifted : SemilatticeSup (Submonoid G) := (Submonoid.gi G).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev MulSubmonoidUnion {G : Type} [Monoid G] (x : MulSubmonoidPair G) : Set G := ↑(Submonoid.closure ((x.1 : Set G) ∪ x.2))
/-- Pair of additive submonoids. -/
noncomputable abbrev AddSubmonoidPair (G : Type) [AddMonoid G] : Type :=
  AddSubmonoid G × AddSubmonoid G
noncomputable abbrev AddSubmonoidLifted {G : Type} [AddMonoid G] (x : AddSubmonoidPair G) : Set G := let lifted : SemilatticeSup (AddSubmonoid G) := (AddSubmonoid.gi G).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev AddSubmonoidUnion {G : Type} [AddMonoid G] (x : AddSubmonoidPair G) : Set G := ↑(AddSubmonoid.closure ((x.1 : Set G) ∪ x.2))
/-- Pair of subsemigroups. -/
noncomputable abbrev MulSubsemigroupPair (G : Type) [Semigroup G] : Type :=
  Subsemigroup G × Subsemigroup G
noncomputable abbrev MulSubsemigroupLifted {G : Type} [Semigroup G] (x : MulSubsemigroupPair G) : Set G := let lifted : SemilatticeSup (Subsemigroup G) := (Subsemigroup.gi G).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev MulSubsemigroupUnion {G : Type} [Semigroup G] (x : MulSubsemigroupPair G) : Set G := ↑(Subsemigroup.closure ((x.1 : Set G) ∪ x.2))
/-- Pair of additive subsemigroups. -/
noncomputable abbrev AddSubsemigroupPair (G : Type) [AddSemigroup G] : Type :=
  AddSubsemigroup G × AddSubsemigroup G
noncomputable abbrev AddSubsemigroupLifted {G : Type} [AddSemigroup G] (x : AddSubsemigroupPair G) : Set G := let lifted : SemilatticeSup (AddSubsemigroup G) := (AddSubsemigroup.gi G).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev AddSubsemigroupUnion {G : Type} [AddSemigroup G] (x : AddSubsemigroupPair G) : Set G := ↑(AddSubsemigroup.closure ((x.1 : Set G) ∪ x.2))
/-- Pair of saturated submonoids. -/
noncomputable abbrev MulSaturatedPair (M : Type) [Monoid M] : Type :=
  SaturatedSubmonoid M × SaturatedSubmonoid M
noncomputable abbrev MulSaturationJoin {M : Type} [Monoid M] (x : MulSaturatedPair M) : Set M := let lifted : SemilatticeSup (SaturatedSubmonoid M) := (Submonoid.giSaturation M).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev MulSaturationAfterJoin {M : Type} [Monoid M] (x : MulSaturatedPair M) : Set M := ↑(Submonoid.saturation (x.1.toSubmonoid ⊔ x.2.toSubmonoid))
/-- Pair of saturated additive submonoids. -/
noncomputable abbrev AddSaturatedPair (M : Type) [AddMonoid M] : Type :=
  SaturatedAddSubmonoid M × SaturatedAddSubmonoid M
noncomputable abbrev AddSaturationJoin {M : Type} [AddMonoid M] (x : AddSaturatedPair M) : Set M := let lifted : SemilatticeSup (SaturatedAddSubmonoid M) := (AddSubmonoid.giSaturation M).liftSemilatticeSup; ↑(lifted.sup x.1 x.2)
noncomputable abbrev AddSaturationAfterJoin {M : Type} [AddMonoid M] (x : AddSaturatedPair M) : Set M := ↑(AddSubmonoid.saturation (x.1.toAddSubmonoid ⊔ x.2.toAddSubmonoid))
/-- Pair of submonoids and an automorphism. -/
noncomputable abbrev MulSubmonoidTransport (M : Type) [Monoid M] : Type :=
  MulAut M × Submonoid M × Submonoid M
noncomputable abbrev MulSubmonoidTransportJoin {M : Type} [Monoid M] (x : MulSubmonoidTransport M) : Set M := let lifted : SemilatticeSup (Submonoid M) := (Submonoid.giMapComap (f := x.1.toMonoidHom) x.1.surjective).liftSemilatticeSup; ↑(lifted.sup x.2.1 x.2.2)
noncomputable abbrev MulSubmonoidExplicitJoin {M : Type} [Monoid M] (x : MulSubmonoidTransport M) : Set M := ↑(Submonoid.map x.1.toMonoidHom (Submonoid.comap x.1.toMonoidHom x.2.1 ⊔ Submonoid.comap x.1.toMonoidHom x.2.2))
noncomputable abbrev MulSubmonoidTransportMeet {M : Type} [Monoid M] (x : MulSubmonoidTransport M) : Set M := let lifted : SemilatticeInf (Submonoid M) := (Submonoid.gciMapComap (f := x.1.toMonoidHom) x.1.injective).liftSemilatticeInf; ↑(lifted.inf x.2.1 x.2.2)
noncomputable abbrev MulSubmonoidExplicitMeet {M : Type} [Monoid M] (x : MulSubmonoidTransport M) : Set M := ↑(Submonoid.comap x.1.toMonoidHom (Submonoid.map x.1.toMonoidHom x.2.1 ⊓ Submonoid.map x.1.toMonoidHom x.2.2))
/-- Pair of additive submonoids and an automorphism. -/
noncomputable abbrev AddSubmonoidTransport (M : Type) [AddMonoid M] : Type :=
  AddAut M × AddSubmonoid M × AddSubmonoid M
noncomputable abbrev AddSubmonoidTransportJoin {M : Type} [AddMonoid M] (x : AddSubmonoidTransport M) : Set M := let lifted : SemilatticeSup (AddSubmonoid M) := (AddSubmonoid.giMapComap (f := x.1.toAddMonoidHom) x.1.surjective).liftSemilatticeSup; ↑(lifted.sup x.2.1 x.2.2)
noncomputable abbrev AddSubmonoidExplicitJoin {M : Type} [AddMonoid M] (x : AddSubmonoidTransport M) : Set M := ↑(AddSubmonoid.map x.1.toAddMonoidHom (AddSubmonoid.comap x.1.toAddMonoidHom x.2.1 ⊔ AddSubmonoid.comap x.1.toAddMonoidHom x.2.2))
noncomputable abbrev AddSubmonoidTransportMeet {M : Type} [AddMonoid M] (x : AddSubmonoidTransport M) : Set M := let lifted : SemilatticeInf (AddSubmonoid M) := (AddSubmonoid.gciMapComap (f := x.1.toAddMonoidHom) x.1.injective).liftSemilatticeInf; ↑(lifted.inf x.2.1 x.2.2)
noncomputable abbrev AddSubmonoidExplicitMeet {M : Type} [AddMonoid M] (x : AddSubmonoidTransport M) : Set M := ↑(AddSubmonoid.comap x.1.toAddMonoidHom (AddSubmonoid.map x.1.toAddMonoidHom x.2.1 ⊓ AddSubmonoid.map x.1.toAddMonoidHom x.2.2))
/-- Pair of subsemigroups and an automorphism. -/
noncomputable abbrev MulSubsemigroupTransport (M : Type) [Semigroup M] : Type :=
  MulAut M × Subsemigroup M × Subsemigroup M
noncomputable abbrev MulSubsemigroupTransportJoin {M : Type} [Semigroup M] (x : MulSubsemigroupTransport M) : Set M := let lifted : SemilatticeSup (Subsemigroup M) := (Subsemigroup.giMapComap (f := x.1.toMulHom) x.1.surjective).liftSemilatticeSup; ↑(lifted.sup x.2.1 x.2.2)
noncomputable abbrev MulSubsemigroupExplicitJoin {M : Type} [Semigroup M] (x : MulSubsemigroupTransport M) : Set M := ↑(Subsemigroup.map x.1.toMulHom (Subsemigroup.comap x.1.toMulHom x.2.1 ⊔ Subsemigroup.comap x.1.toMulHom x.2.2))
noncomputable abbrev MulSubsemigroupTransportMeet {M : Type} [Semigroup M] (x : MulSubsemigroupTransport M) : Set M := let lifted : SemilatticeInf (Subsemigroup M) := (Subsemigroup.gciMapComap (f := x.1.toMulHom) x.1.injective).liftSemilatticeInf; ↑(lifted.inf x.2.1 x.2.2)
noncomputable abbrev MulSubsemigroupExplicitMeet {M : Type} [Semigroup M] (x : MulSubsemigroupTransport M) : Set M := ↑(Subsemigroup.comap x.1.toMulHom (Subsemigroup.map x.1.toMulHom x.2.1 ⊓ Subsemigroup.map x.1.toMulHom x.2.2))
/-- Pair of additive subsemigroups and an automorphism. -/
noncomputable abbrev AddSubsemigroupTransport (M : Type) [AddSemigroup M] : Type :=
  AddAut M × AddSubsemigroup M × AddSubsemigroup M
noncomputable abbrev AddSubsemigroupTransportJoin {M : Type} [AddSemigroup M] (x : AddSubsemigroupTransport M) : Set M := let lifted : SemilatticeSup (AddSubsemigroup M) := (AddSubsemigroup.giMapComap (f := x.1.toAddHom) x.1.surjective).liftSemilatticeSup; ↑(lifted.sup x.2.1 x.2.2)
noncomputable abbrev AddSubsemigroupExplicitJoin {M : Type} [AddSemigroup M] (x : AddSubsemigroupTransport M) : Set M := ↑(AddSubsemigroup.map x.1.toAddHom (AddSubsemigroup.comap x.1.toAddHom x.2.1 ⊔ AddSubsemigroup.comap x.1.toAddHom x.2.2))
noncomputable abbrev AddSubsemigroupTransportMeet {M : Type} [AddSemigroup M] (x : AddSubsemigroupTransport M) : Set M := let lifted : SemilatticeInf (AddSubsemigroup M) := (AddSubsemigroup.gciMapComap (f := x.1.toAddHom) x.1.injective).liftSemilatticeInf; ↑(lifted.inf x.2.1 x.2.2)
noncomputable abbrev AddSubsemigroupExplicitMeet {M : Type} [AddSemigroup M] (x : AddSubsemigroupTransport M) : Set M := ↑(AddSubsemigroup.comap x.1.toAddHom (AddSubsemigroup.map x.1.toAddHom x.2.1 ⊓ AddSubsemigroup.map x.1.toAddHom x.2.2))
section JBImmersionFactorizationsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an immersion of schemes -/
abbrev JBCoborderLift : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsImmersion f)
noncomputable abbrev JBCoborderLiftProperty (x : JBCoborderLift) : Prop := by
  rcases x with ⟨X,Y,f,h⟩
  exact letI := h.down; f.liftCoborder ≫ f.coborderRange.ι = f
/-- a closed immersion and a map killing its defining ideal -/
abbrev JBClosedImmersionLift : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (IsClosedImmersion f) × PLift (f.ker ≤ g.ker)
noncomputable abbrev JBClosedImmersionLiftProperty (x : JBClosedImmersionLift) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,h,k⟩
  exact letI := h.down; IsClosedImmersion.lift f g k.down ≫ f = g
/-- an ideal sheaf considered through its associated closed immersion -/
abbrev JBClosedIdealEquiv : Type _ := Σ X : Scheme.{0}, X.IdealSheafData
noncomputable abbrev JBClosedIdealEquivProperty (x : JBClosedIdealEquiv) : Prop := by
  rcases x with ⟨X,I⟩
  let inv := fun {C : Type 1} {D : Type} {c : Category.{0} C} {d : Category.{0} D} (E : @CategoryTheory.Equivalence C D c d) (y : D) => @CategoryTheory.Functor.obj D d C c (@CategoryTheory.Equivalence.inverse C D c d E) y
  exact (inv (IsClosedImmersion.overEquivIdealSheafData X) I).unop.hom = I.subschemeι
end JBImmersionFactorizationsModels
section JBEtaleSchemeArrowsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an etale morphism to a base scheme -/
abbrev JBEtaleSchemeBundle : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (Etale f)
noncomputable abbrev JBEtaleSchemeBundleProperty (x : JBEtaleSchemeBundle) : Prop := by
  rcases x with ⟨X,Y,f,h⟩
  exact letI := h.down; (Scheme.Etale.forget Y).obj (Scheme.Etale.mk f) = Over.mk f
/-- a morphism between etale schemes over a common base -/
abbrev JBEtaleArrowFull : Type _ := Σ S : Scheme.{0}, Σ X : S.Etale, Σ Y : S.Etale, X ⟶ Y
noncomputable abbrev JBEtaleArrowFullProperty (x : JBEtaleArrowFull) : Prop := by
  rcases x with ⟨S,X,Y,f⟩
  exact (Scheme.Etale.forgetFullyFaithful S).preimage ((Scheme.Etale.forget S).map f) = f
/-- a bundled etale scheme over a base -/
abbrev JBEtaleObjectInduction : Type _ := Σ S : Scheme.{0}, S.Etale
noncomputable abbrev JBEtaleObjectInductionProperty (x : JBEtaleObjectInduction) : Prop := by
  rcases x with ⟨S,X⟩
  exact Scheme.Etale.rec (X := S) (motive := fun _ => Scheme.{0}) (fun Y _ _ => Y) X = X.left
end JBEtaleSchemeArrowsModels
section JBLocalSchemePropertiesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism considered on underlying points -/
abbrev JBSchemeSurjectionTest : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, X ⟶ Y
noncomputable abbrev JBSchemeSurjectionTestProperty (x : JBSchemeSurjectionTest) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact Surjective f ↔ topologically Function.Surjective f
/-- a surjective map of schemes -/
abbrev JBSchemeSurjectionCover : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (Surjective f)
noncomputable abbrev JBSchemeSurjectionCoverProperty (x : JBSchemeSurjectionCover) : Prop := by
  rcases x with ⟨X,Y,f,h⟩
  exact letI := h.down; (f.cover (P := @Surjective) h.down : Scheme.Cover.{0} _ _).presieve₀ = Presieve.singleton f
/-- a scheme morphism satisfying a property locally on the source -/
abbrev JBSchemeLocalFamily : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ P : MorphismProperty Scheme.{0}, PLift (sourceLocalClosure (@IsOpenImmersion) P f)
noncomputable abbrev JBSchemeLocalFamilyProperty (x : JBSchemeLocalFamily) : Prop := by
  rcases x with ⟨X,Y,f,P,h⟩
  exact let U := sourceLocalClosure.cover h.down; ∀ i, P (U.f i ≫ f)
end JBLocalSchemePropertiesModels
section JBAffineSectionPushoutsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a cospan of schemes with affine opens mapping into a common affine open -/
abbrev JBSchemeSectionPushout : Type _ := Σ X : Scheme.{0}, Σ T : Scheme.{0}, Σ S : Scheme.{0}, Σ f : T ⟶ S, Σ i : X ⟶ S, Σ U : S.affineOpens, Σ V : T.affineOpens, Σ W : X.affineOpens, PLift (V.val ≤ f ⁻¹ᵁ U.val) × PLift (W.val ≤ i ⁻¹ᵁ U.val)
noncomputable abbrev JBSchemeSectionPushoutProperty (x : JBSchemeSectionPushout) : Prop := by
  rcases x with ⟨X,T,S,f,i,U,V,W,h,k⟩
  exact IsIso (pushoutSection (IsPullback.of_hasPullback i f) h.down k.down rfl)
end JBAffineSectionPushoutsModels
section JBMapsOfSpectraModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism between affine spectra -/
abbrev JBSpectrumMapRecovery : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Spec S ⟶ Spec R
noncomputable abbrev JBSpectrumMapRecoveryProperty (x : JBSpectrumMapRecovery) : Prop := by
  rcases x with ⟨R,S,f⟩
  exact Spec.homEquiv.symm (Spec.preimage f) = f
/-- a ring homomorphism between commutative rings -/
abbrev JBSpectrumRingHom : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, R →+* S
noncomputable abbrev JBSpectrumRingHomProperty (x : JBSpectrumRingHom) : Prop := by
  rcases x with ⟨R,S,f⟩
  exact Spec.homEquivRingHom (Spec.homEquivRingHom.symm f) = f
/-- a homomorphism of commutative algebras over a fixed base -/
abbrev JBSpectrumAlgHom : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ a : Algebra R A, letI := a; Σ b : Algebra R B, letI := b; A →ₐ[R] B
noncomputable abbrev JBSpectrumAlgHomProperty (x : JBSpectrumAlgHom) : Prop := by
  rcases x with ⟨R,A,B,a,b,f⟩
  exact letI := a; letI := b; Spec.homEquivAlgHom (Spec.homEquivAlgHom.symm f) = f
end JBMapsOfSpectraModels
section JBSpectrumAdjunctionMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme equipped with the adjunction unit for global sections -/
abbrev JBSchemeAdjunctionUnit : Type _ := Scheme.{0}
noncomputable abbrev JBSchemeAdjunctionUnitProperty (x : JBSchemeAdjunctionUnit) : Prop := by
  let X := x
  exact ΓSpec.adjunction.unit.app X = X.toSpecΓ
/-- a locally ringed space with a marked global section -/
abbrev JBLocallyRingedSpectrumMap : Type _ := Σ X : LocallyRingedSpace.{0}, LocallyRingedSpace.Γ.obj (Opposite.op X)
noncomputable abbrev JBLocallyRingedSpectrumMapProperty (x : JBLocallyRingedSpectrumMap) : Prop := by
  rcases x with ⟨X,r⟩
  exact X.toΓSpecSheafedSpace.hom.c.app (Opposite.op (PrimeSpectrum.basicOpen r)) = X.toΓSpecCBasicOpens.app (Opposite.op r)
end JBSpectrumAdjunctionMapsModels
section JBOpenImmersionImagesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an open immersion of schemes -/
abbrev JBOpenImageScheme : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f)
noncomputable abbrev JBOpenImageSchemeProperty (x : JBOpenImageScheme) : Prop := by
  rcases x with ⟨X,Y,f,h⟩
  exact letI := h.down; let e : X ≅ Y.restrict f.isOpenEmbedding := IsOpenImmersion.isoRestrict f; e.hom ≫ e.inv = 𝟙 X
/-- an open immersion together with its underlying open range -/
abbrev JBOpenSectionIso : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f)
noncomputable abbrev JBOpenSectionIsoProperty (x : JBOpenSectionIso) : Prop := by
  rcases x with ⟨X,Y,f,h⟩
  exact letI := h.down; let e := IsOpenImmersion.ΓIsoTop f; e.hom ≫ e.inv = 𝟙 _
/-- an open immersion and a chosen open of its source -/
abbrev JBOpenSubsetsEquiv : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × X.Opens
noncomputable abbrev JBOpenSubsetsEquivProperty (x : JBOpenSubsetsEquiv) : Prop := by
  rcases x with ⟨X,Y,f,h,U⟩
  exact letI := h.down; let e := IsOpenImmersion.opensEquiv f; e.symm (e U) = U
end JBOpenImmersionImagesModels
section JBOpenImmersionLiftsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a map with image in the range of an open immersion -/
abbrev JBLiftThroughOpen : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (IsOpenImmersion f) × PLift (Set.range g ⊆ Set.range f)
noncomputable abbrev JBLiftThroughOpenProperty (x : JBLiftThroughOpen) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,h,k⟩
  exact letI := h.down; IsOpenImmersion.lift f g k.down ≫ f = g
/-- two open immersions with the same image -/
abbrev JBMatchingOpenRanges : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (IsOpenImmersion f) × PLift (IsOpenImmersion g) × PLift (Set.range f = Set.range g)
noncomputable abbrev JBMatchingOpenRangesProperty (x : JBMatchingOpenRanges) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,h,k,e⟩
  exact letI := h.down; letI := k.down; let p := IsOpenImmersion.isoOfRangeEq f g e.down; p.hom ≫ p.inv = 𝟙 _
/-- a point in the pullback of a scheme morphism along an open immersion -/
abbrev JBOpenPullbackStalk : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ Z : Scheme.{0}, Σ f : X ⟶ Z, Σ g : Y ⟶ Z, PLift (IsOpenImmersion g) × ↥(pullback f g)
noncomputable abbrev JBOpenPullbackStalkProperty (x : JBOpenPullbackStalk) : Prop := by
  rcases x with ⟨X,Y,Z,f,g,h,x⟩
  exact letI := h.down; let e := Scheme.stalkMapIsoOfIsPullback (IsPullback.of_hasPullback f g) x; e.hom ≫ e.inv = 𝟙 _
end JBOpenImmersionLiftsModels
section JBColimitChartTransitionsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a diagram of open subschemes with local colimits and a marked chart transition and diagram object -/
abbrev JBColimitTransitionLeg : Type _ := Σ S : Scheme.{0}, Σ J : Type, Σ c : Category.{0} J, letI := c; Σ D : J ⥤ MorphismProperty.Over (@IsOpenImmersion) ⊤ S, Scheme.Cover.ColimitGluingData D S.directedAffineCover × Σ i : S.directedAffineCover.I₀, Σ j : S.directedAffineCover.I₀, (i ⟶ j) × J
noncomputable abbrev JBColimitTransitionLegProperty (x : JBColimitTransitionLeg) : Prop := by
  rcases x with ⟨S,J,c,D,d,i,j,h,a⟩
  exact letI := c; (d.transitionCocone h).ι.app a = (d.trans h).app a ≫ (d.cocone j).ι.app a
/-- a diagram over a scheme with compatible local colimits and a chart transition at a marked object -/
abbrev JBColimitTransitionTriangle : Type _ := Σ S : Scheme.{0}, Σ J : Type, Σ c : Category.{0} J, letI := c; Σ D : J ⥤ MorphismProperty.Over (@IsOpenImmersion) ⊤ S, Scheme.Cover.ColimitGluingData D S.directedAffineCover × Σ i : S.directedAffineCover.I₀, Σ j : S.directedAffineCover.I₀, (i ⟶ j) × J
noncomputable abbrev JBColimitTransitionTriangleProperty (x : JBColimitTransitionTriangle) : Prop := by
  rcases x with ⟨S,J,c,D,d,i,j,h,a⟩
  exact letI := c; (MorphismProperty.Over.map _ (d.prop_trans h)).map ((d.cocone i).ι.app a) ≫ d.transitionMap h = (d.trans h).app a ≫ (d.cocone j).ι.app a
end JBColimitChartTransitionsModels
section JBGluedDiagramColimitsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- local colimits over a directed affine cover with transition pullbacks preserving colimits of the diagram shape and a marked chart -/
abbrev JBColimitGluedChart : Type _ := Σ S : Scheme.{0}, Σ J : Type, Σ c : Category.{0} J, letI := c; Σ D : J ⥤ MorphismProperty.Over (@IsOpenImmersion) ⊤ S, Scheme.Cover.ColimitGluingData D S.directedAffineCover × PLift (∀ {i j : S.directedAffineCover.I₀} (h : i ⟶ j), PreservesColimitsOfShape J (MorphismProperty.Over.pullback (@IsOpenImmersion) ⊤ (S.directedAffineCover.trans h))) × S.directedAffineCover.I₀
noncomputable abbrev JBColimitGluedChartProperty (x : JBColimitGluedChart) : Prop := by
  rcases x with ⟨S,J,c,D,d,k,i⟩
  exact letI := c; letI : ∀ {i j : S.directedAffineCover.I₀} (h : i ⟶ j), PreservesColimitsOfShape J (MorphismProperty.Over.pullback (@IsOpenImmersion) ⊤ (S.directedAffineCover.trans h)) := k.down; let e := d.pullbackGluedIso i; e.hom ≫ e.inv = 𝟙 _
/-- local colimit data on a directed affine cover with transition pullbacks preserving the given colimit shape -/
abbrev JBColimitGluedUniversal : Type _ := Σ S : Scheme.{0}, Σ J : Type, Σ c : Category.{0} J, letI := c; Σ D : J ⥤ MorphismProperty.Over (@IsOpenImmersion) ⊤ S, Scheme.Cover.ColimitGluingData D S.directedAffineCover × PLift (∀ {i j : S.directedAffineCover.I₀} (h : i ⟶ j), PreservesColimitsOfShape J (MorphismProperty.Over.pullback (@IsOpenImmersion) ⊤ (S.directedAffineCover.trans h)))
noncomputable abbrev JBColimitGluedUniversalProperty (x : JBColimitGluedUniversal) : Prop := by
  rcases x with ⟨S,J,c,D,d,k⟩
  exact letI := c; letI : ∀ {i j : S.directedAffineCover.I₀} (h : i ⟶ j), PreservesColimitsOfShape J (MorphismProperty.Over.pullback (@IsOpenImmersion) ⊤ (S.directedAffineCover.trans h)) := k.down; d.isColimitGluedCocone.desc d.gluedCocone = 𝟙 d.glued
/-- compatible local colimits preserved by the transition pullbacks -/
abbrev JBColimitRelativeDiagram : Type _ := Σ S : Scheme.{0}, Σ J : Type, Σ c : Category.{0} J, letI := c; Σ D : J ⥤ MorphismProperty.Over (@IsOpenImmersion) ⊤ S, Scheme.Cover.ColimitGluingData D S.directedAffineCover × PLift (∀ {i j : S.directedAffineCover.I₀} (h : i ⟶ j), PreservesColimitsOfShape J (MorphismProperty.Over.pullback (@IsOpenImmersion) ⊤ (S.directedAffineCover.trans h)))
noncomputable abbrev JBColimitRelativeDiagramProperty (x : JBColimitRelativeDiagram) : Prop := by
  rcases x with ⟨S,J,c,D,d,k⟩
  exact letI := c; letI : ∀ {i j : S.directedAffineCover.I₀} (h : i ⟶ j), PreservesColimitsOfShape J (MorphismProperty.Over.pullback (@IsOpenImmersion) ⊤ (S.directedAffineCover.trans h)) := k.down; d.relativeGluingData.functor = d.functor
end JBGluedDiagramColimitsModels
section JBIntegerPolynomialCoordinatesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a family of global sections of a scheme -/
abbrev JBIntegralPolynomialCoordinates : Type _ := Σ I : Type, Σ X : Scheme.{0}, I → Γ(X,⊤)
noncomputable abbrev JBIntegralPolynomialCoordinatesProperty (x : JBIntegralPolynomialCoordinates) : Prop := by
  rcases x with ⟨I,X,v⟩
  exact let e := AffineSpace.toSpecMvPolyIntEquiv I (X := X); e (e.symm v) = v
/-- a morphism into a polynomial spectrum over the integers -/
abbrev JBIntegralPolynomialMap : Type _ := Σ I : Type, Σ X : Scheme.{0}, X ⟶ Spec (.of (MvPolynomial I (ULift.{0} ℤ)))
noncomputable abbrev JBIntegralPolynomialMapProperty (x : JBIntegralPolynomialMap) : Prop := by
  rcases x with ⟨I,X,f⟩
  exact let e := AffineSpace.toSpecMvPolyIntEquiv I (X := X); e.symm (e f) = f
end JBIntegerPolynomialCoordinatesModels
section JBResidueFieldEvaluationsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme with a marked point -/
abbrev JBResidueDegreeIdentity : Type _ := Σ X : Scheme.{0}, X
noncomputable abbrev JBResidueDegreeIdentityProperty (x : JBResidueDegreeIdentity) : Prop := by
  rcases x with ⟨X,x⟩
  exact (𝟙 X : X ⟶ X).residueDegree x = 1
/-- a scheme morphism and a point of its source -/
abbrev JBResidueFieldEvaluation : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × X
noncomputable abbrev JBResidueFieldEvaluationProperty (x : JBResidueFieldEvaluation) : Prop := by
  rcases x with ⟨X,Y,f,x⟩
  exact Y.Γevaluation (f x) ≫ f.residueFieldMap x = f.appTop ≫ X.Γevaluation x
/-- a pair of equal points on a scheme -/
abbrev JBResidueFieldTransport : Type _ := Σ X : Scheme.{0}, Σ x : X, {y : X // x = y}
noncomputable abbrev JBResidueFieldTransportProperty (x : JBResidueFieldTransport) : Prop := by
  rcases x with ⟨X,x,y,h⟩
  exact let e := X.residueFieldCongr h; e.hom ≫ e.inv = 𝟙 _
end JBResidueFieldEvaluationsModels
section JBFieldValuedPointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism from the spectrum of a field to a scheme -/
abbrev JBFieldPointRecovery : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ X : Scheme.{0}, Spec (.of K) ⟶ X
noncomputable abbrev JBFieldPointRecoveryProperty (x : JBFieldPointRecovery) : Prop := by
  rcases x with ⟨K,k,X,f⟩
  exact letI := k; let e := Scheme.SpecToEquivOfField K X; e.symm (e f) = f
/-- a local homomorphism from a stalk to a field -/
abbrev JBResidueFactor : Type _ := Σ K : Type, Σ k : Field K, letI := k; Σ X : Scheme.{0}, Σ x : X, Σ f : X.presheaf.stalk x ⟶ CommRingCat.of K, PLift (IsLocalHom f.hom)
noncomputable abbrev JBResidueFactorProperty (x : JBResidueFactor) : Prop := by
  rcases x with ⟨K,k,X,x,f,h⟩
  exact letI := k; letI := h.down; X.residue x ≫ X.descResidueField f = f
/-- a point of an affine spectrum -/
abbrev JBResidueSpecPrime : Type _ := Σ R : CommRingCat.{0}, ↥(Spec R)
noncomputable abbrev JBResidueSpecPrimeProperty (x : JBResidueSpecPrime) : Prop := by
  rcases x with ⟨R,x⟩
  exact let e := Scheme.Spec.residueFieldIso R x; e.hom ≫ e.inv = 𝟙 _
end JBFieldValuedPointsModels
section JBSchemeFiberPointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of schemes and a point of the source -/
abbrev JBFiberInclusionPoint : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × X
noncomputable abbrev JBFiberInclusionPointProperty (x : JBFiberInclusionPoint) : Prop := by
  rcases x with ⟨X,Y,f,x⟩
  exact f.fiberι (f x) (f.asFiber x) = x
/-- a point of a scheme over another scheme -/
abbrev JBFiberPointArrow : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × X
noncomputable abbrev JBFiberPointArrowProperty (x : JBFiberPointArrow) : Prop := by
  rcases x with ⟨X,Y,f,x⟩
  exact f.asFiberHom x ≫ f.fiberι (f x) = X.fromSpecResidueField x
/-- a scheme morphism and a point of the target -/
abbrev JBFiberPointSpace : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × Y
noncomputable abbrev JBFiberPointSpaceProperty (x : JBFiberPointSpace) : Prop := by
  rcases x with ⟨X,Y,f,y⟩
  exact Function.Bijective (f.fiberHomeo y)
end JBSchemeFiberPointsModels
section JBSpectrumFiberMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- an algebra over a commutative ring and a prime of the base -/
abbrev JBSpectrumFiberArrow : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S × PrimeSpectrum R
noncomputable abbrev JBSpectrumFiberArrowProperty (x : JBSpectrumFiberArrow) : Prop := by
  rcases x with ⟨R,S,h,p⟩
  exact letI := h; let e := Spec.fiberToSpecResidueFieldIso R S p; e.hom ≫ e.inv = 𝟙 _
/-- a scheme morphism and a point of the source -/
abbrev JBSpectrumFiberMap : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, (X ⟶ Y) × X
noncomputable abbrev JBSpectrumFiberMapProperty (x : JBSpectrumFiberMap) : Prop := by
  rcases x with ⟨X,Y,f,x⟩
  exact f.asFiberHom x ≫ f.fiberToSpecResidueField (f x) = Spec.map (f.residueFieldMap x)
end JBSpectrumFiberMapsModels
section JBOpenSchemeLimitConesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a cone of schemes with an open chosen at one stage -/
abbrev JBSchemeOpenCone : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ D : J ⥤ Scheme.{0}, Σ _c : Cone D, Σ i : J, (D.obj i).Opens
noncomputable abbrev JBSchemeOpenConeProperty (x : JBSchemeOpenCone) : Prop := by
  rcases x with ⟨J,k,D,c,i,U⟩
  exact letI := k; (opensCone D c i U).pt = (c.π.app i ⁻¹ᵁ U).toScheme
/-- a cofiltered limit of schemes with an open chosen at a stage -/
abbrev JBSchemeOpenLimit : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ D : J ⥤ Scheme.{0}, Σ c : Cone D, IsLimit c × PLift (IsCofiltered J) × Σ i : J, (D.obj i).Opens
noncomputable abbrev JBSchemeOpenLimitProperty (x : JBSchemeOpenLimit) : Prop := by
  rcases x with ⟨J,k,D,c,h,q,i,U⟩
  exact letI := k; letI := q.down; (isLimitOpensCone D c h i U).lift (opensCone D c i U) = 𝟙 _
end JBOpenSchemeLimitConesModels
section JBEventualSchemeComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two maps agreeing on a cofiltered limit of compact schemes with affine transitions and chosen affine covers -/
abbrev JBLimitPairDiagonal : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ D : J ⥤ Scheme.{0}, Σ S : Scheme.{0}, Σ X : Scheme.{0}, Σ t : D ⟶ (CategoryTheory.Functor.const J).obj S, Σ f : X ⟶ S, PLift (IsCofiltered J) × PLift (∀ i, CompactSpace (D.obj i)) × PLift (∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u)) × ExistsHomHomCompEqCompAux D t f
noncomputable abbrev JBLimitPairDiagonalProperty (x : JBLimitPairDiagonal) : Prop := by
  rcases x with ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  exact letI := k; letI := q.down; letI := c.down; letI : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down; Set.range A.g ⊆ Scheme.Pullback.diagonalCoverDiagonalRange f A.𝒰S A.𝒰X
/-- two maps over a base agreeing on the limit of compact schemes with affine transitions and chosen charts -/
abbrev JBLimitPairProjection : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ D : J ⥤ Scheme.{0}, Σ S : Scheme.{0}, Σ X : Scheme.{0}, Σ t : D ⟶ (CategoryTheory.Functor.const J).obj S, Σ f : X ⟶ S, PLift (IsCofiltered J) × PLift (∀ i, CompactSpace (D.obj i)) × PLift (∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u)) × ExistsHomHomCompEqCompAux D t f
noncomputable abbrev JBLimitPairProjectionProperty (x : JBLimitPairProjection) : Prop := by
  rcases x with ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  exact letI := k; letI := q.down; letI := c.down; letI : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down; (A.g : D.obj A.i' ⟶ pullback f f) ≫ pullback.fst f f = D.map A.hii' ≫ A.a
end JBEventualSchemeComparisonsModels
section JBLimitComparisonChartsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a cofiltered system of compact schemes with affine transitions and charts comparing two maps equal on the limit -/
abbrev JBLimitPairCoarseCover : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ D : J ⥤ Scheme.{0}, Σ S : Scheme.{0}, Σ X : Scheme.{0}, Σ t : D ⟶ (CategoryTheory.Functor.const J).obj S, Σ f : X ⟶ S, PLift (IsCofiltered J) × PLift (∀ i, CompactSpace (D.obj i)) × PLift (∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u)) × ExistsHomHomCompEqCompAux D t f
noncomputable abbrev JBLimitPairCoarseCoverProperty (x : JBLimitPairCoarseCover) : Prop := by
  rcases x with ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  exact letI := k; letI := q.down; letI := c.down; letI : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down; ∀ x : D.obj A.i', x ∈ Set.range (A.𝒰D₀.f (A.𝒰D₀.idx x))
/-- an affine refinement of the charts comparing two maps equal on a cofiltered limit of compact schemes with affine transitions -/
abbrev JBLimitPairLocalCone : Type _ := Σ J : Type, Σ k : Category.{0} J, letI := k; Σ D : J ⥤ Scheme.{0}, Σ S : Scheme.{0}, Σ X : Scheme.{0}, Σ t : D ⟶ (CategoryTheory.Functor.const J).obj S, Σ f : X ⟶ S, PLift (IsCofiltered J) × PLift (∀ i, CompactSpace (D.obj i)) × PLift (∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u)) × ExistsHomHomCompEqCompAux D t f
noncomputable abbrev JBLimitPairLocalConeProperty (x : JBLimitPairLocalCone) : Prop := by
  rcases x with ⟨J,k,D,S,X,t,f,q,c,a,A⟩
  exact letI := k; letI := q.down; letI := c.down; letI : ∀ {i j : J} (u : i ⟶ j), IsAffineHom (D.map u) := a.down; ∀ j : A.𝒰D.I₀, (A.hc' j).lift (A.c' j : Cone (A.D' j)) = 𝟙 _
end JBLimitComparisonChartsModels
section JBLocalRingSpectrumPointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism from the spectrum of a local ring to a scheme -/
abbrev JBLocalRingPointRecovery : Type _ := Σ R : CommRingCat.{0}, PLift (IsLocalRing R) × Σ X : Scheme.{0}, Spec R ⟶ X
noncomputable abbrev JBLocalRingPointRecoveryProperty (x : JBLocalRingPointRecovery) : Prop := by
  rcases x with ⟨R,h,X,f⟩
  exact letI := h.down; let e := SpecToEquivOfLocalRing X R; e.symm (e f) = f
/-- a morphism from the spectrum of a local ring with its closed point -/
abbrev JBClosedStalkComposite : Type _ := Σ R : CommRingCat.{0}, PLift (IsLocalRing R) × Σ X : Scheme.{0}, Spec R ⟶ X
noncomputable abbrev JBClosedStalkCompositeProperty (x : JBClosedStalkComposite) : Prop := by
  rcases x with ⟨R,h,X,f⟩
  exact letI := h.down; Scheme.stalkClosedPointTo f = f.stalkMap (IsLocalRing.closedPoint R) ≫ (stalkClosedPointIso R).hom
end JBLocalRingSpectrumPointsModels
section JBRationalClosedPointsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a closed point on a scheme locally of finite type over an algebraically closed field -/
abbrev JBClosedRationalPoint : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsAlgClosed K) × Σ X : Scheme.{0}, Σ f : X ⟶ Spec (.of K), PLift (LocallyOfFiniteType f) × {x : X // IsClosed ({x} : Set X)}
noncomputable abbrev JBClosedRationalPointProperty (x : JBClosedRationalPoint) : Prop := by
  rcases x with ⟨K,k,h,X,f,l,x,c⟩
  exact letI := k; letI := h.down; letI := l.down; pointOfClosedPoint f x c ≫ f = 𝟙 _
/-- a closed point on a scheme locally of finite type over an algebraically closed field -/
abbrev JBClosedPointResidue : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsAlgClosed K) × Σ X : Scheme.{0}, Σ f : X ⟶ Spec (.of K), PLift (LocallyOfFiniteType f) × {x : X // IsClosed ({x} : Set X)}
noncomputable abbrev JBClosedPointResidueProperty (x : JBClosedPointResidue) : Prop := by
  rcases x with ⟨K,k,h,X,f,l,x,c⟩
  exact letI := k; letI := h.down; letI := l.down; let e := residueFieldIsoBase f x c; e.hom ≫ e.inv = 𝟙 _
end JBRationalClosedPointsModels
section JBAffinePointFamiliesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a marked point of an affine open neighborhood -/
abbrev JBAffineStalkPoint : Type _ := Σ X : Scheme.{0}, Σ U : X.affineOpens, ↥U.val
noncomputable abbrev JBAffineStalkPointProperty (x : JBAffineStalkPoint) : Prop := by
  rcases x with ⟨X,U,x⟩
  exact U.property.fromSpecStalk x.property (IsLocalRing.closedPoint (X.presheaf.stalk x.val)) = x.val
/-- a family of rings and an affine scheme -/
abbrev JBProductRingPoints : Type _ := Σ I : Type, (I → CommRingCat.{0}) × (Σ X : Scheme.{0}, PLift (IsAffine X))
noncomputable abbrev JBProductRingPointsProperty (x : JBProductRingPoints) : Prop := by
  rcases x with ⟨I,R,X,h⟩
  exact Function.Surjective (pointsPi R X)
end JBAffinePointFamiliesModels
section JBValuativeSchemeTestsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a morphism of schemes -/
abbrev JBValuativeComparison : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, X ⟶ Y
noncomputable abbrev JBValuativeComparisonProperty (x : JBValuativeComparison) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ValuativeCriterion f ↔ ValuativeCriterion.Existence f ∧ ValuativeCriterion.Uniqueness f
/-- a property of schemes -/
abbrev JBGeometricComparison : Type _ := ObjectProperty Scheme.{0}
noncomputable abbrev JBGeometricComparisonProperty (x : JBGeometricComparison) : Prop := by
  let P := x
  exact geometrically P = MorphismProperty.universally (fun X Y _ ↦ IsIntegral Y → Subsingleton Y → P X)
end JBValuativeSchemeTestsModels
section JBSchemeBaseComparisonsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme over a base -/
abbrev JBSchemeBaseComparison : Type _ := Σ X : Scheme.{0}, Σ S : Scheme.{0}, X.Over S
noncomputable abbrev JBSchemeBaseComparisonProperty (x : JBSchemeBaseComparison) : Prop := by
  rcases x with ⟨X,S,h⟩
  exact letI := h; (X.asOver S).hom = (X ↘ S)
/-- a morphism of schemes over a common base -/
abbrev JBSchemeBaseArrow : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ S : Scheme.{0}, Σ h : X.Over S, Σ k : Y.Over S, letI := h; letI := k; Σ f : X ⟶ Y, PLift (f.IsOver S)
noncomputable abbrev JBSchemeBaseArrowProperty (x : JBSchemeBaseArrow) : Prop := by
  rcases x with ⟨X,Y,S,h,k,f,p⟩
  exact letI := h; letI := k; letI := p.down; (f.asOver S).left = f
end JBSchemeBaseComparisonsModels
section JBDivisorialOrderTestsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- two rational functions on a locally Noetherian integral scheme at a point of coheight one -/
abbrev JBDivisorialOrderProduct : Type _ := Σ X : Scheme.{0}, Σ h : PLift (IsIntegral X), letI := h.down; PLift (IsLocallyNoetherian X) × {z : X // Order.coheight z = 1} × X.functionField × X.functionField
noncomputable abbrev JBDivisorialOrderProductProperty (x : JBDivisorialOrderProduct) : Prop := by
  rcases x with ⟨X,h,k,⟨z,p⟩,f,g⟩
  exact letI := h.down; letI := k.down; let v := Scheme.ordHom z p; v (f * g) = v f * v g
/-- an open immersion and opens in its source and target -/
abbrev JBOpenImageAdjunction : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, PLift (IsOpenImmersion f) × X.Opens × Y.Opens
noncomputable abbrev JBOpenImageAdjunctionProperty (x : JBOpenImageAdjunction) : Prop := by
  rcases x with ⟨X,Y,f,h,U,V⟩
  exact letI := h.down; let e := f.opensFunctorAdjunction.homEquiv U V; Function.Bijective e
end JBDivisorialOrderTestsModels
section JBSchemePointCorrespondencesModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a closed point of a scheme locally of finite type over an algebraically closed field -/
abbrev JBClosedPointParam : Type _ := Σ K : Type, Σ k : Field K, letI := k; PLift (IsAlgClosed K) × Σ X : Scheme.{0}, Σ f : X ⟶ Spec (.of K), PLift (LocallyOfFiniteType f) × closedPoints X
noncomputable abbrev JBClosedPointParamProperty (x : JBClosedPointParam) : Prop := by
  rcases x with ⟨K,k,h,X,f,l,x⟩
  exact letI := k; letI := h.down; letI := l.down; let e := pointEquivClosedPoint f; e (e.symm x) = x
/-- a component of the source of an open geometrically irreducible morphism -/
abbrev JBComponentParam : Type _ := Σ X : Scheme.{0}, Σ S : Scheme.{0}, Σ f : X ⟶ S, PLift (GeometricallyIrreducible f) × PLift (IsOpenMap f) × irreducibleComponents X
noncomputable abbrev JBComponentParamProperty (x : JBComponentParam) : Prop := by
  rcases x with ⟨X,S,f,h,o,U⟩
  exact letI := h.down; let e := f.irreducibleComponentsEquiv o.down; e.symm (e U) = U
end JBSchemePointCorrespondencesModels
section JBSpreadingRationalMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a map from the function field spectrum of an integral scheme to a scheme locally of finite type over the same base -/
abbrev JBSpreadingGeneric : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ S : Scheme.{0}, Σ a : X ⟶ S, Σ b : Y ⟶ S, Σ h : PLift (IsIntegral X), letI := h.down; PLift (LocallyOfFiniteType b) × {f : Spec X.functionField ⟶ Y // f ≫ b = X.fromSpecStalk _ ≫ a}
noncomputable abbrev JBSpreadingGenericProperty (x : JBSpreadingGeneric) : Prop := by
  rcases x with ⟨X,Y,S,a,b,h,l,f⟩
  exact letI := h.down; letI := l.down; (Scheme.RationalMap.ofFunctionField a b f.val f.property).fromFunctionField = f.val
/-- a map from the function field spectrum of an integral scheme to a scheme locally of finite type over the same base -/
abbrev JBRationalExtension : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ S : Scheme.{0}, Σ a : X ⟶ S, Σ b : Y ⟶ S, Σ h : PLift (IsIntegral X), letI := h.down; PLift (LocallyOfFiniteType b) × {f : Spec X.functionField ⟶ Y // f ≫ b = X.fromSpecStalk _ ≫ a}
noncomputable abbrev JBRationalExtensionProperty (x : JBRationalExtension) : Prop := by
  rcases x with ⟨X,Y,S,a,b,h,l,f⟩
  exact letI := h.down; letI := l.down; let E := Scheme.RationalMap.equivFunctionField a b; E.symm (E f) = f
end JBSpreadingRationalMapsModels
section JBRelativeRationalMapsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a map over the base from the function field spectrum of an integral scheme to a locally finite type scheme -/
abbrev JBRationalBaseExtension : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ S : Scheme.{0}, Σ a : X.Over S, Σ b : Y.Over S, Σ h : PLift (IsIntegral X), letI := a; letI := b; letI := h.down; PLift (LocallyOfFiniteType (Y ↘ S)) × {f : Spec X.functionField ⟶ Y // f.IsOver S}
noncomputable abbrev JBRationalBaseExtensionProperty (x : JBRationalBaseExtension) : Prop := by
  rcases x with ⟨X,Y,S,a,b,h,l,f⟩
  exact letI := a; letI := b; letI := h.down; letI := l.down; let E := Scheme.RationalMap.equivFunctionFieldOver (X := X) (Y := Y) (S := S); E.symm (E f) = f
/-- a rational map of schemes -/
abbrev JBRationalDomainChart : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, X.RationalMap Y
noncomputable abbrev JBRationalDomainChartProperty (x : JBRationalDomainChart) : Prop := by
  rcases x with ⟨X,Y,f⟩
  exact ∀ x : f.domain.toScheme, x ∈ Set.range (f.openCoverDomain.f (f.openCoverDomain.idx x))
end JBRelativeRationalMapsModels
section JBSchemeCycleWeightsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a scheme morphism with natural weights on the source and target and a point where the weights agree -/
abbrev JBCycleWeightMatch : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ u : X → ℕ, Σ v : Y → ℕ, {x : X // u x = v (f x)}
noncomputable abbrev JBCycleWeightMatchProperty (x : JBCycleWeightMatch) : Prop := by
  rcases x with ⟨X,Y,f,u,v,x,h⟩
  exact AlgebraicCycle.mapCoeff f u v x = f.residueDegree x
/-- a scheme morphism with natural weights on the source and target and a point where the weights differ -/
abbrev JBCycleWeightMismatch : Type _ := Σ X : Scheme.{0}, Σ Y : Scheme.{0}, Σ f : X ⟶ Y, Σ u : X → ℕ, Σ v : Y → ℕ, {x : X // u x ≠ v (f x)}
noncomputable abbrev JBCycleWeightMismatchProperty (x : JBCycleWeightMismatch) : Prop := by
  rcases x with ⟨X,Y,f,u,v,x,h⟩
  exact AlgebraicCycle.mapCoeff f u v x = 0
end JBSchemeCycleWeightsModels
section JBSchemeChartRotationsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- three charts of an open cover of a scheme -/
abbrev JBCoverRotation : Type _ := Σ X : Scheme.{0}, Σ U : Scheme.OpenCover.{0} X, U.I₀ × U.I₀ × U.I₀
noncomputable abbrev JBCoverRotationProperty (x : JBCoverRotation) : Prop := by
  rcases x with ⟨X,U,i,j,k⟩
  exact U.gluedCoverT' i j k ≫ U.gluedCoverT' j k i ≫ U.gluedCoverT' k i j = 𝟙 _
/-- a point of a quasi-affine scheme -/
abbrev JBQuasiAffineChart : Type _ := Σ X : Scheme.{0}, PLift X.IsQuasiAffine × X
noncomputable abbrev JBQuasiAffineChartProperty (x : JBQuasiAffineChart) : Prop := by
  rcases x with ⟨X,h,x⟩
  exact letI := h.down; let U := X.openCoverBasicOpenTop; x ∈ Set.range (U.f (U.idx x))
end JBSchemeChartRotationsModels
section JBSchemeSectionGluingModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
/-- a compatible family of sections of a sheaf on the big Zariski site with a chosen chart -/
abbrev JBSchemeGluedSection : Type _ := Σ D : Scheme.GlueData.{0}, Σ F : CategoryTheory.Sheaf Scheme.zariskiTopology (Type 0), Σ s : ∀ j : D.J, F.obj.obj (Opposite.op (D.U j)), PLift (∀ i j : D.J, F.obj.map (D.f i j).op (s i) = F.obj.map ((D.f j i).op ≫ (D.t i j).op) (s j)) × D.J
noncomputable abbrev JBSchemeGluedSectionProperty (x : JBSchemeGluedSection) : Prop := by
  rcases x with ⟨D,F,s,h,j⟩
  exact F.obj.map (D.ι j).op (D.sheafValGluedMk (F := F) s h.down) = s j
/-- relative gluing data over the directed affine cover with a marked chart -/
abbrev JBBaseGluingArrow : Type _ := Σ S : Scheme.{0}, Σ _d : Scheme.Cover.RelativeGluingData S.directedAffineCover, S.directedAffineCover.I₀
noncomputable abbrev JBBaseGluingArrowProperty (x : JBBaseGluingArrow) : Prop := by
  rcases x with ⟨S,d,i⟩
  exact colimit.ι d.functor i ≫ d.toBase = d.natTrans.app i ≫ S.directedAffineCover.f i
end JBSchemeSectionGluingModels
section JBGroupSchemeAffineChartsModels
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Coalgebra CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonObj
/-- an algebra homomorphism from a bialgebra to a commutative algebra, with convolution -/
abbrev JBAffineGroupSpec : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ T : CommRingCat.{0}, Σ h : Bialgebra R S, Σ k : Algebra R T, letI := h; letI := k; WithConv (S →ₐ[R] T)
noncomputable abbrev JBAffineGroupSpecProperty (x : JBAffineGroupSpec) : Prop := by
  rcases x with ⟨R,S,T,h,k,f⟩
  exact letI := h; letI := k; let e := Spec.mapMulEquiv (R := R) (S := S) (T := T); e.symm (e f) = f
/-- two commutative algebras over the same base -/
abbrev JBAffineTensorPullback : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ T : CommRingCat.{0}, Algebra R S × Algebra R T
noncomputable abbrev JBAffineTensorPullbackProperty (x : JBAffineTensorPullback) : Prop := by
  rcases x with ⟨R,S,T,h,k⟩
  exact letI := h; letI := k; let e := pullbackSpecIso' R S T; e.hom ≫ e.inv = 𝟙 _
end JBGroupSchemeAffineChartsModels
end Leanify.Types
