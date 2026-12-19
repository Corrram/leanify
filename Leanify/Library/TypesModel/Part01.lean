import Leanify.Library.TypesModel.Base

namespace Leanify.Types
variable {α β : Type}

section SparseRestrictions
open scoped Classical
/-- a natural count with finite support and a predicate selecting indices -/
abbrev SparseRestrictionData : Type _ := Σ A : Type, (A → Prop) × (Π₀ _ : A, ℕ)
/-- a finitely supported count on the selected indices -/
abbrev SparseRestrictedValues : Type _ := Σ A : Type, Σ p : A → Prop, Π₀ _ : Subtype p, ℕ
noncomputable abbrev SparseRestriction (x : SparseRestrictionData) : SparseRestrictedValues := ⟨x.1,x.2.1,DFinsupp.subtypeDomain x.2.1 x.2.2⟩
noncomputable abbrev AdditiveRestriction (x : SparseRestrictionData) : SparseRestrictedValues := ⟨x.1,x.2.1,DFinsupp.subtypeDomainAddMonoidHom (β := fun _ : x.1 => ℕ) x.2.1 x.2.2⟩
noncomputable abbrev PulledCounts (x : SparseRestrictionData) : SparseRestrictedValues := ⟨x.1,x.2.1,DFinsupp.comapDomain (Subtype.val : Subtype x.2.1 → x.1) Subtype.val_injective x.2.2⟩
end SparseRestrictions
/-- a linear automorphism of the real line at each index together with a finitely supported real vector -/
abbrev SparseChangeInput : Type _ := Σ A : Type, (A → ℝ ≃ₗ[ℝ] ℝ) × (Π₀ _ : A, ℝ)
/-- a family of real numbers with finite support -/
abbrev SparseChangeValue : Type _ := Σ A : Type, Π₀ _ : A, ℝ
noncomputable abbrev SparseRangeFunction (x : SparseChangeInput) : SparseChangeValue := let e := x.2.1; ⟨x.1,DFinsupp.mapRange (fun i => (e i : ℝ → ℝ)) (fun i => map_zero (e i)) x.2.2⟩
noncomputable abbrev SparseAdditiveMap (x : SparseChangeInput) : SparseChangeValue := let e := x.2.1; ⟨x.1,DFinsupp.mapRange.addMonoidHom (fun i => (e i).toLinearMap.toAddMonoidHom) x.2.2⟩
noncomputable abbrev SparseAdditiveIso (x : SparseChangeInput) : SparseChangeValue := let e := x.2.1; ⟨x.1,DFinsupp.mapRange.addEquiv (fun i => (e i).toAddEquiv) x.2.2⟩
noncomputable abbrev SparseLinearMap (x : SparseChangeInput) : SparseChangeValue := let e := x.2.1; ⟨x.1,DFinsupp.mapRange.linearMap (fun i => (e i).toLinearMap) x.2.2⟩
noncomputable abbrev SparseLinearIso (x : SparseChangeInput) : SparseChangeValue := let e := x.2.1; ⟨x.1,DFinsupp.mapRange.linearEquiv e x.2.2⟩
section SparseIndexLaws
open scoped Classical
abbrev SparseRowsBase : Type 1 := Σ A : Type, A → Type

/-- a finitely supported array on dependent pairs -/
abbrev SparseRowsSource : Type _ := Σ z : SparseRowsBase, (Π₀ _ : Sigma z.2, ℝ)
/-- a finitely supported family of finitely supported rows -/
abbrev SparseRowsTarget : Type _ := Σ z : SparseRowsBase, (Π₀ i : z.1, Π₀ _ : z.2 i, ℝ)
noncomputable abbrev SparseRowsEquiv : SparseRowsSource ≃ SparseRowsTarget := Equiv.sigmaCongrRight fun z => DFinsupp.sigmaCurryEquiv (δ := fun (i : z.1) (_ : z.2 i) => ℝ)
noncomputable abbrev SparseRowsForward (x : SparseRowsSource) : SparseRowsTarget := SparseRowsEquiv x
noncomputable abbrev SparseRowsBackward (x : SparseRowsTarget) : SparseRowsSource := SparseRowsEquiv.symm x
abbrev SparseLinearRowsBase : Type 1 := Σ A : Type, A → Type

/-- a real array on dependent pairs with finite support -/
abbrev SparseLinearRowsSource : Type _ := Σ z : SparseLinearRowsBase, (Π₀ _ : Sigma z.2, ℝ)
/-- the real vector of rows under the linear currying equivalence -/
abbrev SparseLinearRowsTarget : Type _ := Σ z : SparseLinearRowsBase, (Π₀ i : z.1, Π₀ _ : z.2 i, ℝ)
noncomputable abbrev SparseLinearRowsEquiv : SparseLinearRowsSource ≃ SparseLinearRowsTarget := Equiv.sigmaCongrRight fun z => (DFinsupp.sigmaCurryLEquiv (R := ℝ) (M := fun (i : z.1) (_ : z.2 i) => ℝ)).toEquiv
noncomputable abbrev SparseLinearRowsForward (x : SparseLinearRowsSource) : SparseLinearRowsTarget := SparseLinearRowsEquiv x
noncomputable abbrev SparseLinearRowsBackward (x : SparseLinearRowsTarget) : SparseLinearRowsSource := SparseLinearRowsEquiv.symm x
abbrev LinearTableRowsBase : Type 1 := Type × Type

/-- a real vector indexed by a product with finite support -/
abbrev LinearTableRowsSource : Type _ := Σ z : LinearTableRowsBase, (z.1 × z.2 →₀ ℝ)
/-- a family of real row vectors with finite support -/
abbrev LinearTableRowsTarget : Type _ := Σ z : LinearTableRowsBase, (z.1 →₀ z.2 →₀ ℝ)
noncomputable abbrev LinearTableRowsEquiv : LinearTableRowsSource ≃ LinearTableRowsTarget := Equiv.sigmaCongrRight fun z => (Finsupp.curryLinearEquiv (R := ℝ) (M := ℝ) (α := z.1) (β := z.2)).toEquiv
noncomputable abbrev LinearTableRowsForward (x : LinearTableRowsSource) : LinearTableRowsTarget := LinearTableRowsEquiv x
noncomputable abbrev LinearTableRowsBackward (x : LinearTableRowsTarget) : LinearTableRowsSource := LinearTableRowsEquiv.symm x
end SparseIndexLaws
section CongruenceLevels
open CongruenceSubgroup
/-- a positive integer used as a modulus -/
abbrev PositiveGroupLevel : Type _ := {n : ℕ // n ≠ 0}
/-- a subgroup of the integral special linear group of degree two -/
abbrev ModularSubgroup : Type _ := Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)
/-- a level and an integral determinant one matrix with its lower left entry divisible by the level -/
abbrev GammaZeroMember : Type _ := Σ n : PositiveGroupLevel, ↥(Gamma0 n.val)
noncomputable abbrev PrincipalLevelGroup (n : PositiveGroupLevel) : ModularSubgroup := Gamma n.val
noncomputable abbrev TriangularLevelGroup (n : PositiveGroupLevel) : ModularSubgroup := Gamma0 n.val
noncomputable abbrev UnipotentLevelGroup (n : PositiveGroupLevel) : ModularSubgroup := Gamma1 n.val
noncomputable abbrev ModularCongruence (H : ModularSubgroup) : Prop := IsCongruenceSubgroup H
noncomputable abbrev GammaOneKernel (x : GammaZeroMember) : Prop := x.2 ∈ Gamma1' x.1.val
noncomputable abbrev UnitLowerRight (x : GammaZeroMember) : Prop := Gamma0Map x.1.val x.2 = 1
end CongruenceLevels
/-- a subgroup of the invertible real matrices of size two -/
abbrev RealPlaneGroup : Type _ := Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ)
/-- a real plane matrix group whose additive subgroup of strict periods is discrete -/
abbrev DiscretePeriodGroup : Type _ := {H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) // DiscreteTopology H.strictPeriods}
/-- an additive subgroup of the real line -/
abbrev RealPeriodGroup : Type _ := AddSubgroup ℝ
noncomputable abbrev AddNegativeIdentity (H : RealPlaneGroup) : RealPlaneGroup := H.adjoinNegOne
noncomputable abbrev StrictPeriodGroup (H : RealPlaneGroup) : RealPeriodGroup := H.strictPeriods
noncomputable abbrev OrdinaryPeriodGroup (H : RealPlaneGroup) : RealPeriodGroup := H.periods
noncomputable abbrev PositivePeriodGenerator (H : DiscretePeriodGroup) : ℝ := H.val.strictWidthInfty
noncomputable abbrev DetExactlyOne (H : RealPlaneGroup) : Prop := Subgroup.HasDetOne H
noncomputable abbrev DetAbsoluteOne (H : RealPlaneGroup) : Prop := Subgroup.HasDetPlusMinusOne H
noncomputable abbrev ArithmeticPlaneGroup (H : RealPlaneGroup) : Prop := Subgroup.IsArithmetic H
abbrev EmbeddedNumberField := Σ K : Type, Σ _ : Field K, K →+* ℂ
/-- a field with an embedding into the complex numbers -/
abbrev FieldComplexPlace : Type _ := EmbeddedNumberField
noncomputable abbrev ConjFieldPlace (x : FieldComplexPlace) : FieldComplexPlace := by
  let : Field x.1 := x.2.1
  exact ⟨x.1, x.2.1, NumberField.ComplexEmbedding.conjugate x.2.2⟩
noncomputable abbrev RealFieldPlace (x : FieldComplexPlace) : Prop := by
  let : Field x.1 := x.2.1
  exact NumberField.ComplexEmbedding.IsReal x.2.2
/-- a complex embedding and an automorphism of a field over its base -/
abbrev AlgebraConjugation : Type _ := Σ K : Type, Σ _ : Field K, Σ k : Type, Σ _ : Field k, Σ _ : Algebra k K, (K →+* ℂ) × (K ≃ₐ[k] K)
noncomputable abbrev ActsAsConjugation (x : AlgebraConjugation) : Prop := by
  rcases x with ⟨K, f, k, g, a, φ, σ⟩
  exact NumberField.ComplexEmbedding.IsConj φ σ
noncomputable abbrev RestrictedBasePlace (x : AlgebraConjugation) : FieldComplexPlace := by
  rcases x with ⟨K, f, k, g, a, φ, σ⟩
  exact ⟨k, g, φ.comp (algebraMap k K)⟩
/-- a language with a set of small structures for that language -/
abbrev FirstOrderFamily : Type _ := Σ L : FirstOrder.Language.{0,0}, Set (CategoryTheory.Bundled.{0} L.Structure)
noncomputable abbrev FraisseFamily (x : FirstOrderFamily) : Prop := FirstOrder.Language.IsFraisse x.2
noncomputable abbrev JointFamily (x : FirstOrderFamily) : Prop := FirstOrder.Language.JointEmbedding x.2
noncomputable abbrev HereditaryFamily (x : FirstOrderFamily) : Prop := FirstOrder.Language.Hereditary x.2
noncomputable abbrev AmalgamationFamily (x : FirstOrderFamily) : Prop := FirstOrder.Language.Amalgamation x.2
abbrev SmallStructure := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, L.Structure M
/-- a subset of a structure in a given first order language -/
abbrev FirstOrderSubset : Type _ := Σ s : SmallStructure, Set s.2.1
/-- a substructure of a structure in a given first order language -/
abbrev FirstOrderSubobject : Type _ := Σ s : SmallStructure, @FirstOrder.Language.Substructure s.1 s.2.1 s.2.2
noncomputable abbrev GeneratedFirstOrder (x : FirstOrderSubset) : FirstOrderSubobject := by
  let : x.1.1.Structure x.1.2.1 := x.1.2.2
  exact ⟨x.1, FirstOrder.Language.Substructure.closure x.1.1 x.2⟩
noncomputable abbrev UnderlyingFirstOrder (x : FirstOrderSubobject) : FirstOrderSubset := by
  let : x.1.1.Structure x.1.2.1 := x.1.2.2
  exact ⟨x.1, x.2.carrier⟩
abbrev StructureArrowBase := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ N : Type, Σ _ : L.Structure M, Σ _ : L.Structure N, FirstOrder.Language.Hom L M N
/-- a homomorphism of first order structures and a substructure of its source -/
abbrev FirstOrderSource : Type _ := Σ s : StructureArrowBase, @FirstOrder.Language.Substructure s.1 s.2.1 s.2.2.2.1
/-- a homomorphism of first order structures and a substructure of its target -/
abbrev FirstOrderTarget : Type _ := Σ s : StructureArrowBase, @FirstOrder.Language.Substructure s.1 s.2.2.1 s.2.2.2.2.1
noncomputable abbrev FirstOrderImage (x : FirstOrderSource) : FirstOrderTarget := by
  rcases x with ⟨⟨L, M, N, s, t, f⟩, S⟩
  exact ⟨⟨L, M, N, s, t, f⟩, S.map f⟩
noncomputable abbrev FirstOrderInverse (x : FirstOrderTarget) : FirstOrderSource := by
  rcases x with ⟨⟨L, M, N, s, t, f⟩, S⟩
  exact ⟨⟨L, M, N, s, t, f⟩, S.comap f⟩
/-- a language with a distinguished comparison, a carrier with a comparison and a compatible interpretation of the pure order language, and an interpretation of the larger language -/
abbrev OrderExpansionTest : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ _ : L.IsOrdered, Σ M : Type, Σ _ : LE M, Σ _ : FirstOrder.Language.order.Structure M, Σ _ : PLift (FirstOrder.Language.order.OrderedStructure M), L.Structure M
noncomputable abbrev ExtendsOrder (x : OrderExpansionTest) : Prop := by
  rcases x with ⟨L, i, M, r, o, h, s⟩
  exact (FirstOrder.Language.orderLHom L).IsExpansionOn M
noncomputable abbrev InterpretsOrder (x : OrderExpansionTest) : Prop := by
  rcases x with ⟨L, i, M, r, o, h, s⟩
  exact L.OrderedStructure M
/-- a first order structure compatible with an equivalence relation, a relation symbol and a tuple of representatives -/
abbrev QuotientRelationTest : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ s : Setoid M, Σ _ : L.Prestructure s, Σ n : ℕ, L.Relations n × (Fin n → M)
noncomputable abbrev HoldsBeforeQuotient (z : QuotientRelationTest) : Prop := by
  rcases z with ⟨L, M, s, p, n, r, x⟩
  exact @FirstOrder.Language.Structure.RelMap L M p.toStructure n r x
noncomputable abbrev HoldsAfterQuotient (z : QuotientRelationTest) : Prop := by
  rcases z with ⟨L, M, s, p, n, r, x⟩
  exact FirstOrder.Language.Structure.RelMap r (fun j => (⟦x j⟧ : Quotient s))
abbrev PartitionShape := ℕ × ℕ × ℕ
/-- two real matrices with a common column count -/
abbrev RowPartitionPair : Type _ := Σ s : PartitionShape, Matrix (Fin s.1) (Fin s.2.2) ℝ × Matrix (Fin s.2.1) (Fin s.2.2) ℝ
/-- a real matrix with two consecutive row blocks -/
abbrev RowPartitionMatrix : Type _ := Σ s : PartitionShape, Matrix ((Fin s.1) ⊕ (Fin s.2.1)) (Fin s.2.2) ℝ
noncomputable abbrev RowBlockJoin (x : RowPartitionPair) : RowPartitionMatrix := ⟨x.1, Matrix.fromRows x.2.1 x.2.2⟩
noncomputable abbrev RowBlockSplit (x : RowPartitionMatrix) : RowPartitionPair := ⟨x.1, x.2.toRows₁, x.2.toRows₂⟩
/-- two real matrices with a common row count -/
abbrev ColumnPartitionPair : Type _ := Σ s : PartitionShape, Matrix (Fin s.2.2) (Fin s.1) ℝ × Matrix (Fin s.2.2) (Fin s.2.1) ℝ
/-- a real matrix with two consecutive column blocks -/
abbrev ColumnPartitionMatrix : Type _ := Σ s : PartitionShape, Matrix (Fin s.2.2) ((Fin s.1) ⊕ (Fin s.2.1)) ℝ
noncomputable abbrev ColumnBlockJoin (x : ColumnPartitionPair) : ColumnPartitionMatrix := ⟨x.1, Matrix.fromCols x.2.1 x.2.2⟩
noncomputable abbrev ColumnBlockSplit (x : ColumnPartitionMatrix) : ColumnPartitionPair := ⟨x.1, x.2.toCols₁, x.2.toCols₂⟩
abbrev FiniteBlockShape := Σ n : ℕ, Fin n → ℕ
abbrev LocalBlockIndex (s : FiniteBlockShape) (i : Fin s.1) := Fin (s.2 i)
abbrev TotalBlockIndex (s : FiniteBlockShape) := Σ i : Fin s.1, LocalBlockIndex s i
/-- a finite family of square real matrices with specified sizes -/
abbrev VaryingDiagonal : Type _ := Σ s : FiniteBlockShape, ∀ i, Matrix (LocalBlockIndex s i) (LocalBlockIndex s i) ℝ
/-- a square real matrix with the same block partition of rows and columns -/
abbrev PartitionedSquareMatrix : Type _ := Σ s : FiniteBlockShape, Matrix (TotalBlockIndex s) (TotalBlockIndex s) ℝ
noncomputable abbrev VaryingJoin (x : VaryingDiagonal) : PartitionedSquareMatrix := ⟨x.1, Matrix.blockDiagonal' x.2⟩
noncomputable abbrev VaryingAddJoin (x : VaryingDiagonal) : PartitionedSquareMatrix := ⟨x.1, (Matrix.blockDiagonal'AddMonoidHom (LocalBlockIndex x.1) (LocalBlockIndex x.1) ℝ) x.2⟩
noncomputable abbrev VaryingMulJoin (x : VaryingDiagonal) : PartitionedSquareMatrix := ⟨x.1, (Matrix.blockDiagonal'RingHom (LocalBlockIndex x.1) ℝ) x.2⟩
noncomputable abbrev VaryingExtract (x : PartitionedSquareMatrix) : VaryingDiagonal := ⟨x.1, Matrix.blockDiag' x.2⟩
noncomputable abbrev VaryingAddExtract (x : PartitionedSquareMatrix) : VaryingDiagonal := ⟨x.1, (Matrix.blockDiag'AddMonoidHom (LocalBlockIndex x.1) (LocalBlockIndex x.1) ℝ) x.2⟩
/-- a prefix closed tree and a finite word over its alphabet -/
abbrev TreeAndPrefix : Type _ := Σ A : Type, Descriptive.tree A × List A
noncomputable abbrev GraftPrefix (x : TreeAndPrefix) : TreeAndPrefix := ⟨x.1, Descriptive.Tree.pullSub x.2.1 x.2.2, x.2.2⟩
noncomputable abbrev ReadSubtree (x : TreeAndPrefix) : TreeAndPrefix := ⟨x.1, Descriptive.Tree.subAt x.2.1 x.2.2, x.2.2⟩
/-- a tree, a cut length and a node of the tree -/
abbrev TreeCutNode : Type _ := Σ A : Type, Σ T : Descriptive.tree A, ℕ × ↥T
noncomputable abbrev TreeCutTake (x : TreeCutNode) : TreeCutNode := ⟨x.1, x.2.1, x.2.2.1, Descriptive.Tree.take x.2.2.1 x.2.2.2⟩
noncomputable abbrev TreeCutDrop (x : TreeCutNode) : TreeCutNode := ⟨x.1, _, x.2.2.1, Descriptive.Tree.drop x.2.1 x.2.2.1 x.2.2.2⟩
noncomputable abbrev TreeCutLength (x : TreeCutNode) : ℝ := x.2.2.2.val.length
/-- an alphabet together with a set of words -/
abbrev AutomatonLanguage : Type _ := Σ A : Type, Language A
/-- a deterministic automaton with specified alphabet and state space, possibly infinite -/
abbrev DeterministicMachine : Type _ := Σ A S : Type, DFA A S
/-- a nondeterministic automaton with specified alphabet and state space, possibly infinite -/
abbrev NondeterministicMachine : Type _ := Σ A S : Type, NFA A S
/-- two deterministic automata over the same alphabet -/
abbrev MachinePair : Type _ := Σ A S T : Type, DFA A S × DFA A T
noncomputable abbrev DetAccepted (x : DeterministicMachine) : AutomatonLanguage := ⟨x.1, x.2.2.accepts⟩
noncomputable abbrev NondetAccepted (x : NondeterministicMachine) : AutomatonLanguage := ⟨x.1, x.2.2.accepts⟩
noncomputable abbrev SubsetMachine (x : NondeterministicMachine) : DeterministicMachine := ⟨x.1, _, x.2.2.toDFA⟩
noncomputable abbrev QuotientMachine (x : AutomatonLanguage) : DeterministicMachine := ⟨x.1, _, x.2.toDFA⟩
noncomputable abbrev UnionMachine (x : MachinePair) : DeterministicMachine := ⟨x.1, _, x.2.2.2.1.union x.2.2.2.2⟩
noncomputable abbrev UnionAccepted (x : MachinePair) : AutomatonLanguage := ⟨x.1, x.2.2.2.1.accepts ⊔ x.2.2.2.2.accepts⟩
noncomputable abbrev IntersectionMachine (x : MachinePair) : DeterministicMachine := ⟨x.1, _, x.2.2.2.1.inter x.2.2.2.2⟩
noncomputable abbrev IntersectionAccepted (x : MachinePair) : AutomatonLanguage := ⟨x.1, x.2.2.2.1.accepts ⊓ x.2.2.2.2.accepts⟩
/-- an automaton allowing silent moves, two states and an optional letter -/
abbrev SilentStep : Type _ := Σ A S : Type, εNFA A S × S × S × Option A
noncomputable abbrev IsSingleStepPath (z : SilentStep) : Prop := by
  rcases z with ⟨A, S, M, p, q, a⟩
  exact M.IsPath p q [a]
noncomputable abbrev IsAllowedTransition (z : SilentStep) : Prop := by
  rcases z with ⟨A, S, M, p, q, a⟩
  exact q ∈ M.step p a
/-- a deterministic automaton, an input substitution and a state equivalence -/
abbrev AutomatonChange : Type _ := Σ A B S T : Type, DFA A S × (B → A) × (S ≃ T)
/-- an alphabet, a state space and a deterministic automaton with those types -/
abbrev ChangedMachine : Type _ := Σ A S : Type, DFA A S
noncomputable abbrev StateThenInput (x : AutomatonChange) : ChangedMachine := by
  rcases x with ⟨A, B, S, T, M, f, g⟩
  exact ⟨B, T, (DFA.reindex g M).comap f⟩
noncomputable abbrev InputThenState (x : AutomatonChange) : ChangedMachine := by
  rcases x with ⟨A, B, S, T, M, f, g⟩
  exact ⟨B, T, DFA.reindex g (M.comap f)⟩
/-- a partial natural valued function of two natural numbers -/
abbrev BinaryPartialComputation : Type _ := ℕ → PFun ℕ ℕ
noncomputable abbrev SwapPartialComputation (f : BinaryPartialComputation) : BinaryPartialComputation := fun x y => f y x
noncomputable abbrev BinaryPartialRecursive (f : BinaryPartialComputation) : Prop := Partrec₂ f
/-- a number of summands and a prescribed natural total -/
abbrev SumSpecification : Type _ := ℕ × ℕ
/-- a list of natural tuples of a common length -/
abbrev OrderedDecompositions : Type _ := Σ k : ℕ, List (Fin k → ℕ)
/-- a multiset of natural tuples of a common length -/
abbrev UnorderedDecompositions : Type _ := Σ k : ℕ, Multiset (Fin k → ℕ)
/-- a natural number to decompose -/
abbrev NaturalTotal : Type _ := ℕ
/-- a list of pairs of natural numbers -/
abbrev PairListing : Type _ := List (ℕ × ℕ)
/-- a multiset of pairs of natural numbers -/
abbrev PairCollection : Type _ := Multiset (ℕ × ℕ)
noncomputable abbrev TupleSumList (a : SumSpecification) : OrderedDecompositions := ⟨a.1, List.Nat.antidiagonalTuple a.1 a.2⟩
noncomputable abbrev TupleSumMultiset (a : SumSpecification) : UnorderedDecompositions := ⟨a.1, Multiset.Nat.antidiagonalTuple a.1 a.2⟩
noncomputable abbrev TupleSumForget (a : OrderedDecompositions) : UnorderedDecompositions := ⟨a.1, a.2⟩
noncomputable abbrev PairSumList (a : NaturalTotal) : PairListing := List.Nat.antidiagonal a
noncomputable abbrev PairSumMultiset (a : NaturalTotal) : PairCollection := Multiset.Nat.antidiagonal a
noncomputable abbrev PairSumForget (a : PairListing) : PairCollection := ↑a
abbrev GradedTupleBase : Type := ℕ

/-- a tuple of natural numbers of given length with its sum recorded -/
abbrev GradedTupleSource : Type _ := Σ z : GradedTupleBase, Σ n, ↥(Finset.Nat.antidiagonalTuple z n)
/-- a natural tuple of the same length -/
abbrev GradedTupleTarget : Type _ := Σ z : GradedTupleBase, Fin z → ℕ
noncomputable abbrev GradedTupleEquiv : GradedTupleSource ≃ GradedTupleTarget := Equiv.sigmaCongrRight fun z => Finset.Nat.sigmaAntidiagonalTupleEquivTuple z
noncomputable abbrev GradedTupleForward (x : GradedTupleSource) : GradedTupleTarget := GradedTupleEquiv x
noncomputable abbrev GradedTupleBackward (x : GradedTupleTarget) : GradedTupleSource := GradedTupleEquiv.symm x
/-- two partial functions on a common source, an input and a proposed pair of outputs -/
abbrev PartialGraphPairInput : Type _ := Σ A B C : Type, PFun A B × PFun A C × A × (B × C)
/-- a partial step returning either an output or the next state, an initial state and a proposed output -/
abbrev PartialLoopTest : Type _ := Σ A B : Type, PFun A (B ⊕ A) × A × B
noncomputable abbrev PairedAtInput (x : PartialGraphPairInput) : Prop := by
  rcases x with ⟨A, B, C, f, g, a, y⟩
  exact y ∈ f.prodLift g a
noncomputable abbrev ProductAtDiagonal (x : PartialGraphPairInput) : Prop := by
  rcases x with ⟨A, B, C, f, g, a, y⟩
  exact y ∈ f.prodMap g (a,a)
noncomputable abbrev ImmediateReturn (x : PartialLoopTest) : Prop := by
  rcases x with ⟨A, B, f, a, y⟩
  exact Sum.inl y ∈ f a
noncomputable abbrev EventualReturn (x : PartialLoopTest) : Prop := by
  rcases x with ⟨A, B, f, a, y⟩
  exact y ∈ f.fix a
abbrev SparseFibresBase : Type 1 := Σ I : Type, Σ _J : I → Type, Σ M : Type, Zero M

/-- a finitely supported array on a disjoint union with a specified zero in the value type -/
abbrev SparseFibresSource : Type _ := Σ z : SparseFibresBase, let _ := z.2.2.2; DFinsupp (fun _ : Σ i, z.2.1 i => z.2.2.1)
/-- a finitely supported family of finitely supported arrays on the fibres -/
abbrev SparseFibresTarget : Type _ := Σ z : SparseFibresBase, let _ := z.2.2.2; DFinsupp (fun i => DFinsupp (fun _ : z.2.1 i => z.2.2.1))
noncomputable abbrev SparseFibresEquiv : SparseFibresSource ≃ SparseFibresTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2; let _ := Classical.typeDecidableEq z.1; DFinsupp.sigmaCurryEquiv (δ := fun i (_ : z.2.1 i) => z.2.2.1)
noncomputable abbrev SparseFibresForward (x : SparseFibresSource) : SparseFibresTarget := let _ := x.1.2.2.2; let _ := Classical.typeDecidableEq x.1.1; ⟨x.1, DFinsupp.sigmaCurry (δ := fun i (_ : x.1.2.1 i) => x.1.2.2.1) x.2⟩
noncomputable abbrev SparseFibresBackward (x : SparseFibresTarget) : SparseFibresSource := let _ := x.1.2.2.2; let _ := Classical.typeDecidableEq x.1.1; ⟨x.1, DFinsupp.sigmaUncurry (δ := fun i (_ : x.1.2.1 i) => x.1.2.2.1) x.2⟩
abbrev SparseFibreSplitBase : Type 1 := Σ I : Type, I → Type

/-- a finitely supported real vector on a disjoint union -/
abbrev SparseFibreSplitSource : Type _ := Σ z : SparseFibreSplitBase, Finsupp (Σ i, z.2 i) ℝ
/-- a finitely supported family of finitely supported vectors -/
abbrev SparseFibreSplitTarget : Type _ := Σ z : SparseFibreSplitBase, DFinsupp (fun i => Finsupp (z.2 i) ℝ)
noncomputable abbrev SparseFibreSplitEquiv : SparseFibreSplitSource ≃ SparseFibreSplitTarget := Equiv.sigmaCongrRight fun z => sigmaFinsuppEquivDFinsupp (η := z.2) (N := ℝ)
noncomputable abbrev SparseFibreSplitForward (x : SparseFibreSplitSource) : SparseFibreSplitTarget := SparseFibreSplitEquiv x
noncomputable abbrev SparseFibreSplitBackward (x : SparseFibreSplitTarget) : SparseFibreSplitSource := SparseFibreSplitEquiv.symm x
noncomputable abbrev LinearSparseSplit (x : SparseFibreSplitSource) : SparseFibreSplitTarget := ⟨x.1, sigmaFinsuppLequivDFinsupp (η := x.1.2) ℝ x.2⟩
abbrev BundledInjectionBase : Type 1 := Type × Type

/-- a map between specified types with a proof of injectivity -/
abbrev BundledInjectionSource : Type _ := Σ z : BundledInjectionBase, {f : z.1 → z.2 // Function.Injective f}
/-- an embedding between the same types -/
abbrev BundledInjectionTarget : Type _ := Σ z : BundledInjectionBase, z.1 ↪ z.2
noncomputable abbrev BundledInjectionEquiv : BundledInjectionSource ≃ BundledInjectionTarget := Equiv.sigmaCongrRight fun z => Equiv.subtypeInjectiveEquivEmbedding z.1 z.2
noncomputable abbrev BundledInjectionForward (x : BundledInjectionSource) : BundledInjectionTarget := BundledInjectionEquiv x
noncomputable abbrev BundledInjectionBackward (x : BundledInjectionTarget) : BundledInjectionSource := BundledInjectionEquiv.symm x
abbrev BundledBijectionBase : Type 1 := Type × Type

/-- a map between specified types with a proof of bijectivity -/
abbrev BundledBijectionSource : Type _ := Σ z : BundledBijectionBase, {f : z.1 → z.2 // Function.Bijective f}
/-- an equivalence between the same types -/
abbrev BundledBijectionTarget : Type _ := Σ z : BundledBijectionBase, z.1 ≃ z.2
noncomputable abbrev BundledBijectionEquiv : BundledBijectionSource ≃ BundledBijectionTarget := Equiv.sigmaCongrRight fun _ => Equiv.bijectiveEquiv
noncomputable abbrev BundledBijectionForward (x : BundledBijectionSource) : BundledBijectionTarget := BundledBijectionEquiv x
noncomputable abbrev BundledBijectionBackward (x : BundledBijectionTarget) : BundledBijectionSource := BundledBijectionEquiv.symm x
abbrev SurjEmbeddingBase : Type 1 := Type × Type

/-- an embedding with a proof of surjectivity -/
abbrev SurjEmbeddingSource : Type _ := Σ z : SurjEmbeddingBase, {f : z.1 ↪ z.2 // Function.Surjective f}
/-- the corresponding equivalence -/
abbrev SurjEmbeddingTarget : Type _ := Σ z : SurjEmbeddingBase, z.1 ≃ z.2
noncomputable abbrev SurjEmbeddingEquiv : SurjEmbeddingSource ≃ SurjEmbeddingTarget := Equiv.sigmaCongrRight fun _ => Equiv.embeddingSurjectiveEquiv
noncomputable abbrev SurjEmbeddingForward (x : SurjEmbeddingSource) : SurjEmbeddingTarget := SurjEmbeddingEquiv x
noncomputable abbrev SurjEmbeddingBackward (x : SurjEmbeddingTarget) : SurjEmbeddingSource := SurjEmbeddingEquiv.symm x
abbrev InjectionTailBase : Type 1 := ℕ × Type

/-- an embedding of a nonempty finite ordinal -/
abbrev InjectionTailSource : Type _ := Σ z : InjectionTailBase, Fin (z.1 + 1) ↪ z.2
/-- a tail embedding together with an element outside its range -/
abbrev InjectionTailTarget : Type _ := Σ z : InjectionTailBase, Σ e : Fin z.1 ↪ z.2, {i // i ∉ Set.range e}
noncomputable abbrev InjectionTailEquiv : InjectionTailSource ≃ InjectionTailTarget := Equiv.sigmaCongrRight fun z => Equiv.embeddingFinSucc z.1 z.2
noncomputable abbrev InjectionTailForward (x : InjectionTailSource) : InjectionTailTarget := InjectionTailEquiv x
noncomputable abbrev InjectionTailBackward (x : InjectionTailTarget) : InjectionTailSource := InjectionTailEquiv.symm x
abbrev DependentGraphSectionBase : Type 1 := Σ I : Type, I → Type

/-- a section of a family of types -/
abbrev DependentGraphSectionSource : Type _ := Σ z : DependentGraphSectionBase, ∀ i, z.2 i
/-- a right inverse of the projection of the dependent sum -/
abbrev DependentGraphSectionTarget : Type _ := Σ z : DependentGraphSectionBase, {f : z.1 → Σ i, z.2 i // ∀ i, (f i).1 = i}
noncomputable abbrev DependentGraphSectionEquiv : DependentGraphSectionSource ≃ DependentGraphSectionTarget := Equiv.sigmaCongrRight fun z => Equiv.piEquivSubtypeSigma z.1 z.2
noncomputable abbrev DependentGraphSectionForward (x : DependentGraphSectionSource) : DependentGraphSectionTarget := DependentGraphSectionEquiv x
noncomputable abbrev DependentGraphSectionBackward (x : DependentGraphSectionTarget) : DependentGraphSectionSource := DependentGraphSectionEquiv.symm x
abbrev ReverseEquivalenceBase : Type 1 := Type × Type

/-- an equivalence in the specified direction -/
abbrev ReverseEquivalenceSource : Type _ := Σ z : ReverseEquivalenceBase, z.1 ≃ z.2
/-- an equivalence in the opposite direction -/
abbrev ReverseEquivalenceTarget : Type _ := Σ z : ReverseEquivalenceBase, z.2 ≃ z.1
noncomputable abbrev ReverseEquivalenceEquiv : ReverseEquivalenceSource ≃ ReverseEquivalenceTarget := Equiv.sigmaCongrRight fun z => Equiv.symmEquiv z.1 z.2
noncomputable abbrev ReverseEquivalenceForward (x : ReverseEquivalenceSource) : ReverseEquivalenceTarget := ReverseEquivalenceEquiv x
noncomputable abbrev ReverseEquivalenceBackward (x : ReverseEquivalenceTarget) : ReverseEquivalenceSource := ReverseEquivalenceEquiv.symm x
/-- two small quivers with maps on vertices and arrows preserving endpoints -/
abbrev QuiverMapping : Type _ := Σ U V : Type, Σ _ : Quiver.{1} U, Σ _ : Quiver.{1} V, Prefunctor U V
noncomputable abbrev QuiverPostIdentity (x : QuiverMapping) : QuiverMapping := by
  rcases x with ⟨U, V, u, v, F⟩
  exact ⟨U, V, u, v, F.comp (Prefunctor.id V)⟩
noncomputable abbrev QuiverPreIdentity (x : QuiverMapping) : QuiverMapping := by
  rcases x with ⟨U, V, u, v, F⟩
  exact ⟨U, V, u, v, (Prefunctor.id U).comp F⟩
/-- a finite set of triples and a marked triple from the three parts -/
abbrev TripleGraphInput : Type _ := Σ A B C : Type, Finset (A × B × C) × A × B × C
noncomputable abbrev MarkedTripleMember (x : TripleGraphInput) : Prop := by
  rcases x with ⟨A, B, C, t, a, b, c⟩
  exact (a,b,c) ∈ t
noncomputable abbrev MarkedFirstSecond (x : TripleGraphInput) : Prop := by
  rcases x with ⟨A, B, C, t, a, b, c⟩
  exact (SimpleGraph.TripartiteFromTriangles.graph t).Adj (Sum3.in₀ a) (Sum3.in₁ b)
noncomputable abbrev MarkedFirstThird (x : TripleGraphInput) : Prop := by
  rcases x with ⟨A, B, C, t, a, b, c⟩
  exact (SimpleGraph.TripartiteFromTriangles.graph t).Adj (Sum3.in₀ a) (Sum3.in₂ c)
noncomputable abbrev MarkedSecondThird (x : TripleGraphInput) : Prop := by
  rcases x with ⟨A, B, C, t, a, b, c⟩
  exact (SimpleGraph.TripartiteFromTriangles.graph t).Adj (Sum3.in₁ b) (Sum3.in₂ c)
/-- a simple graph, a vertex and an unordered pair of vertices -/
abbrev GraphIncidenceQuery : Type _ := Σ V : Type, SimpleGraph V × V × Sym2 V
noncomputable abbrev GraphIncidenceEntry (x : GraphIncidenceQuery) : ℝ := by
  classical
  exact x.2.1.incMatrix ℝ x.2.2.1 x.2.2.2
noncomputable abbrev GraphIncidenceHolds (x : GraphIncidenceQuery) : Prop := x.2.2.2 ∈ x.2.1.incidenceSet x.2.2.1
/-- two subgraphs of one simple graph -/
abbrev CommonSubgraphs : Type _ := Σ V : Type, Σ G : SimpleGraph V, G.Subgraph × G.Subgraph
/-- a subgraph and a further subgraph of its underlying graph -/
abbrev NestedSubgraphsData : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ H : G.Subgraph, H.coe.Subgraph
/-- a simple graph and one of its subgraphs -/
abbrev AmbientSubgraph : Type _ := Σ V : Type, Σ G : SimpleGraph V, G.Subgraph
noncomputable abbrev GraphInnerRestrict (x : CommonSubgraphs) : NestedSubgraphsData := ⟨x.1, x.2.1, x.2.2.1, x.2.2.1.restrict x.2.2.2⟩
noncomputable abbrev GraphOuterMap (x : NestedSubgraphsData) : AmbientSubgraph := ⟨x.1, x.2.1, SimpleGraph.Subgraph.coeSubgraph x.2.2.2⟩
noncomputable abbrev GraphCommonPart (x : CommonSubgraphs) : AmbientSubgraph := ⟨x.1, x.2.1, x.2.2.1 ⊓ x.2.2.2⟩
/-- a subgraph with a vertex in it -/
abbrev SubgraphVertexPoint : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ H : G.Subgraph, ↥H.verts
/-- a simple graph and a distinguished vertex -/
abbrev SimpleGraphPoint : Type _ := Σ V : Type, SimpleGraph V × V
noncomputable abbrev DirectVertexMap (x : SubgraphVertexPoint) : SimpleGraphPoint := by
  rcases x with ⟨V, G, H, v, hv⟩
  exact ⟨V, G, H.hom (H.vert v hv)⟩
noncomputable abbrev SpanningVertexMap (x : SubgraphVertexPoint) : SimpleGraphPoint := by
  rcases x with ⟨V, G, H, v, hv⟩
  exact ⟨V, G, H.spanningHom (H.coeEmbeddingSpanningCoe (H.vert v hv))⟩
/-- a graph partition into independent sets with two marked vertices and a proposed bound on the number of parts -/
abbrev PartitionedGraphQuery : Type _ := Σ V : Type, Σ G : SimpleGraph V, G.Partition × V × V × ℕ
noncomputable abbrev PartitionAdj (x : PartitionedGraphQuery) : Prop := by
  rcases x with ⟨V, G, P, v, w, n⟩
  exact G.Adj v w
noncomputable abbrev PartitionDistinct (x : PartitionedGraphQuery) : Prop := by
  rcases x with ⟨V, G, P, v, w, n⟩
  exact P.partOfVertex v ≠ P.partOfVertex w
noncomputable abbrev PartitionBound (x : PartitionedGraphQuery) : Prop := by
  rcases x with ⟨V, G, P, v, w, n⟩
  exact P.PartsCardLe n
noncomputable abbrev PartitionExists (x : PartitionedGraphQuery) : Prop := by
  rcases x with ⟨V, G, P, v, w, n⟩
  exact G.Partitionable n
/-- a family of parts with two vertices from its disjoint union -/
abbrev MultipartitePair : Type _ := Σ I : Type, Σ V : I → Type, (Σ i, V i) × (Σ i, V i)
/-- a graph with two marked vertices to lift to opposite sides of its bipartite double cover -/
abbrev DoubleCoverPair : Type _ := Σ V : Type, SimpleGraph V × V × V
noncomputable abbrev MultipartiteEdge (z : MultipartitePair) : Prop := by
  rcases z with ⟨I, V, x, y⟩
  exact (SimpleGraph.completeMultipartiteGraph V).Adj x y
noncomputable abbrev UnequalParts (z : MultipartitePair) : Prop := by
  rcases z with ⟨I, V, x, y⟩
  exact x.1 ≠ y.1
noncomputable abbrev DoubleCoverEdge (z : DoubleCoverPair) : Prop := by
  rcases z with ⟨V, G, x, y⟩
  exact G.bipartiteDoubleCover.Adj (Sum.inl x) (Sum.inr y)
noncomputable abbrev DoubleBaseEdge (z : DoubleCoverPair) : Prop := by
  rcases z with ⟨V, G, x, y⟩
  exact G.Adj x y
/-- two combinatorial lines over one alphabet with a chosen letter -/
abbrev ProductLineInput : Type _ := Σ A I J : Type, Combinatorics.Line A I × Combinatorics.Line A J × A
/-- a word with its alphabet and coordinate type -/
abbrev CombinatorialWord : Type _ := Σ A I : Type, I → A
noncomputable abbrev HorizontalWord (x : ProductLineInput) : CombinatorialWord := by
  rcases x with ⟨A, I, J, l, r, a⟩
  exact ⟨A, I ⊕ J, l.horizontal (r a) a⟩
noncomputable abbrev VerticalWord (x : ProductLineInput) : CombinatorialWord := by
  rcases x with ⟨A, I, J, l, r, a⟩
  exact ⟨A, I ⊕ J, r.vertical (l a) a⟩
noncomputable abbrev DiagonalWord (x : ProductLineInput) : CombinatorialWord := by
  rcases x with ⟨A, I, J, l, r, a⟩
  exact ⟨A, I ⊕ J, l.prod r a⟩
/-- a combinatorial line, an alphabet map and a colouring of target words -/
abbrev ColouredLineData : Type _ := Σ A B I K : Type, Combinatorics.Line A I × (A → B) × ((I → B) → K)
noncomputable abbrev MonoTargetLine (x : ColouredLineData) : Prop := by
  rcases x with ⟨A, B, I, K, l, f, C⟩
  exact Combinatorics.Line.IsMono C (l.map f)
noncomputable abbrev MonoSourceLine (x : ColouredLineData) : Prop := by
  rcases x with ⟨A, B, I, K, l, f, C⟩
  exact Combinatorics.Line.IsMono (fun w => C (f ∘ w)) l
/-- a Young diagram and a pair of row and column coordinates counted from zero -/
abbrev DiagramCoordinates : Type _ := YoungDiagram × ℕ × ℕ
noncomputable abbrev InDiagramRow (x : DiagramCoordinates) : Prop := by
  rcases x with ⟨D, i, j⟩
  exact (i,j) ∈ D.row i
noncomputable abbrev InDiagramColumn (x : DiagramCoordinates) : Prop := by
  rcases x with ⟨D, i, j⟩
  exact (i,j) ∈ D.col j
noncomputable abbrev InReconstructedCells (x : DiagramCoordinates) : Prop := by
  rcases x with ⟨D, i, j⟩
  exact (i,j) ∈ YoungDiagram.cellsOfRowLens D.rowLens
/-- two matroids with possibly different ambient types -/
abbrev MatroidSumPair : Type _ := Σ X Y : Type, Matroid X × Matroid Y
/-- an indexed family of matroids with a common ambient type -/
abbrev MatroidIndexedInput : Type _ := Σ I X : Type, I → Matroid X
/-- a set with its ambient type -/
abbrev MatroidTaggedSet : Type _ := Σ X : Type, Set X
noncomputable abbrev MatroidPairGround (x : MatroidSumPair) : MatroidTaggedSet := by
  rcases x with ⟨X, Y, M, N⟩
  exact ⟨X ⊕ Y, (M.sum N).E⟩
noncomputable abbrev MatroidPairUnion (x : MatroidSumPair) : MatroidTaggedSet := by
  rcases x with ⟨X, Y, M, N⟩
  exact ⟨X ⊕ Y, (Sum.inl '' M.E) ∪ (Sum.inr '' N.E)⟩
noncomputable abbrev IndexedMatroidGround (x : MatroidIndexedInput) : MatroidTaggedSet := by
  rcases x with ⟨I, X, M⟩
  exact ⟨I × X, (Matroid.sum' M).E⟩
noncomputable abbrev IndexedMatroidUnion (x : MatroidIndexedInput) : MatroidTaggedSet := by
  rcases x with ⟨I, X, M⟩
  exact ⟨I × X, ⋃ i, Prod.mk i '' (M i).E⟩
/-- an indexed family of matroids on possibly different types -/
abbrev MatroidDependentIndex : Type _ := Σ I : Type, Σ X : I → Type, ∀ i, Matroid (X i)
/-- a family of matroids whose grounds are pairwise disjoint -/
abbrev MatroidDisjointIndex : Type _ := Σ I X : Type, {M : I → Matroid X // Pairwise (fun i j => Disjoint (M i).E (M j).E)}
/-- a subset with its ambient type -/
abbrev MatroidSumSubset : Type _ := Σ X : Type, Set X
noncomputable abbrev DependentMatroidSum (x : MatroidDependentIndex) : MatroidSumSubset := by
  rcases x with ⟨I, X, M⟩
  exact ⟨Σ i, X i, (Matroid.sigma M).E⟩
noncomputable abbrev DependentTaggedGround (x : MatroidDependentIndex) : MatroidSumSubset := by
  rcases x with ⟨I, X, M⟩
  exact ⟨Σ i, X i, Set.univ.sigma fun i => (M i).E⟩
noncomputable abbrev SeparatedMatroidSum (x : MatroidDisjointIndex) : MatroidSumSubset := by
  rcases x with ⟨I, X, M, h⟩
  exact ⟨X, (Matroid.disjointSigma M h).E⟩
noncomputable abbrev SeparatedMatroidGround (x : MatroidDisjointIndex) : MatroidSumSubset := by
  rcases x with ⟨I, X, M, h⟩
  exact ⟨X, ⋃ i, (M i).E⟩
/-- a binary relation symbol with a structure interpreting its language -/
abbrev BinarySymbolModel : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _ : L.Structure M, L.Relations 2
noncomputable abbrev BinarySymbolReflSentence (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact FirstOrder.Language.Sentence.Realize M r.reflexive
noncomputable abbrev BinarySymbolReflSemantic (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact Std.Refl (fun x y : M => FirstOrder.Language.Structure.RelMap r ![x, y])
noncomputable abbrev BinarySymbolIrreflSentence (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact FirstOrder.Language.Sentence.Realize M r.irreflexive
noncomputable abbrev BinarySymbolIrreflSemantic (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact Std.Irrefl (fun x y : M => FirstOrder.Language.Structure.RelMap r ![x, y])
noncomputable abbrev BinarySymbolSymmSentence (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact FirstOrder.Language.Sentence.Realize M r.symmetric
noncomputable abbrev BinarySymbolSymmSemantic (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact Std.Symm (fun x y : M => FirstOrder.Language.Structure.RelMap r ![x, y])
noncomputable abbrev BinarySymbolAntisymmSentence (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact FirstOrder.Language.Sentence.Realize M r.antisymmetric
noncomputable abbrev BinarySymbolAntisymmSemantic (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact Std.Antisymm (fun x y : M => FirstOrder.Language.Structure.RelMap r ![x, y])
noncomputable abbrev BinarySymbolTransSentence (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact FirstOrder.Language.Sentence.Realize M r.transitive
noncomputable abbrev BinarySymbolTransSemantic (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact IsTrans M (fun x y : M => FirstOrder.Language.Structure.RelMap r ![x, y])
noncomputable abbrev BinarySymbolTotalSentence (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact FirstOrder.Language.Sentence.Realize M r.total
noncomputable abbrev BinarySymbolTotalSemantic (z : BinarySymbolModel) : Prop := by
  rcases z with ⟨L, M, s, r⟩
  exact Std.Total (fun x y : M => FirstOrder.Language.Structure.RelMap r ![x, y])
/-- two first order formulas in one structure with common assignments for free and bound variables -/
abbrev InterpretedFormulaPair : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _ : L.Structure M, Σ X : Type, Σ n : ℕ, L.BoundedFormula X n × L.BoundedFormula X n × (X → M) × (Fin n → M)
noncomputable abbrev FormulaAgreement (x : InterpretedFormulaPair) : Prop := by
  rcases x with ⟨L, M, s, X, n, p, q, v, w⟩
  exact (p.iff q).Realize v w
noncomputable abbrev LeftFormulaTrue (x : InterpretedFormulaPair) : Prop := by
  rcases x with ⟨L, M, s, X, n, p, q, v, w⟩
  exact p.Realize v w
noncomputable abbrev RightFormulaTrue (x : InterpretedFormulaPair) : Prop := by
  rcases x with ⟨L, M, s, X, n, p, q, v, w⟩
  exact q.Realize v w
noncomputable abbrev LeftFormulaNegated (x : InterpretedFormulaPair) : Prop := by
  rcases x with ⟨L, M, s, X, n, p, q, v, w⟩
  exact p.not.Realize v w
noncomputable abbrev RightFormulaNegated (x : InterpretedFormulaPair) : Prop := by
  rcases x with ⟨L, M, s, X, n, p, q, v, w⟩
  exact q.not.Realize v w
/-- a Weierstrass equation over a commutative ring -/
abbrev CurveOverRing : Type _ := Σ R : Type, Σ _ : CommRing R, WeierstrassCurve R
/-- a polynomial in three ordered coordinates over a commutative ring -/
abbrev TernaryOverRing : Type _ := Σ R : Type, Σ _ : CommRing R, MvPolynomial (Fin 3) R
noncomputable abbrev TernaryDerivativeX (x : TernaryOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, p⟩
  exact ⟨R, r, MvPolynomial.pderiv (0 : Fin 3) p⟩
noncomputable abbrev TernaryDerivativeY (x : TernaryOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, p⟩
  exact ⟨R, r, MvPolynomial.pderiv (1 : Fin 3) p⟩
noncomputable abbrev TernaryDerivativeZ (x : TernaryOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, p⟩
  exact ⟨R, r, MvPolynomial.pderiv (2 : Fin 3) p⟩
noncomputable abbrev CurvePresentationProjective (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Projective.polynomial W⟩
noncomputable abbrev CurvePresentationProjectiveX (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Projective.polynomialX W⟩
noncomputable abbrev CurvePresentationProjectiveY (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Projective.polynomialY W⟩
noncomputable abbrev CurvePresentationProjectiveZ (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Projective.polynomialZ W⟩
noncomputable abbrev CurvePresentationJacobian (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Jacobian.polynomial W⟩
noncomputable abbrev CurvePresentationJacobianX (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Jacobian.polynomialX W⟩
noncomputable abbrev CurvePresentationJacobianY (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Jacobian.polynomialY W⟩
noncomputable abbrev CurvePresentationJacobianZ (x : CurveOverRing) : TernaryOverRing := by
  rcases x with ⟨R, r, W⟩
  exact ⟨R, r, WeierstrassCurve.Jacobian.polynomialZ W⟩
/-- a Weierstrass equation over a commutative ring with a row index and a column index -/
abbrev CurveMapEntry : Type _ := Σ R : Type, Σ _ : CommRing R, WeierstrassCurve R × (Fin 3 × Fin 3)
/-- a polynomial in the three coordinates of the symmetric square -/
abbrev CurveMapPolynomial : Type _ := Σ R : Type, Σ _ : CommRing R, MvPolynomial (Fin 3) R
noncomputable abbrev CurveAddSubCoordinate (x : CurveMapEntry) : CurveMapPolynomial := by
  rcases x with ⟨R, r, W, ij⟩
  exact ⟨R, r, W.addSubMap ij.1⟩
noncomputable abbrev CurveAddSubCoefficient (x : CurveMapEntry) : CurveMapPolynomial := by
  rcases x with ⟨R, r, W, ij⟩
  exact ⟨R, r, W.addSubMapCoeff ij⟩
noncomputable abbrev CurveMapDegreeTwo (p : CurveMapPolynomial) : Prop := by
  rcases p with ⟨R, r, q⟩
  exact q.IsHomogeneous 2
/-- a structure with a parameter set, a tuple map of finite output arity and a scalar function on such tuples -/
abbrev DefinableMapPair : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M : Type, Σ _ : L.Structure M, Σ I : Type, Σ n : ℕ, Set M × ((I → M) → Fin n → M) × ((Fin n → M) → M)
noncomputable abbrev DefinableInnerMap (z : DefinableMapPair) : Prop := by
  rcases z with ⟨L, M, s, I, n, A, g, f⟩
  exact A.DefinableMap L g
noncomputable abbrev DefinableOuterMap (z : DefinableMapPair) : Prop := by
  rcases z with ⟨L, M, s, I, n, A, g, f⟩
  exact A.DefinableFun L f
noncomputable abbrev DefinableComposedMap (z : DefinableMapPair) : Prop := by
  rcases z with ⟨L, M, s, I, n, A, g, f⟩
  exact A.DefinableFun L (fun x => f (g x))
/-- two formulas with equal positive bound variable counts over a common language and free variable type -/
abbrev MatchedArityPair : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ X : Type, Σ n : ℕ, L.BoundedFormula X (n+1) × L.BoundedFormula X (n+1)
/-- a formula together with the number of available bound variables -/
abbrev TaggedFormula : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ X : Type, Σ n : ℕ, L.BoundedFormula X n
noncomputable abbrev FormulaForall (x : MatchedArityPair) : TaggedFormula := by
  rcases x with ⟨L, X, n, p, q⟩
  exact ⟨L, X, FirstOrder.Language.BoundedFormula.sigmaAll ⟨n+1, p⟩⟩
noncomputable abbrev FormulaImplication (x : MatchedArityPair) : TaggedFormula := by
  rcases x with ⟨L, X, n, p, q⟩
  exact ⟨L, X, FirstOrder.Language.BoundedFormula.sigmaImp ⟨n+1, p⟩ ⟨n+1, q⟩⟩
noncomputable abbrev TaggedBoundCount (x : TaggedFormula) : ℝ := x.2.2.1
noncomputable abbrev PairBoundCount (x : MatchedArityPair) : ℝ := (x.2.2.1 + 1 : ℕ)
/-- a partial function and filters on its source and target -/
abbrev PartialFilterInput : Type _ := Σ X Y : Type, PFun X Y × Filter X × Filter Y
/-- a relation and filters on its source and target -/
abbrev RelationFilterInput : Type _ := Σ X Y : Type, SetRel X Y × Filter X × Filter Y
noncomputable abbrev GraphFilterInput (x : PartialFilterInput) : RelationFilterInput := ⟨x.1, x.2.1, x.2.2.1.graph', x.2.2.2⟩
noncomputable abbrev PartialCoreLimit (x : PartialFilterInput) : Prop := by
  rcases x with ⟨X, Y, f, s, t⟩
  exact Filter.PTendsto f s t
noncomputable abbrev PartialStrongLimit (x : PartialFilterInput) : Prop := by
  rcases x with ⟨X, Y, f, s, t⟩
  exact Filter.PTendsto' f s t
noncomputable abbrev PartialPullbackOrder (x : PartialFilterInput) : Prop := by
  rcases x with ⟨X, Y, f, s, t⟩
  exact s ≤ Filter.pcomap' f t
noncomputable abbrev RelationCoreLimit (x : RelationFilterInput) : Prop := by
  rcases x with ⟨X, Y, f, s, t⟩
  exact Filter.RTendsto f s t
noncomputable abbrev RelationImageLimit (x : RelationFilterInput) : Prop := by
  rcases x with ⟨X, Y, f, s, t⟩
  exact Filter.RTendsto' f s t
noncomputable abbrev RelationPullbackOrder (x : RelationFilterInput) : Prop := by
  rcases x with ⟨X, Y, f, s, t⟩
  exact s ≤ Filter.rcomap f t
/-- a family of filters on possibly different types with a distinguished index -/
abbrev PointedFilterFamily : Type _ := Σ I : Type, Σ X : I → Type, I × (∀ i, Filter (X i))
/-- a filter on the sections of a family of types -/
abbrev FilterOnSection : Type _ := Σ I : Type, Σ X : I → Type, Filter (∀ i, X i)
noncomputable abbrev ProductSectionFilter (x : PointedFilterFamily) : FilterOnSection := by
  rcases x with ⟨I, X, i, f⟩
  exact ⟨I, X, Filter.pi f⟩
noncomputable abbrev CoproductSectionFilter (x : PointedFilterFamily) : FilterOnSection := by
  rcases x with ⟨I, X, i, f⟩
  exact ⟨I, X, Filter.coprodᵢ f⟩
noncomputable abbrev MarkedSectionFilter (x : PointedFilterFamily) : FilterOnSection := by
  rcases x with ⟨I, X, i, f⟩
  exact ⟨I, X, Filter.comap (Function.eval i) (f i)⟩
noncomputable abbrev SectionFilterLower (x : PointedFilterFamily) : Prop := by
  rcases x with ⟨I, X, i, f⟩
  exact Filter.pi f ≤ Filter.comap (Function.eval i) (f i)
noncomputable abbrev SectionFilterUpper (x : PointedFilterFamily) : Prop := by
  rcases x with ⟨I, X, i, f⟩
  exact Filter.comap (Function.eval i) (f i) ≤ Filter.coprodᵢ f
abbrev ReversedEmbeddingBase : Type 1 := Σ X Y : Type, (X → X → Prop) × (Y → Y → Prop)

/-- an embedding between two specified binary relations -/
abbrev ReversedEmbeddingSource : Type _ := Σ z : ReversedEmbeddingBase, RelEmbedding z.2.2.1 z.2.2.2
/-- an embedding of their converse relations -/
abbrev ReversedEmbeddingTarget : Type _ := Σ z : ReversedEmbeddingBase, RelEmbedding (Function.swap z.2.2.1) (Function.swap z.2.2.2)
noncomputable abbrev ReversedEmbeddingEquiv : ReversedEmbeddingSource ≃ ReversedEmbeddingTarget := Equiv.sigmaCongrRight fun _ => RelEmbedding.swapEquiv
noncomputable abbrev ReversedEmbeddingForward (x : ReversedEmbeddingSource) : ReversedEmbeddingTarget := ReversedEmbeddingEquiv x
noncomputable abbrev ReversedEmbeddingBackward (x : ReversedEmbeddingTarget) : ReversedEmbeddingSource := ReversedEmbeddingEquiv.symm x
abbrev ReversedIsomorphismBase : Type 1 := Σ X Y : Type, (X → X → Prop) × (Y → Y → Prop)

/-- an isomorphism of two binary relations -/
abbrev ReversedIsomorphismSource : Type _ := Σ z : ReversedIsomorphismBase, RelIso z.2.2.1 z.2.2.2
/-- an isomorphism of their converse relations -/
abbrev ReversedIsomorphismTarget : Type _ := Σ z : ReversedIsomorphismBase, RelIso (Function.swap z.2.2.1) (Function.swap z.2.2.2)
noncomputable abbrev ReversedIsomorphismEquiv : ReversedIsomorphismSource ≃ ReversedIsomorphismTarget := Equiv.sigmaCongrRight fun _ => RelIso.swapEquiv
noncomputable abbrev ReversedIsomorphismForward (x : ReversedIsomorphismSource) : ReversedIsomorphismTarget := ReversedIsomorphismEquiv x
noncomputable abbrev ReversedIsomorphismBackward (x : ReversedIsomorphismTarget) : ReversedIsomorphismSource := ReversedIsomorphismEquiv.symm x
abbrev SurjRelEmbeddingBase : Type 1 := Σ X Y : Type, (X → X → Prop) × (Y → Y → Prop)

/-- a surjective embedding of two relations -/
abbrev SurjRelEmbeddingSource : Type _ := Σ z : SurjRelEmbeddingBase, {f : RelEmbedding z.2.2.1 z.2.2.2 // Function.Surjective f}
noncomputable abbrev SurjRelEmbeddingEquiv : SurjRelEmbeddingSource ≃ ReversedIsomorphismSource := Equiv.sigmaCongrRight fun _ => RelIso.embeddingSurjectiveEquivIso
noncomputable abbrev SurjRelEmbeddingForward (x : SurjRelEmbeddingSource) : ReversedIsomorphismSource := SurjRelEmbeddingEquiv x
noncomputable abbrev SurjRelEmbeddingBackward (x : ReversedIsomorphismSource) : SurjRelEmbeddingSource := SurjRelEmbeddingEquiv.symm x
abbrev ComplementIsoBase : Type 1 := Σ X Y : Type, (X → X → Prop) × (Y → Y → Prop)

/-- an isomorphism of the two complement relations -/
abbrev ComplementIsoTarget : Type _ := Σ z : ComplementIsoBase, RelIso (z.2.2.1)ᶜ (z.2.2.2)ᶜ
noncomputable abbrev ComplementIsoEquiv : ReversedIsomorphismSource ≃ ComplementIsoTarget := Equiv.sigmaCongrRight fun _ => RelIso.complEquiv
noncomputable abbrev ComplementIsoForward (x : ReversedIsomorphismSource) : ComplementIsoTarget := ComplementIsoEquiv x
noncomputable abbrev ComplementIsoBackward (x : ComplementIsoTarget) : ReversedIsomorphismSource := ComplementIsoEquiv.symm x
abbrev RelTransportEmbeddingBase : Type 1 := Σ X Y U V : Type, Σ r : X → X → Prop, Σ s : Y → Y → Prop, Σ t : U → U → Prop, Σ w : V → V → Prop, RelIso r t × RelIso s w

/-- a relation embedding with chosen changes of source and target -/
abbrev RelTransportEmbeddingSource : Type _ := Σ z : RelTransportEmbeddingBase, RelEmbedding z.2.2.2.2.1 z.2.2.2.2.2.1
/-- the corresponding map between the new relations -/
abbrev RelTransportEmbeddingTarget : Type _ := Σ z : RelTransportEmbeddingBase, RelEmbedding z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1
noncomputable abbrev RelTransportEmbeddingEquiv : RelTransportEmbeddingSource ≃ RelTransportEmbeddingTarget := Equiv.sigmaCongrRight fun z => RelIso.relEmbeddingCongr z.2.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.2
noncomputable abbrev RelTransportEmbeddingForward (x : RelTransportEmbeddingSource) : RelTransportEmbeddingTarget := RelTransportEmbeddingEquiv x
noncomputable abbrev RelTransportEmbeddingBackward (x : RelTransportEmbeddingTarget) : RelTransportEmbeddingSource := RelTransportEmbeddingEquiv.symm x
abbrev RelTransportIsoBase : Type 1 := Σ X Y U V : Type, Σ r : X → X → Prop, Σ s : Y → Y → Prop, Σ t : U → U → Prop, Σ w : V → V → Prop, RelIso r t × RelIso s w

/-- a relation isomorphism with chosen changes of source and target -/
abbrev RelTransportIsoSource : Type _ := Σ z : RelTransportIsoBase, RelIso z.2.2.2.2.1 z.2.2.2.2.2.1
/-- the corresponding map between the new relations -/
abbrev RelTransportIsoTarget : Type _ := Σ z : RelTransportIsoBase, RelIso z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1
noncomputable abbrev RelTransportIsoEquiv : RelTransportIsoSource ≃ RelTransportIsoTarget := Equiv.sigmaCongrRight fun z => RelIso.relIsoCongr z.2.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.2
noncomputable abbrev RelTransportIsoForward (x : RelTransportIsoSource) : RelTransportIsoTarget := RelTransportIsoEquiv x
noncomputable abbrev RelTransportIsoBackward (x : RelTransportIsoTarget) : RelTransportIsoSource := RelTransportIsoEquiv.symm x
/-- two binary relations and a pair of points at which they are irreflexive -/
abbrev LexSliceInput : Type _ := Σ X Y : Type, Σ r : X → X → Prop, Σ s : Y → Y → Prop, {p : X × Y // ¬r p.1 p.1 ∧ ¬s p.2 p.2}
/-- a point of the product with the two factors and relations specified -/
abbrev LexSlicePoint : Type _ := Σ X Y : Type, (X → X → Prop) × (Y → Y → Prop) × (X × Y)
noncomputable abbrev LeftSliceImage (z : LexSliceInput) : LexSlicePoint := by
  rcases z with ⟨X, Y, r, s, ⟨a,b⟩, h, k⟩
  exact ⟨X, Y, r, s, RelEmbedding.prodLexMkLeft (r := r) s h b⟩
noncomputable abbrev RightSliceImage (z : LexSliceInput) : LexSlicePoint := by
  rcases z with ⟨X, Y, r, s, ⟨a,b⟩, h, k⟩
  exact ⟨X, Y, r, s, RelEmbedding.prodLexMkRight (s := s) r k a⟩
/-- two pairs of relations with isomorphisms of the corresponding factors -/
abbrev LexIsoPair : Type _ := Σ X Y U V : Type, Σ r : X → X → Prop, Σ s : Y → Y → Prop, Σ t : U → U → Prop, Σ w : V → V → Prop, RelIso r t × RelIso s w
/-- an embedding between the specified product relations -/
abbrev LexProductEmbedding : Type _ := Σ X Y U V : Type, Σ r : X → X → Prop, Σ s : Y → Y → Prop, Σ t : U → U → Prop, Σ w : V → V → Prop, RelEmbedding (Prod.Lex r s) (Prod.Lex t w)
noncomputable abbrev LexIsoAsEmbedding (z : LexIsoPair) : LexProductEmbedding := by
  rcases z with ⟨X, Y, U, V, r, s, t, w, f, g⟩
  exact ⟨X, Y, U, V, r, s, t, w, (RelIso.prodLexCongr f g).toRelEmbedding⟩
noncomputable abbrev LexEmbeddingProduct (z : LexIsoPair) : LexProductEmbedding := by
  rcases z with ⟨X, Y, U, V, r, s, t, w, f, g⟩
  exact ⟨X, Y, U, V, r, s, t, w, RelEmbedding.prodLexMap f.toRelEmbedding g.toRelEmbedding⟩
abbrev OrderOntoBase : Type 1 := Σ X Y : Type, Σ _ : PartialOrder X, PartialOrder Y

/-- a pair of partially ordered types with an order isomorphism -/
abbrev OrderOntoSource : Type _ := Σ z : OrderOntoBase, @OrderIso z.1 z.2.1 z.2.2.1.toLE z.2.2.2.toLE
/-- a surjective order embedding between the specified types -/
abbrev OrderOntoTarget : Type _ := Σ z : OrderOntoBase, {f : @OrderEmbedding z.1 z.2.1 z.2.2.1.toLE z.2.2.2.toLE // Function.Surjective f}
noncomputable abbrev OrderOntoEquiv : OrderOntoSource ≃ OrderOntoTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.1; let _ := z.2.2.2; OrderIso.equivEmbeddingSurjective
noncomputable abbrev OrderOntoForward (x : OrderOntoSource) : OrderOntoTarget := OrderOntoEquiv x
noncomputable abbrev OrderOntoBackward (x : OrderOntoTarget) : OrderOntoSource := OrderOntoEquiv.symm x
/-- a point in a specified type -/
abbrev TypedEndpointValue : Type _ := Σ X : Type, X
/-- a point of a type with an adjoined bottom, distinct from that endpoint -/
abbrev NonAdjoinedBot : Type _ := Σ X : Type, {x : WithBot X // x ≠ ⊥}
noncomputable abbrev EndpointExtendBot (x : TypedEndpointValue) : NonAdjoinedBot := ⟨x.1, x.2, WithBot.coe_ne_bot⟩
noncomputable abbrev EndpointRemoveBot (x : NonAdjoinedBot) : TypedEndpointValue := ⟨x.1, x.2.val.unbot x.2.property⟩
/-- a point of a type with an adjoined top, distinct from that endpoint -/
abbrev NonAdjoinedTop : Type _ := Σ X : Type, {x : WithTop X // x ≠ ⊤}
noncomputable abbrev EndpointExtendTop (x : TypedEndpointValue) : NonAdjoinedTop := ⟨x.1, x.2, WithTop.coe_ne_top⟩
noncomputable abbrev EndpointRemoveTop (x : NonAdjoinedTop) : TypedEndpointValue := ⟨x.1, x.2.val.untop x.2.property⟩
/-- the finite chain of natural numbers from zero through the specified last index -/
abbrev BoundedStepChain : Type _ := ℕ
/-- a point of a finite chain with its last index -/
abbrev BoundedChainPoint : Type _ := Σ n : ℕ, Fin (n+1)
noncomputable abbrev AdjoinedBotSucc (n : BoundedStepChain) : BoundedChainPoint := ⟨n, WithBot.succ (⊥ : WithBot (Fin (n+1)))⟩
noncomputable abbrev AdjoinedTopPred (n : BoundedStepChain) : BoundedChainPoint := ⟨n, WithTop.pred (⊤ : WithTop (Fin (n+1)))⟩
noncomputable abbrev FiniteStepLeast (n : BoundedStepChain) : BoundedChainPoint := ⟨n, ⊥⟩
noncomputable abbrev FiniteStepGreatest (n : BoundedStepChain) : BoundedChainPoint := ⟨n, ⊤⟩
/-- a binary function with an argument in each input type -/
abbrev BottomPairArgument : Type _ := Σ X Y Z : Type, (X → Y → Z) × X × Y
/-- a point in an output type extended by a new bottom -/
abbrev BottomExtendedOutput : Type _ := Σ Z : Type, WithBot Z
noncomputable abbrev LiftPairFirst (z : BottomPairArgument) : BottomExtendedOutput := by
  rcases z with ⟨X, Y, Z, f, x, y⟩
  exact ⟨Z, WithBot.map₂ f (↑x) (↑y)⟩
noncomputable abbrev LiftPairLast (z : BottomPairArgument) : BottomExtendedOutput := by
  rcases z with ⟨X, Y, Z, f, x, y⟩
  exact ⟨Z, ↑(f x y)⟩
/-- a subset of a type and a regular cardinal in the same universe -/
abbrev RegularCardinalSubset : Type _ := Σ X : Type, Σ c : Cardinal.{0}, PLift c.IsRegular × Set X
noncomputable abbrev SmallForRegular (z : RegularCardinalSubset) : Prop := by
  rcases z with ⟨X, c, h, S⟩
  exact Cardinal.mk S < c
noncomputable abbrev AvoidedForRegular (z : RegularCardinalSubset) : Prop := by
  rcases z with ⟨X, c, h, S⟩
  exact Sᶜ ∈ Filter.cocardinal X h.down
noncomputable abbrev ConstantForRegular (z : RegularCardinalSubset) : Prop := by
  rcases z with ⟨X, c, h, S⟩
  exact Filter.EventuallyEmptyOrUniv S (Filter.cocardinal X h.down)
/-- a family of lattices with chosen sublattices, an index set and a section -/
abbrev SublatticeSectionPoint : Type _ := Σ I : Type, Σ X : I → Type, Σ _ : (∀ i, Lattice (X i)), Set I × (∀ i, Sublattice (X i)) × (∀ i, X i)
noncomputable abbrev InSublatticeProduct (z : SublatticeSectionPoint) : Prop := by
  rcases z with ⟨I, X, t, S, L, x⟩
  exact x ∈ Sublattice.pi S L
noncomputable abbrev InSublatticeCoordinates (z : SublatticeSectionPoint) : Prop := by
  rcases z with ⟨I, X, t, S, L, x⟩
  exact ∀ i, i ∈ S → x i ∈ L i
abbrev SparseCoordinateTransportBase : Type 1 := Σ X Y : Type, X ≃ Y

/-- a finitely supported multiplicity function and a bijection of index types -/
abbrev SparseCoordinateTransportSource : Type _ := Σ z : SparseCoordinateTransportBase, Finsupp z.1 ℕ
/-- the multiplicities with indices transported by the bijection -/
abbrev SparseCoordinateTransportTarget : Type _ := Σ z : SparseCoordinateTransportBase, Finsupp z.2.1 ℕ
noncomputable abbrev SparseCoordinateTransportEquiv : SparseCoordinateTransportSource ≃ SparseCoordinateTransportTarget := Equiv.sigmaCongrRight fun z => Finsupp.equivCongrLeft z.2.2
noncomputable abbrev SparseCoordinateTransportForward (x : SparseCoordinateTransportSource) : SparseCoordinateTransportTarget := SparseCoordinateTransportEquiv x
noncomputable abbrev SparseCoordinateTransportBackward (x : SparseCoordinateTransportTarget) : SparseCoordinateTransportSource := SparseCoordinateTransportEquiv.symm x
abbrev MultiplicityCollectionBase : Type 1 := Type

/-- a natural valued function of finite support -/
abbrev MultiplicityCollectionSource : Type _ := Σ z : MultiplicityCollectionBase, Finsupp z ℕ
/-- a multiset on the given type -/
abbrev MultiplicityCollectionTarget : Type _ := Σ z : MultiplicityCollectionBase, Multiset z
noncomputable abbrev MultiplicityCollectionEquiv : MultiplicityCollectionSource ≃ MultiplicityCollectionTarget := Equiv.sigmaCongrRight fun z => let _ := Classical.typeDecidableEq z; Finsupp.orderIsoMultiset.toEquiv
noncomputable abbrev MultiplicityCollectionForward (x : MultiplicityCollectionSource) : MultiplicityCollectionTarget := MultiplicityCollectionEquiv x
noncomputable abbrev MultiplicityCollectionBackward (x : MultiplicityCollectionTarget) : MultiplicityCollectionSource := MultiplicityCollectionEquiv.symm x
abbrev FiniteIndexedRowsBase : Type 1 := Σ n : ℕ, Fin n → Type

/-- a finite support integer array with finitely many rows of varying index types -/
abbrev FiniteIndexedRowsSource : Type _ := Σ z : FiniteIndexedRowsBase, Finsupp (Σ i, z.2 i) ℤ
/-- the finite family of rows -/
abbrev FiniteIndexedRowsTarget : Type _ := Σ z : FiniteIndexedRowsBase, ∀ i, Finsupp (z.2 i) ℤ
noncomputable abbrev FiniteIndexedRowsEquiv : FiniteIndexedRowsSource ≃ FiniteIndexedRowsTarget := Equiv.sigmaCongrRight fun z => Finsupp.sigmaFinsuppEquivPiFinsupp (ιs := z.2)
noncomputable abbrev FiniteIndexedRowsForward (x : FiniteIndexedRowsSource) : FiniteIndexedRowsTarget := FiniteIndexedRowsEquiv x
noncomputable abbrev FiniteIndexedRowsBackward (x : FiniteIndexedRowsTarget) : FiniteIndexedRowsSource := FiniteIndexedRowsEquiv.symm x
noncomputable abbrev AddSparseRowSplit (x : FiniteIndexedRowsSource) : FiniteIndexedRowsTarget := ⟨x.1, Finsupp.sigmaFinsuppAddEquivPiFinsupp (ιs := x.1.2) x.2⟩
abbrev SparseCurryingBase : Type 1 := Σ _X _Y M : Type, AddMonoid M

/-- a finitely supported array over an additive monoid -/
abbrev SparseCurryingSource : Type _ := Σ z : SparseCurryingBase, let _ := z.2.2.2; Finsupp (z.1 × z.2.1) z.2.2.1
/-- a finitely supported family of rows over the same monoid -/
abbrev SparseCurryingTarget : Type _ := Σ z : SparseCurryingBase, let _ := z.2.2.2; Finsupp z.1 (Finsupp z.2.1 z.2.2.1)
noncomputable abbrev SparseCurryingEquiv : SparseCurryingSource ≃ SparseCurryingTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2; Finsupp.curryEquiv
noncomputable abbrev SparseCurryingForward (x : SparseCurryingSource) : SparseCurryingTarget := SparseCurryingEquiv x
noncomputable abbrev SparseCurryingBackward (x : SparseCurryingTarget) : SparseCurryingSource := SparseCurryingEquiv.symm x
noncomputable abbrev AddSparseCurry (x : SparseCurryingSource) : SparseCurryingTarget := by
  let _ := x.1.2.2.2
  exact ⟨x.1, Finsupp.curryAddEquiv x.2⟩
/-- a natural sequence with only finitely many nonzero entries -/
abbrev SparseNatSequence : Type _ := DFinsupp (fun _ : ℕ => ℕ)
/-- a finite set of natural sequences of finite support -/
abbrev SparseSequenceCollection : Type _ := Finset SparseNatSequence
noncomputable abbrev SingletonCoordinateBox (f : SparseNatSequence) : SparseSequenceCollection := DFinsupp.pi (DFinsupp.singleton f)
noncomputable abbrev DegenerateCoordinateBox (f : SparseNatSequence) : SparseSequenceCollection := DFinsupp.pi (DFinsupp.rangeIcc f f)
abbrev PartitionElementBase : Type 1 := Σ I X : Type, {s : I → Set X // ∀ x, ∃! i, x ∈ s i}

/-- an indexed partition with a point marked in a specified part -/
abbrev PartitionElementSource : Type _ := Σ z : PartitionElementBase, Σ i, ↥(z.2.2.val i)
/-- the same partition with a marked point in the ambient set -/
abbrev PartitionElementTarget : Type _ := Σ z : PartitionElementBase, z.2.1
noncomputable abbrev PartitionElementEquiv : PartitionElementSource ≃ PartitionElementTarget := Equiv.sigmaCongrRight fun z => Set.sigmaEquiv z.2.2.val z.2.2.property
noncomputable abbrev PartitionElementForward (x : PartitionElementSource) : PartitionElementTarget := PartitionElementEquiv x
noncomputable abbrev PartitionElementBackward (x : PartitionElementTarget) : PartitionElementSource := PartitionElementEquiv.symm x
abbrev SupportedDependentElementBase : Type 1 := Σ I : Type, Σ X : I → Type, {S : Set I // ∀ i, X i → i ∈ S}

/-- a dependent pair indexed by a set containing every nonempty fibre index -/
abbrev SupportedDependentElementSource : Type _ := Σ z : SupportedDependentElementBase, Σ i : ↥z.2.2.val, z.2.1 i.val
/-- a dependent pair in the full family with the same support bound -/
abbrev SupportedDependentElementTarget : Type _ := Σ z : SupportedDependentElementBase, Σ i, z.2.1 i
noncomputable abbrev SupportedDependentElementEquiv : SupportedDependentElementSource ≃ SupportedDependentElementTarget := Equiv.sigmaCongrRight fun z => Equiv.sigmaSubtypeEquivOfSubset z.2.1 (fun i => i ∈ z.2.2.val) z.2.2.property
noncomputable abbrev SupportedDependentElementForward (x : SupportedDependentElementSource) : SupportedDependentElementTarget := SupportedDependentElementEquiv x
noncomputable abbrev SupportedDependentElementBackward (x : SupportedDependentElementTarget) : SupportedDependentElementSource := SupportedDependentElementEquiv.symm x
/-- two finitely supported integer functions with a common index type -/
abbrev SparseIntervalPair : Type _ := Σ I : Type, Finsupp I ℤ × Finsupp I ℤ
/-- a finite set of finitely supported integer functions -/
abbrev SparseIntegerBox : Type _ := Σ I : Type, Finset (Finsupp I ℤ)
noncomputable abbrev IntegerCoordinatesBox (x : SparseIntervalPair) : SparseIntegerBox := by
  classical
  rcases x with ⟨I, f, g⟩
  exact ⟨I, Finsupp.pi (Finsupp.rangeIcc f g)⟩
noncomputable abbrev IntegerSupportBox (x : SparseIntervalPair) : SparseIntegerBox := by
  classical
  rcases x with ⟨I, f, g⟩
  exact ⟨I, Finset.finsupp (f.support ∪ g.support) (fun i => Finset.Icc (f i) (g i))⟩
noncomputable abbrev IntegerLowerPoint (x : SparseIntervalPair) : SparseIntegerBox := by
  classical
  rcases x with ⟨I, f, g⟩
  exact ⟨I, Finsupp.pi (Finsupp.rangeSingleton f)⟩
noncomputable abbrev IntegerPointSet (x : SparseIntervalPair) : SparseIntegerBox := by
  classical
  rcases x with ⟨I, f, g⟩
  exact ⟨I, {f}⟩
/-- two finitely supported real functions, one on a subset and the other on its complement -/
abbrev SparseSplitInput : Type _ := Σ I : Type, Σ P : I → Prop, (Subtype P →₀ ℝ) × ({i // ¬P i} →₀ ℝ)
/-- a finitely supported real function and a distinguished subset of its domain -/
abbrev SparseMarkedDomain : Type _ := Σ I : Type, Σ _ : I → Prop, I →₀ ℝ
noncomputable abbrev PastedSparseFunction (x : SparseSplitInput) : SparseMarkedDomain := by
  classical
  rcases x with ⟨I, P, f, g⟩
  exact ⟨I, P, f.piecewise g⟩
noncomputable abbrev SplitSparseFunction (x : SparseMarkedDomain) : SparseSplitInput := by
  classical
  rcases x with ⟨I, P, f⟩
  exact ⟨I, P, f.subtypeDomain P, f.subtypeDomain (fun i => ¬P i)⟩
/-- a subset and two finitely supported sections of a family of pointed types -/
abbrev SparseSwitchPair : Type _ := Σ I : Type, Σ Y : I → Type, Σ _ : (∀ i, Zero (Y i)), Set I × DFinsupp Y × DFinsupp Y
/-- a finitely supported section of a family of pointed types -/
abbrev SparseSwitchValue : Type _ := Σ I : Type, Σ Y : I → Type, Σ _ : (∀ i, Zero (Y i)), DFinsupp Y
noncomputable abbrev SwitchedSparseSection (x : SparseSwitchPair) : SparseSwitchValue := by
  classical
  rcases x with ⟨I, Y, z, S, f, g⟩
  exact ⟨I, Y, z, f.piecewise g S⟩
noncomputable abbrev ReversedSwitchData (x : SparseSwitchPair) : SparseSwitchPair := by
  classical
  rcases x with ⟨I, Y, z, S, f, g⟩
  exact ⟨I, Y, z, (Sᶜ, g, f)⟩
/-- two finitely supported integer functions on separate types -/
abbrev SparseUnionInput : Type _ := Σ X Y : Type, (X →₀ ℤ) × (Y →₀ ℤ)
/-- a finitely supported integer function on a disjoint union -/
abbrev SparseUnionOutput : Type _ := Σ X Y : Type, (X ⊕ Y) →₀ ℤ
noncomputable abbrev SparseEliminator (x : SparseUnionInput) : SparseUnionOutput := by
  rcases x with ⟨X, Y, f, g⟩
  exact ⟨X, Y, Finsupp.sumElim f g⟩
noncomputable abbrev AddedSparseImages (x : SparseUnionInput) : SparseUnionOutput := by
  rcases x with ⟨X, Y, f, g⟩
  exact ⟨X, Y, Finsupp.mapDomain Sum.inl f + Finsupp.mapDomain Sum.inr g⟩
/-- a real number with a proof that it is nonzero -/
abbrev FiniteRealUnit : Type _ := {x : ℝ // x ≠ 0}
/-- a point of the extended real line including both infinities -/
abbrev OrderedExtendedValue : Type _ := EReal
noncomputable abbrev ExtendedUnitInverse (x : FiniteRealUnit) : OrderedExtendedValue := EReal.inv (x.val : EReal)
noncomputable abbrev EmbeddedUnitInverse (x : FiniteRealUnit) : OrderedExtendedValue := ((x.val⁻¹ : ℝ) : EReal)
noncomputable abbrev UnitAbsoluteMagnitude (x : FiniteRealUnit) : ℝ := ↑(Real.nnabs x.val)
/-- an infinite subset of the natural numbers and an index starting at zero -/
abbrev NaturalNumberIndex : Type _ := Σ _S : {s : Set ℕ // Infinite s}, ℕ
/-- an element of an infinite subset of the natural numbers -/
abbrev NaturalSetMember : Type _ := Σ S : {s : Set ℕ // Infinite s}, ↥S.val
noncomputable abbrev NextNaturalIndex (x : NaturalNumberIndex) : NaturalNumberIndex := ⟨x.1,x.2+1⟩
noncomputable abbrev EnumeratedNumber (x : NaturalNumberIndex) : NaturalSetMember := by
  classical
  let _ := x.1.property
  exact ⟨x.1, Nat.Subtype.ofNat x.1.val x.2⟩
noncomputable abbrev NextEnumeratedNumber (x : NaturalSetMember) : NaturalSetMember := by
  classical
  let _ := x.1.property
  exact ⟨x.1, Nat.Subtype.succ x.2⟩
/-- a set of positive integers with a member witnessing nonemptiness -/
abbrev PositiveWitness : Type _ := Σ S : Set ℕ+, ↥S
noncomputable abbrev MinimumPositiveWitness (x : PositiveWitness) : PositiveWitness := by
  classical
  have h : ∃ n : ℕ+, n ∈ x.1 := ⟨x.2.val, x.2.property⟩
  exact ⟨x.1, PNat.find h, PNat.find_spec h⟩
noncomputable abbrev PositiveWitnessValue (x : PositiveWitness) : ℝ := x.2.val.val
abbrev UnitRestrictionBase : Type 1 := Σ R S : Type, Σ _ : CommMonoid R, CommMonoidWithZero S

/-- a multiplicative character of a commutative monoid with values in a commutative monoid with zero -/
abbrev UnitRestrictionSource : Type _ := Σ z : UnitRestrictionBase, let _ := z.2.2.1; let _ := z.2.2.2; MulChar z.1 z.2.1
/-- a homomorphism between the corresponding unit groups -/
abbrev UnitRestrictionTarget : Type _ := Σ z : UnitRestrictionBase, let _ := z.2.2.1; let _ := z.2.2.2; Units z.1 →* Units z.2.1
noncomputable abbrev UnitRestrictionEquiv : UnitRestrictionSource ≃ UnitRestrictionTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.1; let _ := z.2.2.2; MulChar.equivToUnitHom
noncomputable abbrev UnitRestrictionForward (x : UnitRestrictionSource) : UnitRestrictionTarget := UnitRestrictionEquiv x
noncomputable abbrev UnitRestrictionBackward (x : UnitRestrictionTarget) : UnitRestrictionSource := UnitRestrictionEquiv.symm x
noncomputable abbrev MultiplicativeUnitRestriction (x : UnitRestrictionSource) : UnitRestrictionTarget := by
  let _ := x.1.2.2.1
  let _ := x.1.2.2.2
  exact ⟨x.1, MulChar.mulEquivToUnitHom x.2⟩
/-- a real matrix group with discrete periods at infinity -/
abbrev DiscreteCuspGroup : Type _ := {H : Subgroup (Matrix.GeneralLinearGroup (Fin 2) ℝ) // DiscreteTopology H.periods}
noncomputable abbrev DiscreteCuspWidth (x : DiscreteCuspGroup) : ℝ := x.val.widthInfty
noncomputable abbrev RegularCuspGroup (x : DiscreteCuspGroup) : Prop := x.val.IsRegularAtInfty
noncomputable abbrev CuspStrictWidth (x : DiscreteCuspGroup) : Prop := x.val.widthInfty ∈ x.val.strictPeriods
/-- an algebraic integer in a number field -/
abbrev IntegralNumberPoint : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; NumberField.RingOfIntegers K
/-- a number field and a complex vector indexed by its complex embeddings -/
abbrev NumberFieldEmbeddingCoordinates : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; (K →+* ℂ) → ℂ
noncomputable abbrev CanonicalIntegerVector (x : IntegralNumberPoint) : NumberFieldEmbeddingCoordinates := by
  rcases x with ⟨K, f, ⟨n⟩, a⟩
  exact ⟨K, f, ⟨n⟩, NumberField.canonicalEmbedding K (a : K)⟩
noncomputable abbrev BasisIntegerVector (x : IntegralNumberPoint) : NumberFieldEmbeddingCoordinates := by
  rcases x with ⟨K, f, ⟨n⟩, a⟩
  exact ⟨K, f, ⟨n⟩, (NumberField.basisMatrix K).transpose.mulVec (fun i => (((NumberField.integralBasis K).reindex (NumberField.equivReindex K).symm).repr (a : K) i : ℂ))⟩
noncomputable abbrev InIntegerEmbeddingLattice (x : NumberFieldEmbeddingCoordinates) : Prop := by
  rcases x with ⟨K, f, ⟨n⟩, v⟩
  exact v ∈ NumberField.canonicalEmbedding.integerLattice K
/-- a number field with its field structure -/
abbrev SmallNumberFieldInfo : Type _ := Σ K : Type, Σ _ : Field K, PLift (NumberField K)
/-- a family of units indexed by the unit rank of its number field -/
abbrev IndexedIntegerUnits : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; Fin (NumberField.Units.rank K) → Units (NumberField.RingOfIntegers K)
noncomputable abbrev ChosenFundamentalSystem (x : SmallNumberFieldInfo) : IndexedIntegerUnits := by
  rcases x with ⟨K, f, ⟨n⟩⟩
  exact ⟨K, f, ⟨n⟩, NumberField.Units.fundSystem K⟩
noncomputable abbrev HasMaximalUnitRank (x : IndexedIntegerUnits) : Prop := by
  rcases x with ⟨K, f, ⟨n⟩, u⟩
  exact NumberField.Units.IsMaxRank u
/-- a number field with a distinguished infinite place -/
abbrev InfinitePlaceData : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; NumberField.InfinitePlace K
noncomputable abbrev PlaceOccurrences (x : InfinitePlaceData) : ℝ := by
  classical
  rcases x with ⟨K, f, ⟨n⟩, v⟩
  exact ↑((NumberField.multisetInfinitePlace K).count v.val)
noncomputable abbrev ArchimedeanMultiplicity (x : InfinitePlaceData) : ℝ := by
  classical
  rcases x with ⟨K, f, ⟨n⟩, v⟩
  exact ↑(v.mult)
/-- a prime, an exponent and a p-adic integer -/
abbrev PrimePowerInput : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), let _ := h.down; ℕ × PadicInt p
/-- a residue with its prime and exponent -/
abbrev PrimePowerResidue : Type _ := Σ p : {p : ℕ // p.Prime}, Σ n : ℕ, ZMod (p.val ^ n)
noncomputable abbrev DirectPadicReduction (z : PrimePowerInput) : PrimePowerResidue := by
  rcases z with ⟨p, h, n, x⟩
  let _ := h.down
  exact ⟨⟨p,h.down.out⟩, n, PadicInt.toZModPow n x⟩
noncomputable abbrev SuccessivePadicReduction (z : PrimePowerInput) : PrimePowerResidue := by
  rcases z with ⟨p, h, n, x⟩
  let _ := h.down
  exact ⟨⟨p,h.down.out⟩, n, ZMod.cast (PadicInt.toZModPow (n+1) x)⟩
/-- a positive integer and an ordered pair of natural factors with that product -/
abbrev GradedFactorPair : Type _ := Σ n : ℕ+, ↥(Nat.divisorsAntidiagonal n)
/-- an ordered pair of positive integers -/
abbrev PositiveFactorPair : Type _ := ℕ+ × ℕ+
/-- a list of ordered pairs of natural factors -/
abbrev FactorPairList : Type _ := List (ℕ × ℕ)
/-- a finite set of ordered pairs of natural factors -/
abbrev FactorPairSet : Type _ := Finset (ℕ × ℕ)
noncomputable abbrev PositiveFactors (x : GradedFactorPair) : PositiveFactorPair := sigmaAntidiagonalEquivProd x
noncomputable abbrev GradeFactorPair (x : PositiveFactorPair) : GradedFactorPair := sigmaAntidiagonalEquivProd.symm x
noncomputable abbrev FactorEnumeration (x : GradedFactorPair) : FactorPairList := Nat.divisorsAntidiagonalList x.1
noncomputable abbrev FactorSet (x : GradedFactorPair) : FactorPairSet := Nat.divisorsAntidiagonal x.1
noncomputable abbrev ListedFactors (x : FactorPairList) : FactorPairSet := x.toFinset
/-- a number field with complex multiplication and a chosen element -/
abbrev CMFieldEntry : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; Σ _ : PLift (NumberField.IsCMField K), K
/-- a number field with complex multiplication and a unit of its ring of integers -/
abbrev CMIntegralUnit : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; Σ _ : PLift (NumberField.IsCMField K), Units (NumberField.RingOfIntegers K)
noncomputable abbrev CMConjugate (x : CMFieldEntry) : CMFieldEntry := by
  rcases x with ⟨K, f, ⟨n⟩, ⟨c⟩, a⟩
  exact ⟨K, f, ⟨n⟩, ⟨c⟩, NumberField.IsCMField.complexConj K a⟩
noncomputable abbrev CMUnitConjugate (x : CMIntegralUnit) : CMIntegralUnit := by
  rcases x with ⟨K, f, ⟨n⟩, ⟨c⟩, a⟩
  exact ⟨K, f, ⟨n⟩, ⟨c⟩, NumberField.IsCMField.unitsComplexConj K a⟩
noncomputable abbrev CMRealUnit (x : CMIntegralUnit) : Prop := by
  rcases x with ⟨K, f, ⟨n⟩, ⟨c⟩, a⟩
  exact a ∈ NumberField.IsCMField.realUnits K
/-- a field, a Weierstrass curve and a nonsingular affine point or the point at infinity -/
abbrev ChartAffinePoint : Type _ := Σ F : Type, Σ _ : Field F, Σ W : WeierstrassCurve.Affine F, W.Point
/-- a field and a nonsingular point on a Weierstrass curve in projective coordinates -/
abbrev ChartProjectivePoint : Type _ := Σ F : Type, Σ _ : Field F, Σ W : WeierstrassCurve.Projective F, W.Point
noncomputable abbrev ToAffineProjectiveChart (x : ChartProjectivePoint) : ChartAffinePoint := ⟨x.1, x.2.1, x.2.2.1, @WeierstrassCurve.Projective.Point.toAffineLift x.1 x.2.1 x.2.2.1 x.2.2.2⟩
noncomputable abbrev FromAffineProjectiveChart (x : ChartAffinePoint) : ChartProjectivePoint := ⟨x.1, x.2.1, x.2.2.1, @WeierstrassCurve.Projective.Point.fromAffine x.1 x.2.1.toCommRing x.2.2.1 (by let _ := x.2.1; infer_instance) x.2.2.2⟩
/-- a field, a Weierstrass curve and a projective triple whose class is nonsingular -/
abbrev ProjectiveSmoothTriple : Type _ := Σ F : Type, Σ _ : Field F, Σ W : WeierstrassCurve.Projective F, {P : Fin 3 → F // W.NonsingularLift ⟦P⟧}
noncomputable abbrev EvalProjectiveSmoothTriple (x : ProjectiveSmoothTriple) : ChartAffinePoint := by
  rcases x with ⟨F, f, W, P, _⟩
  exact ⟨F, f, W, WeierstrassCurve.Projective.Point.toAffine W P⟩
noncomputable abbrev LiftProjectiveSmoothTriple (x : ProjectiveSmoothTriple) : ChartAffinePoint := by
  rcases x with ⟨F, f, W, P, h⟩
  exact ⟨F, f, W, WeierstrassCurve.Projective.Point.toAffineLift (W := W) ⟨h⟩⟩
/-- a field and a nonsingular point on a Weierstrass curve in Jacobian coordinates -/
abbrev ChartJacobianPoint : Type _ := Σ F : Type, Σ _ : Field F, Σ W : WeierstrassCurve.Jacobian F, W.Point
noncomputable abbrev ToAffineJacobianChart (x : ChartJacobianPoint) : ChartAffinePoint := ⟨x.1, x.2.1, x.2.2.1, @WeierstrassCurve.Jacobian.Point.toAffineLift x.1 x.2.1 x.2.2.1 x.2.2.2⟩
noncomputable abbrev FromAffineJacobianChart (x : ChartAffinePoint) : ChartJacobianPoint := ⟨x.1, x.2.1, x.2.2.1, @WeierstrassCurve.Jacobian.Point.fromAffine x.1 x.2.1.toCommRing x.2.2.1 (by let _ := x.2.1; infer_instance) x.2.2.2⟩
/-- a field, a Weierstrass curve and a Jacobian triple whose class is nonsingular -/
abbrev JacobianSmoothTriple : Type _ := Σ F : Type, Σ _ : Field F, Σ W : WeierstrassCurve.Jacobian F, {P : Fin 3 → F // W.NonsingularLift ⟦P⟧}
noncomputable abbrev EvalJacobianSmoothTriple (x : JacobianSmoothTriple) : ChartAffinePoint := by
  rcases x with ⟨F, f, W, P, _⟩
  exact ⟨F, f, W, WeierstrassCurve.Jacobian.Point.toAffine W P⟩
noncomputable abbrev LiftJacobianSmoothTriple (x : JacobianSmoothTriple) : ChartAffinePoint := by
  rcases x with ⟨F, f, W, P, h⟩
  exact ⟨F, f, W, WeierstrassCurve.Jacobian.Point.toAffineLift (W := W) ⟨h⟩⟩
/-- a prime and an equation over its p-adic field -/
abbrev LocalCurveInput : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), let _ := h.down; WeierstrassCurve (Padic p)
/-- a polynomial with integer coefficients -/
abbrev IntegralLocalPolynomial : Type _ := Polynomial ℤ
/-- a formal power series with integer coefficients -/
abbrev IntegralLocalSeries : Type _ := PowerSeries ℤ
/-- a formal Dirichlet series with integer coefficients -/
abbrev IntegralDirichletSeries : Type _ := ArithmeticFunction ℤ
/-- a number field and a Weierstrass equation over it -/
abbrev GlobalCurveInput : Type _ := Σ K : Type, Σ _ : Field K, Σ _ : PLift (NumberField K), WeierstrassCurve K
noncomputable abbrev CurvePolynomial (x : LocalCurveInput) : IntegralLocalPolynomial := by
  rcases x with ⟨p, ⟨h⟩, W⟩
  exact W.localPolynomial (PadicInt p)
noncomputable abbrev CurveSeries (x : LocalCurveInput) : IntegralLocalSeries := by
  rcases x with ⟨p, ⟨h⟩, W⟩
  exact W.localPowerSeries (PadicInt p)
noncomputable abbrev CurveLocalFactor (x : LocalCurveInput) : IntegralDirichletSeries := by
  rcases x with ⟨p, ⟨h⟩, W⟩
  exact W.localEulerFactor (PadicInt p)
noncomputable abbrev CurveFormalLFunction (x : GlobalCurveInput) : IntegralDirichletSeries := by
  rcases x with ⟨K, f, ⟨n⟩, W⟩
  exact W.LFunction
noncomputable abbrev CurveConstCoeff (x : IntegralLocalSeries) : Prop := PowerSeries.constantCoeff x = 1
noncomputable abbrev CurvePolyConst (x : IntegralLocalPolynomial) : Prop := x.coeff 0 = 1
noncomputable abbrev CurveDirichletZero (x : IntegralDirichletSeries) : Prop := x 0 = 0
abbrev FlexiblePairBase : Type 1 := Σ A : Type, A → Type

/-- a dependent pair in a type family using PSigma -/
abbrev FlexiblePairSource : Type _ := Σ z : FlexiblePairBase, PSigma z.2
/-- a dependent pair in the same family using Sigma -/
abbrev FlexiblePairTarget : Type _ := Σ z : FlexiblePairBase, Sigma z.2
noncomputable abbrev FlexiblePairEquiv : FlexiblePairSource ≃ FlexiblePairTarget := Equiv.sigmaCongrRight fun z => Equiv.psigmaEquivSigma z.2
noncomputable abbrev FlexiblePairForward (x : FlexiblePairSource) : FlexiblePairTarget := FlexiblePairEquiv x
noncomputable abbrev FlexiblePairBackward (x : FlexiblePairTarget) : FlexiblePairSource := FlexiblePairEquiv.symm x
abbrev ProofPairBase : Type 1 := Σ A : Type, A → Prop

/-- a pair of an element and a proof of its predicate -/
abbrev ProofPairSource : Type _ := Σ z : ProofPairBase, PSigma z.2
/-- an element of the corresponding subtype -/
abbrev ProofPairTarget : Type _ := Σ z : ProofPairBase, Subtype z.2
noncomputable abbrev ProofPairEquiv : ProofPairSource ≃ ProofPairTarget := Equiv.sigmaCongrRight fun z => Equiv.psigmaEquivSubtype z.2
noncomputable abbrev ProofPairForward (x : ProofPairSource) : ProofPairTarget := ProofPairEquiv x
noncomputable abbrev ProofPairBackward (x : ProofPairTarget) : ProofPairSource := ProofPairEquiv.symm x
abbrev FlexibleTripleBase : Type 1 := Σ A : Type, Σ B : A → Type, (a : A) → B a → Type

/-- a dependent triple grouped at the first two entries -/
abbrev FlexibleTripleSource : Type _ := Σ z : FlexibleTripleBase, Σ' p : PSigma z.2.1, z.2.2 p.1 p.2
/-- a dependent triple grouped at the last two entries -/
abbrev FlexibleTripleTarget : Type _ := Σ z : FlexibleTripleBase, Σ' a : z.1, Σ' b : z.2.1 a, z.2.2 a b
noncomputable abbrev FlexibleTripleEquiv : FlexibleTripleSource ≃ FlexibleTripleTarget := Equiv.sigmaCongrRight fun z => Equiv.pSigmaAssoc z.2.2
noncomputable abbrev FlexibleTripleForward (x : FlexibleTripleSource) : FlexibleTripleTarget := FlexibleTripleEquiv x
noncomputable abbrev FlexibleTripleBackward (x : FlexibleTripleTarget) : FlexibleTripleSource := FlexibleTripleEquiv.symm x
abbrev FlexibleTransportBase : Type 1 := Σ A : Type, Σ B : A → Type, Σ C : A → Type, (a : A) → B a ≃ C a

/-- a dependent pair with an equivalence at each index -/
abbrev FlexibleTransportSource : Type _ := Σ z : FlexibleTransportBase, PSigma z.2.1
/-- the pair transported in its own fiber -/
abbrev FlexibleTransportTarget : Type _ := Σ z : FlexibleTransportBase, PSigma z.2.2.1
noncomputable abbrev FlexibleTransportEquiv : FlexibleTransportSource ≃ FlexibleTransportTarget := Equiv.sigmaCongrRight fun z => Equiv.psigmaCongrRight z.2.2.2
noncomputable abbrev FlexibleTransportForward (x : FlexibleTransportSource) : FlexibleTransportTarget := FlexibleTransportEquiv x
noncomputable abbrev FlexibleTransportBackward (x : FlexibleTransportTarget) : FlexibleTransportSource := FlexibleTransportEquiv.symm x
abbrev FlexibleRestrictionBase : Type 1 := Σ A : Type, Σ B : A → Type, Σ p : A → Prop, PLift (∀ a, B a → p a)

/-- a pair indexed by a subtype containing all inhabited fibers -/
abbrev FlexibleRestrictionSource : Type _ := Σ z : FlexibleRestrictionBase, Σ a : Subtype z.2.2.1, z.2.1 a.val
/-- a pair indexed by the ambient type with the same support condition -/
abbrev FlexibleRestrictionTarget : Type _ := Σ z : FlexibleRestrictionBase, Sigma z.2.1
noncomputable abbrev FlexibleRestrictionEquiv : FlexibleRestrictionSource ≃ FlexibleRestrictionTarget := Equiv.sigmaCongrRight fun z => Equiv.sigmaSubtypeEquivOfSubset z.2.1 z.2.2.1 z.2.2.2.down
noncomputable abbrev FlexibleRestrictionForward (x : FlexibleRestrictionSource) : FlexibleRestrictionTarget := FlexibleRestrictionEquiv x
noncomputable abbrev FlexibleRestrictionBackward (x : FlexibleRestrictionTarget) : FlexibleRestrictionSource := FlexibleRestrictionEquiv.symm x
/-- a dependent function on a family of pairs -/
abbrev SigmaFunction : Type _ := Σ A : Type, Σ B : A → Type, Σ C : ((a : A) → B a → Type), (x : Sigma B) → C x.1 x.2
/-- a function of two dependent arguments -/
abbrev CurriedSigmaFunction : Type _ := Σ A : Type, Σ B : A → Type, Σ C : ((a : A) → B a → Type), (a : A) → (b : B a) → C a b
noncomputable abbrev DepCurry (x : SigmaFunction) : CurriedSigmaFunction := by
  rcases x with ⟨A, B, C, f⟩
  exact ⟨A, B, C, Sigma.curry (γ := C) f⟩
noncomputable abbrev DepUncurry (x : CurriedSigmaFunction) : SigmaFunction := by
  rcases x with ⟨A, B, C, f⟩
  exact ⟨A, B, C, Sigma.uncurry (γ := C) f⟩
/-- an equivalence of index types, equivalences of corresponding fibers and a source pair -/
abbrev SigmaTransport : Type _ := Σ A : Type, Σ D : Type, Σ B : A → Type, Σ E : D → Type, Σ f : A ≃ D, ((a : A) → B a ≃ E (f a)) × Sigma B
/-- a pair in the target family -/
abbrev SigmaTransportResult : Type _ := Σ D : Type, Σ E : D → Type, Sigma E
noncomputable abbrev DirectPairImage (t : SigmaTransport) : SigmaTransportResult := by
  rcases t with ⟨A, D, B, E, f, g, x⟩
  exact ⟨D, E, Sigma.map (β₂ := E) f (fun a => g a) x⟩
noncomputable abbrev EquivPairImage (t : SigmaTransport) : SigmaTransportResult := by
  rcases t with ⟨A, D, B, E, f, g, x⟩
  exact ⟨D, E, Equiv.sigmaCongr f g x⟩
noncomputable abbrev PSigmaPairImage (t : SigmaTransport) : SigmaTransportResult := by
  rcases t with ⟨A, D, B, E, f, g, x⟩
  exact ⟨D, E, (Equiv.psigmaEquivSigma E) (PSigma.map (β₁ := B) (β₂ := E) f (fun a => g a) ⟨x.1, x.2⟩)⟩
/-- two elements of a dependent sum with preorders on the indices and on each fiber -/
abbrev DependentComparison : Type _ := Σ I : Type, Σ _ : Preorder I, Σ B : I → Type, Σ _ : ((i : I) → Preorder (B i)), Sigma B × Sigma B
noncomputable abbrev DepWeak (t : DependentComparison) : Prop := by
  rcases t with ⟨I, i, B, b, x, y⟩
  exact Sigma.LE x y
noncomputable abbrev DepStrict (t : DependentComparison) : Prop := by
  rcases t with ⟨I, i, B, b, x, y⟩
  exact Sigma.LT x y
noncomputable abbrev DepLex (t : DependentComparison) : Prop := by
  rcases t with ⟨I, i, B, b, x, y⟩
  exact Sigma.Lex (· < ·) (fun _ => (· < ·)) x y
/-- a pair of first order languages with an arity preserving map of their symbols -/
abbrev LanguageArrow : Type _ := Σ L M : FirstOrder.Language.{0,0}, L.LHom M
/-- two first order language maps with a common target -/
abbrev LanguageCospan : Type _ := Σ L M N : FirstOrder.Language.{0,0}, L.LHom N × M.LHom N
noncomputable abbrev LanguageFirstLeg (x : LanguageCospan) : LanguageArrow := by
  rcases x with ⟨L, M, N, f, g⟩
  exact ⟨L, N, f⟩
noncomputable abbrev LanguageSecondLeg (x : LanguageCospan) : LanguageArrow := by
  rcases x with ⟨L, M, N, f, g⟩
  exact ⟨M, N, g⟩
noncomputable abbrev LanguageLeftInclusion (x : LanguageCospan) : LanguageArrow := by
  rcases x with ⟨L, M, N, f, g⟩
  exact ⟨L, L.sum M, FirstOrder.Language.LHom.sumInl⟩
noncomputable abbrev LanguageRightInclusion (x : LanguageCospan) : LanguageArrow := by
  rcases x with ⟨L, M, N, f, g⟩
  exact ⟨M, L.sum M, FirstOrder.Language.LHom.sumInr⟩
noncomputable abbrev LanguageFirstComposite (x : LanguageCospan) : LanguageArrow := by
  rcases x with ⟨L, M, N, f, g⟩
  exact ⟨L, N, (f.sumElim g).comp FirstOrder.Language.LHom.sumInl⟩
noncomputable abbrev LanguageSecondComposite (x : LanguageCospan) : LanguageArrow := by
  rcases x with ⟨L, M, N, f, g⟩
  exact ⟨M, N, (f.sumElim g).comp FirstOrder.Language.LHom.sumInr⟩
noncomputable abbrev LanguageIdPost (x : LanguageArrow) : LanguageArrow := by
  rcases x with ⟨L, M, f⟩
  exact ⟨L, M, (FirstOrder.Language.LHom.id M).comp f⟩
noncomputable abbrev LanguageDoubledMap (x : LanguageArrow) : LanguageArrow := by
  rcases x with ⟨L, M, f⟩
  exact ⟨L.sum L, M.sum M, f.sumMap f⟩
noncomputable abbrev LanguageArrowInjective (x : LanguageArrow) : Prop := x.2.2.Injective
/-- a language map with a term in the source language -/
abbrev MapTermArgument : Type _ := Σ L M : FirstOrder.Language.{0,0}, Σ _ : L.LHom M, Σ A : Type, L.Term A
/-- a term in the target language -/
abbrev MapTermResult : Type _ := Σ M : FirstOrder.Language.{0,0}, Σ A : Type, M.Term A
noncomputable abbrev ImageMappedTerm (t : MapTermArgument) : MapTermResult := by
  rcases t with ⟨L, M, f, A, x⟩
  exact ⟨M, A, f.onTerm x⟩
noncomputable abbrev IdentityImageMappedTerm (t : MapTermArgument) : MapTermResult := by
  rcases t with ⟨L, M, f, A, x⟩
  exact ⟨M, A, (FirstOrder.Language.LHom.id M).onTerm (f.onTerm x)⟩
/-- a language map with a bounded formula in the source language -/
abbrev MapBoundedFormulaArgument : Type _ := Σ L M : FirstOrder.Language.{0,0}, Σ _ : L.LHom M, Σ A : Type, Σ n : ℕ, L.BoundedFormula A n
/-- a bounded formula in the target language -/
abbrev MapBoundedFormulaResult : Type _ := Σ M : FirstOrder.Language.{0,0}, Σ A : Type, Σ n : ℕ, M.BoundedFormula A n
noncomputable abbrev ImageMappedBoundedFormula (t : MapBoundedFormulaArgument) : MapBoundedFormulaResult := by
  rcases t with ⟨L, M, f, A, n, x⟩
  exact ⟨M, A, n, f.onBoundedFormula x⟩
noncomputable abbrev IdentityImageMappedBoundedFormula (t : MapBoundedFormulaArgument) : MapBoundedFormulaResult := by
  rcases t with ⟨L, M, f, A, n, x⟩
  exact ⟨M, A, n, (FirstOrder.Language.LHom.id M).onBoundedFormula (f.onBoundedFormula x)⟩
/-- a language map with a formula in the source language -/
abbrev MapFormulaArgument : Type _ := Σ L M : FirstOrder.Language.{0,0}, Σ _ : L.LHom M, Σ A : Type, L.Formula A
/-- a formula in the target language -/
abbrev MapFormulaResult : Type _ := Σ M : FirstOrder.Language.{0,0}, Σ A : Type, M.Formula A
noncomputable abbrev ImageMappedFormula (t : MapFormulaArgument) : MapFormulaResult := by
  rcases t with ⟨L, M, f, A, x⟩
  exact ⟨M, A, f.onFormula x⟩
noncomputable abbrev IdentityImageMappedFormula (t : MapFormulaArgument) : MapFormulaResult := by
  rcases t with ⟨L, M, f, A, x⟩
  exact ⟨M, A, (FirstOrder.Language.LHom.id M).onFormula (f.onFormula x)⟩
/-- a language map with a sentence in the source language -/
abbrev MapSentenceArgument : Type _ := Σ L M : FirstOrder.Language.{0,0}, Σ _ : L.LHom M, L.Sentence
/-- a sentence in the target language -/
abbrev MapSentenceResult : Type _ := Σ M : FirstOrder.Language.{0,0}, M.Sentence
noncomputable abbrev ImageMappedSentence (t : MapSentenceArgument) : MapSentenceResult := by
  rcases t with ⟨L, M, f, x⟩
  exact ⟨M, f.onSentence x⟩
noncomputable abbrev IdentityImageMappedSentence (t : MapSentenceArgument) : MapSentenceResult := by
  rcases t with ⟨L, M, f, x⟩
  exact ⟨M, (FirstOrder.Language.LHom.id M).onSentence (f.onSentence x)⟩
/-- a language map with a theory in the source language -/
abbrev MapTheoryArgument : Type _ := Σ L M : FirstOrder.Language.{0,0}, Σ _ : L.LHom M, L.Theory
/-- a theory in the target language -/
abbrev MapTheoryResult : Type _ := Σ M : FirstOrder.Language.{0,0}, M.Theory
noncomputable abbrev ImageMappedTheory (t : MapTheoryArgument) : MapTheoryResult := by
  rcases t with ⟨L, M, f, x⟩
  exact ⟨M, f.onTheory x⟩
noncomputable abbrev IdentityImageMappedTheory (t : MapTheoryArgument) : MapTheoryResult := by
  rcases t with ⟨L, M, f, x⟩
  exact ⟨M, (FirstOrder.Language.LHom.id M).onTheory (f.onTheory x)⟩
/-- a first order language, two structures and a homomorphism between them -/
abbrev StructureArrowHom : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M N : Type, Σ _ : L.Structure M, Σ _ : L.Structure N, L.Hom M N
noncomputable abbrev StructurePostHom (x : StructureArrowHom) : StructureArrowHom := by
  rcases x with ⟨L, M, N, s, t, f⟩
  exact ⟨L, M, N, s, t, (FirstOrder.Language.Hom.id L N).comp f⟩
/-- a first order language, two structures and a embedding between them -/
abbrev StructureArrowEmbedding : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M N : Type, Σ _ : L.Structure M, Σ _ : L.Structure N, L.Embedding M N
noncomputable abbrev StructurePostEmbedding (x : StructureArrowEmbedding) : StructureArrowEmbedding := by
  rcases x with ⟨L, M, N, s, t, f⟩
  exact ⟨L, M, N, s, t, (FirstOrder.Language.Embedding.refl L N).comp f⟩
/-- a first order language, two structures and a isomorphism between them -/
abbrev StructureArrowEquiv : Type _ := Σ L : FirstOrder.Language.{0,0}, Σ M N : Type, Σ _ : L.Structure M, Σ _ : L.Structure N, L.Equiv M N
noncomputable abbrev StructurePostEquiv (x : StructureArrowEquiv) : StructureArrowEquiv := by
  rcases x with ⟨L, M, N, s, t, f⟩
  exact ⟨L, M, N, s, t, (FirstOrder.Language.Equiv.refl L N).comp f⟩
noncomputable abbrev ArrowEquivToEmbedding (x : StructureArrowEquiv) : StructureArrowEmbedding := by
  rcases x with ⟨L, M, N, s, t, f⟩
  exact ⟨L, M, N, s, t, f.toEmbedding⟩
noncomputable abbrev ArrowEquivToHom (x : StructureArrowEquiv) : StructureArrowHom := by
  rcases x with ⟨L, M, N, s, t, f⟩
  exact ⟨L, M, N, s, t, f.toHom⟩
noncomputable abbrev ArrowEmbeddingToHom (x : StructureArrowEmbedding) : StructureArrowHom := by
  rcases x with ⟨L, M, N, s, t, f⟩
  exact ⟨L, M, N, s, t, f.toHom⟩
noncomputable abbrev ArrowEquivToEquiv (x : StructureArrowEquiv) : StructureArrowEquiv := by
  rcases x with ⟨L, M, N, s, t, f⟩
  exact ⟨L, N, M, t, s, f.symm⟩
/-- a walk with at least one edge in a simple graph -/
abbrev PositiveGraphWalk : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ u v : V, {p : G.Walk u v // ¬ p.Nil}
/-- a dart in its ambient graph -/
abbrev GraphWalkDart : Type _ := Σ V : Type, Σ G : SimpleGraph V, G.Dart
noncomputable abbrev WalkFirst (x : PositiveGraphWalk) : GraphWalkDart := by
  rcases x with ⟨V, G, u, v, p, h⟩
  exact ⟨V, G, p.firstDart h⟩
noncomputable abbrev WalkLast (x : PositiveGraphWalk) : GraphWalkDart := by
  rcases x with ⟨V, G, u, v, p, h⟩
  exact ⟨V, G, p.lastDart h⟩
noncomputable abbrev WalkHead (x : PositiveGraphWalk) : GraphWalkDart := by
  rcases x with ⟨V, G, u, v, p, h⟩
  exact ⟨V, G, p.darts.head (SimpleGraph.Walk.darts_eq_nil.not.mpr h)⟩
noncomputable abbrev WalkTailDart (x : PositiveGraphWalk) : GraphWalkDart := by
  rcases x with ⟨V, G, u, v, p, h⟩
  exact ⟨V, G, p.darts.getLast (SimpleGraph.Walk.darts_eq_nil.not.mpr h)⟩
/-- a nonempty chain of adjacent vertices -/
abbrev VertexWalkChain : Type _ := Σ V : Type, Σ G : SimpleGraph V, {l : List V // l ≠ [] ∧ l.IsChain G.Adj}
/-- a list of vertices in a simple graph -/
abbrev VertexWalkList : Type _ := Σ V : Type, Σ _ : SimpleGraph V, List V
noncomputable abbrev OriginalVertexWalkList (x : VertexWalkChain) : VertexWalkList := by
  rcases x with ⟨V, G, l, h, c⟩
  exact ⟨V, G, l⟩
noncomputable abbrev RebuiltVertexWalkList (x : VertexWalkChain) : VertexWalkList := by
  rcases x with ⟨V, G, l, h, c⟩
  exact ⟨V, G, (SimpleGraph.Walk.ofSupport (G := G) l h c).support⟩
/-- a nonempty chain of adjacent darts -/
abbrev DartWalkChain : Type _ := Σ V : Type, Σ G : SimpleGraph V, {l : List G.Dart // l ≠ [] ∧ l.IsChain G.DartAdj}
/-- a list of darts in a simple graph -/
abbrev DartWalkList : Type _ := Σ V : Type, Σ G : SimpleGraph V, List G.Dart
noncomputable abbrev OriginalDartWalkList (x : DartWalkChain) : DartWalkList := by
  rcases x with ⟨V, G, l, h, c⟩
  exact ⟨V, G, l⟩
noncomputable abbrev RebuiltDartWalkList (x : DartWalkChain) : DartWalkList := by
  rcases x with ⟨V, G, l, h, c⟩
  exact ⟨V, G, (SimpleGraph.Walk.ofDarts (G := G) l h c).darts⟩
/-- a graph, endpoints and a path with no repeated vertices -/
abbrev SimplePathEntry : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ u v : V, G.Path u v
/-- a graph embedding and a path in its source -/
abbrev EmbeddedPathEntry : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ W : Type, Σ H : SimpleGraph W, Σ _ : SimpleGraph.Embedding G H, Σ u v : V, G.Path u v
/-- two adjacent vertices of a simple graph in the indicated order -/
abbrev AdjacentPathEntry : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ u v : V, PLift (G.Adj u v)
/-- a simple graph and a chosen vertex -/
abbrev PointedPathEntry : Type _ := Σ V : Type, Σ _ : SimpleGraph V, V
noncomputable abbrev ReversedSimplePath (x : SimplePathEntry) : SimplePathEntry := by
  rcases x with ⟨V, G, u, v, p⟩
  exact ⟨V, G, v, u, SimpleGraph.Path.reverse p⟩
noncomputable abbrev EmbeddedSimplePath (x : EmbeddedPathEntry) : SimplePathEntry := by
  rcases x with ⟨V, G, W, H, e, u, v, p⟩
  exact ⟨W, H, e u, e v, SimpleGraph.Path.mapEmbedding e p⟩
noncomputable abbrev MappedSimplePath (x : EmbeddedPathEntry) : SimplePathEntry := by
  rcases x with ⟨V, G, W, H, e, u, v, p⟩
  exact ⟨W, H, e u, e v, SimpleGraph.Path.map e.toHom e.injective p⟩
noncomputable abbrev SingleSimplePath (x : AdjacentPathEntry) : SimplePathEntry := by
  rcases x with ⟨V, G, u, v, ⟨h⟩⟩
  exact ⟨V, G, u, v, SimpleGraph.Path.singleton h⟩
noncomputable abbrev NilSimplePath (x : PointedPathEntry) : SimplePathEntry := by
  rcases x with ⟨V, G, u⟩
  exact ⟨V, G, u, u, SimpleGraph.Path.nil⟩
noncomputable abbrev SimplePathSize (x : SimplePathEntry) : ℝ := x.2.2.2.2.val.length
/-- a finite set of triples and one of its members, with three vertex types -/
abbrev TripartiteFace : Type _ := Σ A B C : Type, Σ t : Finset (A × B × C), {x // x ∈ t}
noncomputable abbrev TripartiteAdjacent (x : TripartiteFace) : Prop := by
  classical
  rcases x with ⟨A, B, C, t, ⟨a, b, c⟩, h⟩
  exact SimpleGraph.TripartiteFromTriangles.Rel t (Sum.inl a) (Sum.inr (Sum.inl b))
noncomputable abbrev TripartiteClique (x : TripartiteFace) : Prop := by
  classical
  rcases x with ⟨A, B, C, t, ⟨a, b, c⟩, h⟩
  exact (SimpleGraph.TripartiteFromTriangles.graph t).IsNClique 3 (SimpleGraph.TripartiteFromTriangles.toTriangle (a, b, c))
/-- two nested finite vertex sets and a component after deleting the larger set -/
abbrev NestedGraphDeletion : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ K L : Finset V, PLift (K ≤ L) × G.ComponentCompl (L : Set V)
/-- a component after deleting a specified finite vertex set -/
abbrev RemainingComponent : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ K : Finset V, G.ComponentCompl (K : Set V)
/-- a graph together with its vertex type -/
abbrev DeletionGraph : Type _ := Σ V : Type, SimpleGraph V
noncomputable abbrev ContainingComponent (x : NestedGraphDeletion) : RemainingComponent := by
  rcases x with ⟨V, G, K, L, ⟨h⟩, c⟩
  exact ⟨V, G, K, SimpleGraph.ComponentCompl.hom (show (K : Set V) ⊆ L from h) c⟩
noncomputable abbrev FunctorialComponent (x : NestedGraphDeletion) : RemainingComponent := by
  rcases x with ⟨V, G, K, L, ⟨h⟩, c⟩
  exact ⟨V, G, K, (G.componentComplFunctor.map (CategoryTheory.homOfLE h).op) c⟩
noncomputable abbrev ComponentUnderlyingGraph (x : RemainingComponent) : DeletionGraph := by
  rcases x with ⟨V, G, K, c⟩
  exact ⟨_, SimpleGraph.ComponentCompl.coeGraph c⟩
noncomputable abbrev ComponentInducedGraph (x : RemainingComponent) : DeletionGraph := by
  rcases x with ⟨V, G, K, c⟩
  exact ⟨_, G.induce (c : Set V)⟩
/-- a simple graph with a specified induced subgraph -/
abbrev InducedSubgraphEntry : Type _ := Σ V : Type, Σ G : SimpleGraph V, {S : G.Subgraph // S.IsInduced}
/-- a graph homomorphism from a subgraph to its ambient graph -/
abbrev InducedGraphArrow : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ S : G.Subgraph, SimpleGraph.Hom S.coe G
noncomputable abbrev InducedGraphEmbeddingHom (x : InducedSubgraphEntry) : InducedGraphArrow := by
  rcases x with ⟨V, G, S, h⟩
  exact ⟨V, G, S, (SimpleGraph.Embedding.ofIsInduced S h).toHom⟩
noncomputable abbrev InducedGraphHom (x : InducedSubgraphEntry) : InducedGraphArrow := by
  rcases x with ⟨V, G, S, h⟩
  exact ⟨V, G, S, S.hom⟩
/-- a graph with a walk having no repeated edges -/
abbrev TrailEdgeEntry : Type _ := Σ V : Type, Σ G : SimpleGraph V, Σ u v : V, {p : G.Walk u v // p.IsTrail}
noncomputable abbrev TrailEdgeCount (x : TrailEdgeEntry) : ℝ := by
  rcases x with ⟨V, G, u, v, p, h⟩
  exact Nat.cast h.edgesFinset.card
noncomputable abbrev TrailWalkLength (x : TrailEdgeEntry) : ℝ := by
  rcases x with ⟨V, G, u, v, p, h⟩
  exact Nat.cast p.length
/-- a finitely supported function on one fiber of a family, with a pointed codomain -/
abbrev MarkedFiberFunction : Type _ := Σ I : Type, Σ B : I → Type, Σ M : Type, Σ _ : Zero M, Σ i : I, Finsupp (B i) M
/-- a finitely supported function on a dependent sum with a chosen index -/
abbrev MarkedSigmaFunction : Type _ := Σ I : Type, Σ B : I → Type, Σ M : Type, Σ _ : Zero M, Σ _ : I, Finsupp (Sigma B) M
/-- a finite set of indices -/
abbrev SliceIndices : Type _ := Σ I : Type, Finset I
noncomputable abbrev FiberZeroExtension (x : MarkedFiberFunction) : MarkedSigmaFunction := by
  rcases x with ⟨I, B, M, z, i, f⟩
  exact ⟨I, B, M, z, i, Finsupp.embSigma (ι := B) f⟩
noncomputable abbrev MarkedSlice (x : MarkedSigmaFunction) : MarkedFiberFunction := by
  rcases x with ⟨I, B, M, z, i, f⟩
  exact ⟨I, B, M, z, i, f.split i⟩
noncomputable abbrev OccupiedFibers (x : MarkedSigmaFunction) : SliceIndices := by
  rcases x with ⟨I, B, M, z, i, f⟩
  exact ⟨I, f.splitSupport⟩
noncomputable abbrev SliceSizeSupport (x : MarkedSigmaFunction) : SliceIndices := by
  rcases x with ⟨I, B, M, z, i, f⟩
  exact ⟨I, (f.splitComp (fun _ x => x.support.card) (by intro j x; simp)).support⟩
abbrev FiniteSupportRestrictionBase : Type 1 := Σ A : Type, Σ M : Type, Σ _ : AddCommMonoid M, Set A

/-- a finitely supported function into an additive commutative monoid supported within the specified set -/
abbrev FiniteSupportRestrictionSource : Type _ := Σ z : FiniteSupportRestrictionBase, let _ := z.2.2.1; {f : Finsupp z.1 z.2.1 // (f.support : Set z.1) ⊆ z.2.2.2}
/-- a finitely supported function defined on that set -/
abbrev FiniteSupportRestrictionTarget : Type _ := Σ z : FiniteSupportRestrictionBase, let _ := z.2.2.1; Finsupp (↥z.2.2.2) z.2.1
noncomputable abbrev FiniteSupportRestrictionEquiv : FiniteSupportRestrictionSource ≃ FiniteSupportRestrictionTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.1; Finsupp.restrictSupportEquiv z.2.2.2 z.2.1
noncomputable abbrev FiniteSupportRestrictionForward (x : FiniteSupportRestrictionSource) : FiniteSupportRestrictionTarget := FiniteSupportRestrictionEquiv x
noncomputable abbrev FiniteSupportRestrictionBackward (x : FiniteSupportRestrictionTarget) : FiniteSupportRestrictionSource := FiniteSupportRestrictionEquiv.symm x
abbrev SingletonSupportEvaluationBase : Type 1 := Σ A : Type, Σ _ : PLift (Subsingleton A), Σ _ : A, Σ M : Type, Zero M

/-- a finitely supported function with a distinguished input on a subsingleton domain -/
abbrev SingletonSupportEvaluationSource : Type _ := Σ z : SingletonSupportEvaluationBase, let _ := z.2.2.2.2; Finsupp z.1 z.2.2.2.1
/-- a value in the pointed codomain with the same domain data -/
abbrev SingletonSupportEvaluationTarget : Type _ := Σ z : SingletonSupportEvaluationBase, z.2.2.2.1
noncomputable abbrev SingletonSupportEvaluationEquiv : SingletonSupportEvaluationSource ≃ SingletonSupportEvaluationTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1.down; let _ := z.2.2.2.2; Finsupp.uniqueEquiv z.2.2.1
noncomputable abbrev SingletonSupportEvaluationForward (x : SingletonSupportEvaluationSource) : SingletonSupportEvaluationTarget := SingletonSupportEvaluationEquiv x
noncomputable abbrev SingletonSupportEvaluationBackward (x : SingletonSupportEvaluationTarget) : SingletonSupportEvaluationSource := SingletonSupportEvaluationEquiv.symm x
/-- a section of a family of abelian groups on a specified finite subset -/
abbrev FiniteSectionEntry : Type _ := Σ I : Type, Σ B : I → Type, Σ _ : ((i : I) → AddCommGroup (B i)), Σ s : Finset I, (i : ↥s) → B i.val
/-- a dependent finitely supported section of a family of abelian groups -/
abbrev SupportedSectionEntry : Type _ := Σ I : Type, Σ B : I → Type, Σ _ : ((i : I) → AddCommGroup (B i)), DFinsupp B
/-- a finitely supported section with a specified restriction predicate -/
abbrev SubsetSectionEntry : Type _ := Σ I : Type, Σ B : I → Type, Σ _ : ((i : I) → AddCommGroup (B i)), (I → Prop) × DFinsupp B
noncomputable abbrev GroupSectionExtension (y : FiniteSectionEntry) : SupportedSectionEntry := by
  classical
  rcases y with ⟨I, B, b, s, x⟩
  exact ⟨I, B, b, DFinsupp.mkAddGroupHom (β := B) s x⟩
noncomputable abbrev DirectSectionExtension (y : FiniteSectionEntry) : SupportedSectionEntry := by
  classical
  rcases y with ⟨I, B, b, s, x⟩
  exact ⟨I, B, b, DFinsupp.mk s x⟩
noncomputable abbrev LinearSectionRestriction (y : SubsetSectionEntry) : SupportedSectionEntry := by
  classical
  rcases y with ⟨I, B, b, p, x⟩
  exact ⟨Subtype p, fun i => B i.val, fun i => b i.val, DFinsupp.subtypeDomainLinearMap (γ := ℤ) (β := B) p x⟩
noncomputable abbrev DirectSectionRestriction (y : SubsetSectionEntry) : SupportedSectionEntry := by
  classical
  rcases y with ⟨I, B, b, p, x⟩
  exact ⟨Subtype p, fun i => B i.val, fun i => b i.val, DFinsupp.subtypeDomain p x⟩
noncomputable abbrev IdentitySectionPullback (y : SupportedSectionEntry) : SupportedSectionEntry := by
  classical
  rcases y with ⟨I, B, b, x⟩
  exact ⟨I, B, b, DFinsupp.comapDomain' id (h' := id) (fun _ => rfl) x⟩
/-- a sparse height vector (nonzero, with finite index type) over a field with an admissible family of absolute values -/
abbrev SparseHeightVector : Type _ := Σ K : Type, Σ _ : Field K, Σ _ : Height.AdmissibleAbsValues K, Σ I : Type, Σ _ : PLift (Finite I), {x : Finsupp I K // x ≠ 0}
noncomputable abbrev SparseHeightVectormulHeight (y : SparseHeightVector) : ℝ := by
  rcases y with ⟨K, f, h, I, ⟨i⟩, x⟩
  exact Finsupp.mulHeight x.val
noncomputable abbrev SparseHeightVectorlogHeight (y : SparseHeightVector) : ℝ := by
  rcases y with ⟨K, f, h, I, ⟨i⟩, x⟩
  exact Finsupp.logHeight x.val
/-- a finite height vector (nonzero, with finite index type) over a field with an admissible family of absolute values -/
abbrev FiniteHeightVector : Type _ := Σ K : Type, Σ _ : Field K, Σ _ : Height.AdmissibleAbsValues K, Σ I : Type, Σ _ : PLift (Finite I), {x : I → K // x ≠ 0}
noncomputable abbrev FiniteHeightVectormulHeight (y : FiniteHeightVector) : ℝ := by
  rcases y with ⟨K, f, h, I, ⟨i⟩, x⟩
  exact Height.mulHeight x.val
noncomputable abbrev FiniteHeightVectorlogHeight (y : FiniteHeightVector) : ℝ := by
  rcases y with ⟨K, f, h, I, ⟨i⟩, x⟩
  exact Height.logHeight x.val
/-- a height field element over a field with an admissible family of absolute values -/
abbrev HeightFieldEntry : Type _ := Σ K : Type, Σ _ : Field K, Σ _ : Height.AdmissibleAbsValues K, K
noncomputable abbrev HeightFieldEntrymulHeight (y : HeightFieldEntry) : ℝ := by
  rcases y with ⟨K, f, h, x⟩
  exact Height.mulHeight₁ x
noncomputable abbrev HeightFieldEntrylogHeight (y : HeightFieldEntry) : ℝ := by
  rcases y with ⟨K, f, h, x⟩
  exact Height.logHeight₁ x
/-- a real weight function and a finitely supported real vector -/
abbrev WeightedRealSection : Type _ := Σ I : Type, (I → ℝ) × Finsupp I ℝ
/-- a finitely supported real vector and two indices -/
abbrev PairedRealSection : Type _ := Σ I : Type, Finsupp I ℝ × I × I
noncomputable abbrev SparseWeight (x : WeightedRealSection) : ℝ := by
  rcases x with ⟨I, w, f⟩
  exact Finsupp.weight w f
noncomputable abbrev SparseWeightedSum (x : WeightedRealSection) : ℝ := by
  rcases x with ⟨I, w, f⟩
  exact f.sum (fun i a => a * w i)
noncomputable abbrev SymmetricSparseEntry (x : PairedRealSection) : ℝ := by
  rcases x with ⟨I, f, i, j⟩
  exact f.sym2Mul (Sym2.mk i j)
noncomputable abbrev SparseMarkedProduct (x : PairedRealSection) : ℝ := by
  rcases x with ⟨I, f, i, j⟩
  exact f i * f j
/-- a finitely supported vector of natural multiplicities -/
abbrev SparseNatEntry : Type _ := Σ I : Type, Finsupp I ℕ
/-- a multiplicity function on pairs of multiplicity vectors -/
abbrev SparseSplitEntry : Type _ := Σ I : Type, Finsupp (Finsupp I ℕ × Finsupp I ℕ) ℕ
noncomputable abbrev SparseSplitMultiplicity (x : SparseNatEntry) : SparseSplitEntry := by
  classical
  rcases x with ⟨I, f⟩
  exact ⟨I, Finsupp.antidiagonal' f⟩
noncomputable abbrev MultisetSplitMultiplicity (x : SparseNatEntry) : SparseSplitEntry := by
  classical
  rcases x with ⟨I, f⟩
  exact ⟨I, Multiset.toFinsupp ((Finsupp.toMultiset f).antidiagonal.map (Prod.map Multiset.toFinsupp Multiset.toFinsupp))⟩
/-- a matrix whose row and column types are both disjoint sums, with a distinguished zero entry -/
abbrev PartitionedMatrix : Type _ := Σ A B C D R : Type, Σ _ : Zero R, Matrix (A ⊕ B) (C ⊕ D) R
/-- four compatible rectangular matrices, in row order, with a distinguished zero entry -/
abbrev FourMatrixBlocks : Type _ := Σ A B C D R : Type, Σ _ : Zero R, Matrix A C R × Matrix A D R × Matrix B C R × Matrix B D R
noncomputable abbrev MatrixFourBlocks (x : PartitionedMatrix) : FourMatrixBlocks := by
  rcases x with ⟨A, B, C, D, R, z, M⟩
  exact ⟨A, B, C, D, R, z, M.toBlocks₁₁, M.toBlocks₁₂, M.toBlocks₂₁, M.toBlocks₂₂⟩
noncomputable abbrev MatrixAssembleBlocks (x : FourMatrixBlocks) : PartitionedMatrix := by
  rcases x with ⟨A, B, C, D, R, z, P, Q, S, T⟩
  exact ⟨A, B, C, D, R, z, Matrix.fromBlocks P Q S T⟩
noncomputable abbrev TwoBlockDiagonal (x : PartitionedMatrix) : Prop := by
  rcases x with ⟨A, B, C, D, R, z, M⟩
  exact M.IsTwoBlockDiagonal
noncomputable abbrev OffDiagonalZero (x : FourMatrixBlocks) : Prop := by
  rcases x with ⟨A, B, C, D, R, z, P, Q, S, T⟩
  exact Q = 0 ∧ S = 0
/-- a square matrix and a predicate selecting its row and column indices -/
abbrev PrincipalBlockChoice : Type _ := Σ I R : Type, Matrix I I R × (I → Prop)
/-- a square matrix together with its index and coefficient types -/
abbrev SquareBlockValue : Type _ := Σ I R : Type, Matrix I I R
/-- a semiring homomorphism and a square matrix of finite size over its source -/
abbrev MatrixCoefficientMap : Type _ := Σ I R S : Type, Σ _ : Fintype I, Σ _ : Semiring R, Σ _ : Semiring S, (R →+* S) × Matrix I I R
/-- a finite real matrix and a real linear functional at each position -/
abbrev WeightedMatrixEntry : Type _ := Σ I J : Type, Σ _ : Fintype I, Σ _ : Fintype J, (I → J → (ℝ →ₗ[ℝ] ℝ)) × Matrix I J ℝ
noncomputable abbrev PredicateBlock (x : PrincipalBlockChoice) : SquareBlockValue := by
  rcases x with ⟨I, R, M, p⟩
  exact ⟨Subtype p, R, M.toSquareBlockProp p⟩
noncomputable abbrev RestrictedMatrix (x : PrincipalBlockChoice) : SquareBlockValue := by
  rcases x with ⟨I, R, M, p⟩
  exact ⟨Subtype p, R, M.submatrix (Subtype.val : Subtype p → I) (Subtype.val : Subtype p → I)⟩
noncomputable abbrev RingMappedMatrix (x : MatrixCoefficientMap) : SquareBlockValue := by
  classical
  rcases x with ⟨I, R, S, i, r, s, f, M⟩
  exact ⟨I, S, f.mapMatrix M⟩
noncomputable abbrev EntryMappedMatrix (x : MatrixCoefficientMap) : SquareBlockValue := by
  classical
  rcases x with ⟨I, R, S, i, r, s, f, M⟩
  exact ⟨I, S, M.map f⟩
noncomputable abbrev LiftedMatrixFunctional (x : WeightedMatrixEntry) : ℝ := by
  classical
  rcases x with ⟨I, J, i, j, f, M⟩
  exact Matrix.liftLinear ℝ f M
noncomputable abbrev SummedMatrixFunctional (x : WeightedMatrixEntry) : ℝ := by
  classical
  rcases x with ⟨I, J, i, j, f, M⟩
  exact ∑ i, ∑ j, f i j (M i j)
/-- a tuple in a linearly ordered type with a distinguished index -/
abbrev MarkedSortedTuple : Type _ := Σ A : Type, Σ _ : LinearOrder A, Σ n : ℕ, (Fin n → A) × Fin n
/-- a tuple with an element of its graph ordered by value then index -/
abbrev TupleGraphVertex : Type _ := Σ A : Type, Σ _ : LinearOrder A, Σ n : ℕ, Σ f : Fin n → A, ↥(Tuple.graph f)
/-- a coordinate in its own type -/
abbrev TupleMarkedValue : Type _ := Σ A : Type, A
noncomputable abbrev TupleIndexVertex (x : MarkedSortedTuple) : TupleGraphVertex := by
  rcases x with ⟨A, l, n, f, i⟩
  exact ⟨A, l, n, f, Tuple.graphEquiv₁ f i⟩
noncomputable abbrev TupleRankVertex (x : MarkedSortedTuple) : TupleGraphVertex := by
  rcases x with ⟨A, l, n, f, i⟩
  exact ⟨A, l, n, f, Tuple.graphEquiv₂ f i⟩
noncomputable abbrev TuplePermVertex (x : MarkedSortedTuple) : TupleGraphVertex := by
  rcases x with ⟨A, l, n, f, i⟩
  exact ⟨A, l, n, f, Tuple.graphEquiv₁ f (Tuple.sort f i)⟩
noncomputable abbrev TupleVertexValue (x : TupleGraphVertex) : TupleMarkedValue := by
  rcases x with ⟨A, l, n, f, y⟩
  exact ⟨A, Tuple.graph.proj y⟩
noncomputable abbrev TupleMarkedCoordinate (x : MarkedSortedTuple) : TupleMarkedValue := by
  rcases x with ⟨A, l, n, f, i⟩
  exact ⟨A, f i⟩
/-- a univariate functor with a specified quotient polynomial presentation -/
abbrev QPFPresentation : Type _ := Σ F : Type → Type, QPF.{0,0,0} F
noncomputable abbrev QPFSuppPreservationTest (x : QPFPresentation) : Prop := by
  rcases x with ⟨F, q⟩
  exact q.SuppPreservation
noncomputable abbrev QPFLiftpPreservationTest (x : QPFPresentation) : Prop := by
  rcases x with ⟨F, q⟩
  exact q.LiftpPreservation
noncomputable abbrev QPFIsUniformTest (x : QPFPresentation) : Prop := by
  rcases x with ⟨F, q⟩
  exact q.IsUniform
/-- a multivariate functor with a specified quotient polynomial presentation -/
abbrev MvQPFPresentation : Type _ := Σ n : ℕ, Σ F : TypeVec.{0} n → Type, MvQPF F
noncomputable abbrev MvQPFSuppPreservationTest (x : MvQPFPresentation) : Prop := by
  rcases x with ⟨n, F, q⟩
  exact q.SuppPreservation
noncomputable abbrev MvQPFLiftPPreservationTest (x : MvQPFPresentation) : Prop := by
  rcases x with ⟨n, F, q⟩
  exact q.LiftPPreservation
noncomputable abbrev MvQPFIsUniformTest (x : MvQPFPresentation) : Prop := by
  rcases x with ⟨n, F, q⟩
  exact q.IsUniform
/-- a pair of finitely supported natural exponent vectors with ordered indices -/
abbrev SparseOrderPair : Type _ := Σ I : Type, Σ _ : LinearOrder I, Finsupp I ℕ × Finsupp I ℕ
noncomputable abbrev SparseLexLT (x : SparseOrderPair) : Prop := by
  rcases x with ⟨I, i, f, g⟩
  exact Finsupp.Lex (· < ·) (· < ·) f g
noncomputable abbrev SparseDLexLT (x : SparseOrderPair) : Prop := by
  rcases x with ⟨I, i, f, g⟩
  exact Finsupp.DegLex (· < ·) (· < ·) f g
noncomputable abbrev SparseHigherDegree (x : SparseOrderPair) : Prop := by
  rcases x with ⟨I, i, f, g⟩
  exact f.degree < g.degree
noncomputable abbrev SparseSameDegree (x : SparseOrderPair) : Prop := by
  rcases x with ⟨I, i, f, g⟩
  exact f.degree = g.degree
noncomputable abbrev SparseDepLex (x : SparseOrderPair) : Prop := by
  rcases x with ⟨I, i, f, g⟩
  exact DFinsupp.Lex (· < ·) (fun _ => (· < ·)) f.toDFinsupp g.toDFinsupp
/-- a finitely supported function constant on equivalence classes and a chosen point -/
abbrev SparseDescentArgument : Type _ := Σ I M : Type, Σ _ : Zero M, Σ s : Setoid I, Σ f : Finsupp I M, PLift (∀ a b, s a b → f a = f b) × I
/-- a value in the codomain of a descending function -/
abbrev SparseDescentValue : Type _ := Σ M : Type, M
noncomputable abbrev QuotientSparseValue (x : SparseDescentArgument) : SparseDescentValue := by
  rcases x with ⟨I, M, z, s, f, ⟨h⟩, i⟩
  exact ⟨M, Quotient.liftFinsupp (s := s) f h (Quotient.mk s i)⟩
noncomputable abbrev OriginalSparseValue (x : SparseDescentArgument) : SparseDescentValue := by
  rcases x with ⟨I, M, z, s, f, ⟨h⟩, i⟩
  exact ⟨M, f i⟩
/-- a finitely supported function on a sum of fibers into an additive type with zero -/
abbrev TotalSparseSection : Type _ := Σ I : Type, Σ B : I → Type, Σ M : Type, Σ _ : AddZeroClass M, Finsupp (Sigma B) M
/-- a finitely supported dependent family of finitely supported functions on the fibers -/
abbrev SlicedSparseSection : Type _ := Σ I : Type, Σ B : I → Type, Σ M : Type, Σ _ : AddZeroClass M, DFinsupp (fun i => Finsupp (B i) M)
noncomputable abbrev SparseDisassembly (x : TotalSparseSection) : SlicedSparseSection := by
  rcases x with ⟨I, B, M, z, f⟩
  exact ⟨I, B, M, z, (sigmaFinsuppAddEquivDFinsupp (η := B) (N := M)) f⟩
noncomputable abbrev SparseAssembly (x : SlicedSparseSection) : TotalSparseSection := by
  rcases x with ⟨I, B, M, z, f⟩
  exact ⟨I, B, M, z, (sigmaFinsuppAddEquivDFinsupp (η := B) (N := M)).symm f⟩
/-- a list with repetitions allowed and its element type -/
abbrev OccurrenceList : Type _ := Σ A : Type, List A
/-- a multiset of lists over one type -/
abbrev RotatedLists : Type _ := Σ A : Type, Multiset (List A)
noncomputable abbrev OccurrencePairs (x : OccurrenceList) : ℝ := by
  rcases x with ⟨A, l⟩
  exact Nat.cast (l.offDiag.length)
noncomputable abbrev DistinctPositions (x : OccurrenceList) : ℝ := by
  rcases x with ⟨A, l⟩
  exact Nat.cast (l.length * (l.length - 1))
noncomputable abbrev SuccessivePairs (x : OccurrenceList) : ℝ := by
  rcases x with ⟨A, l⟩
  exact Nat.cast (l.consecutivePairs.length)
noncomputable abbrev ListTailCount (x : OccurrenceList) : ℝ := by
  rcases x with ⟨A, l⟩
  exact Nat.cast (l.tail.length)
noncomputable abbrev OccurrenceRotations (x : OccurrenceList) : RotatedLists := by
  rcases x with ⟨A, l⟩
  exact ⟨A, l.cyclicPermutations⟩
noncomputable abbrev OccurrenceCycleLists (x : OccurrenceList) : RotatedLists := by
  rcases x with ⟨A, l⟩
  exact ⟨A, (l : Cycle A).lists⟩
/-- a real list and a natural index starting at zero -/
abbrev ListWithIndex : Type _ := List ℝ × ℕ
noncomputable abbrev ListSparseValue (x : ListWithIndex) : ℝ := by
  classical
  exact x.1.toFinsupp x.2
noncomputable abbrev ListPaddedValue (x : ListWithIndex) : ℝ := by
  classical
  exact x.1.getD x.2 0
/-- a strictly increasing list with a valid index -/
abbrev StrictListRank : Type _ := Σ A : Type, Σ _ : LinearOrder A, Σ l : List A, PLift l.SortedLT × Fin l.length
/-- an exhaustive list without repetitions and a valid index -/
abbrev CompleteListRank : Type _ := Σ A : Type, Σ l : List A, PLift l.Nodup × PLift (∀ x : A, x ∈ l) × Fin l.length
/-- an element in the given type -/
abbrev RankedListEntry : Type _ := Σ A : Type, A
noncomputable abbrev AscendingRankValue (x : StrictListRank) : RankedListEntry := by
  rcases x with ⟨A, i, l, ⟨h⟩, j⟩
  exact ⟨A, (List.SortedLT.getIso l h j).val⟩
noncomputable abbrev AscendingRankDirect (x : StrictListRank) : RankedListEntry := by
  rcases x with ⟨A, i, l, ⟨h⟩, j⟩
  exact ⟨A, l.get j⟩
noncomputable abbrev CompleteRankValue (x : CompleteListRank) : RankedListEntry := by
  rcases x with ⟨A, l, ⟨h⟩, ⟨e⟩, j⟩
  exact ⟨A, (List.Nodup.getBijectionOfForallMemList l h e).val j⟩
noncomputable abbrev CompleteRankDirect (x : CompleteListRank) : RankedListEntry := by
  rcases x with ⟨A, l, ⟨h⟩, ⟨e⟩, j⟩
  exact ⟨A, l.get j⟩
/-- an unordered pair with equal entries -/
abbrev DiagonalPairDatum : Type _ := Σ A : Type, {s : Sym2 A // s.IsDiag}
/-- an unordered pair whose entries satisfy a specified predicate -/
abbrev SupportedPairDatum : Type _ := Σ A : Type, Σ P : A → Prop, Σ s : Sym2 A, PLift (∀ a ∈ s, P a)
/-- an unordered pair in its ambient type -/
abbrev UnderlyingPairDatum : Type _ := Σ A : Type, Sym2 A
noncomputable abbrev ReformedDiagonalPair (x : DiagonalPairDatum) : UnderlyingPairDatum := by
  rcases x with ⟨A, s, h⟩
  exact ⟨A, Sym2.diag (s.diagElem h)⟩
noncomputable abbrev UnderlyingDiagonalPair (x : DiagonalPairDatum) : UnderlyingPairDatum := by
  rcases x with ⟨A, s, h⟩
  exact ⟨A, s⟩
noncomputable abbrev ProjectedSupportedPair (x : SupportedPairDatum) : UnderlyingPairDatum := by
  rcases x with ⟨A, P, s, ⟨h⟩⟩
  exact ⟨A, (s.pmap (P := P) Subtype.mk h).map Subtype.val⟩
noncomputable abbrev UnderlyingSupportedPair (x : SupportedPairDatum) : UnderlyingPairDatum := by
  rcases x with ⟨A, P, s, ⟨h⟩⟩
  exact ⟨A, s⟩
abbrev FiniteSelfEmbeddingBase : Type 1 := Σ A : Type, PLift (Finite A)

/-- an embedding of a finite type into itself -/
abbrev FiniteSelfEmbeddingSource : Type _ := Σ z : FiniteSelfEmbeddingBase, z.1 ↪ z.1
/-- a permutation of the finite type -/
abbrev FiniteSelfEmbeddingTarget : Type _ := Σ z : FiniteSelfEmbeddingBase, z.1 ≃ z.1
noncomputable abbrev FiniteSelfEmbeddingEquiv : FiniteSelfEmbeddingSource ≃ FiniteSelfEmbeddingTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.down; Equiv.embeddingEquivOfFinite z.1
noncomputable abbrev FiniteSelfEmbeddingForward (x : FiniteSelfEmbeddingSource) : FiniteSelfEmbeddingTarget := FiniteSelfEmbeddingEquiv x
noncomputable abbrev FiniteSelfEmbeddingBackward (x : FiniteSelfEmbeddingTarget) : FiniteSelfEmbeddingSource := FiniteSelfEmbeddingEquiv.symm x
abbrev DisjointRangeEmbeddingBase : Type 1 := Type × Type × Type

/-- two embeddings with a common target and disjoint images -/
abbrev DisjointRangeEmbeddingSource : Type _ := Σ z : DisjointRangeEmbeddingBase, {f : (z.1 ↪ z.2.2) × (z.2.1 ↪ z.2.2) // Disjoint (Set.range f.1) (Set.range f.2)}
/-- an embedding and another into the complement of its range -/
abbrev DisjointRangeEmbeddingTarget : Type _ := Σ z : DisjointRangeEmbeddingBase, Σ f : z.1 ↪ z.2.2, z.2.1 ↪ ↥(Set.range f)ᶜ
noncomputable abbrev DisjointRangeEmbeddingEquiv : DisjointRangeEmbeddingSource ≃ DisjointRangeEmbeddingTarget := Equiv.sigmaCongrRight fun _ => Equiv.prodEmbeddingDisjointEquivSigmaEmbeddingRestricted
noncomputable abbrev DisjointRangeEmbeddingForward (x : DisjointRangeEmbeddingSource) : DisjointRangeEmbeddingTarget := DisjointRangeEmbeddingEquiv x
noncomputable abbrev DisjointRangeEmbeddingBackward (x : DisjointRangeEmbeddingTarget) : DisjointRangeEmbeddingSource := DisjointRangeEmbeddingEquiv.symm x
abbrev SetFamilyEntryBase : Type 1 := Σ A : Type, Σ B : A → Type, Set A × ((i : A) → Set (B i))

/-- a member of the dependent sum of a family of sets -/
abbrev SetFamilyEntrySource : Type _ := Σ z : SetFamilyEntryBase, ↥(z.2.2.1.sigma z.2.2.2)
/-- a restricted index and an element of its fiber set -/
abbrev SetFamilyEntryTarget : Type _ := Σ z : SetFamilyEntryBase, Σ i : ↥z.2.2.1, ↥(z.2.2.2 i)
noncomputable abbrev SetFamilyEntryEquiv : SetFamilyEntrySource ≃ SetFamilyEntryTarget := Equiv.sigmaCongrRight fun z => Equiv.Set.sigma z.2.2.1 z.2.2.2
noncomputable abbrev SetFamilyEntryForward (x : SetFamilyEntrySource) : SetFamilyEntryTarget := SetFamilyEntryEquiv x
noncomputable abbrev SetFamilyEntryBackward (x : SetFamilyEntryTarget) : SetFamilyEntrySource := SetFamilyEntryEquiv.symm x
abbrev FunctionFiberEntryBase : Type 1 := Σ A B : Type, (A → B) × (A → Type)

/-- a family indexed by the dependent sum of the fibers of a function -/
abbrev FunctionFiberEntrySource : Type _ := Σ z : FunctionFiberEntryBase, (s : Σ y : z.2.1, {x : z.1 // z.2.2.1 x = y}) → z.2.2.2 s.2.1
/-- the same family indexed by its domain -/
abbrev FunctionFiberEntryTarget : Type _ := Σ z : FunctionFiberEntryBase, (x : z.1) → z.2.2.2 x
noncomputable abbrev FunctionFiberEntryEquiv : FunctionFiberEntrySource ≃ FunctionFiberEntryTarget := Equiv.sigmaCongrRight fun z => Equiv.piCongrSigmaFiber (f := z.2.2.1) (fun a => Equiv.refl (z.2.2.2 a))
noncomputable abbrev FunctionFiberEntryForward (x : FunctionFiberEntrySource) : FunctionFiberEntryTarget := FunctionFiberEntryEquiv x
noncomputable abbrev FunctionFiberEntryBackward (x : FunctionFiberEntryTarget) : FunctionFiberEntrySource := FunctionFiberEntryEquiv.symm x
abbrev PointOptionEntryBase : Type 1 := Σ A : Type, Inhabited A

/-- a value in a type with a chosen default -/
abbrev PointOptionEntrySource : Type _ := Σ z : PointOptionEntryBase, z.1
/-- the default as none and any other value as some -/
abbrev PointOptionEntryTarget : Type _ := Σ z : PointOptionEntryBase, let _ := z.2; Option {a : z.1 // a ≠ default}
noncomputable abbrev PointOptionEntryEquiv : PointOptionEntrySource ≃ PointOptionEntryTarget := Equiv.sigmaCongrRight fun z => by classical exact (let _ := z.2; (Equiv.sigmaEquivOptionOfInhabited z.1).2)
noncomputable abbrev PointOptionEntryForward (x : PointOptionEntrySource) : PointOptionEntryTarget := PointOptionEntryEquiv x
noncomputable abbrev PointOptionEntryBackward (x : PointOptionEntryTarget) : PointOptionEntrySource := PointOptionEntryEquiv.symm x
/-- a function of two arguments and a pair of inputs -/
abbrev ProductEvaluation : Type _ := Σ A B C : Type, (A → B → C) × A × B
/-- the value of a function at a pair of arguments -/
abbrev PairEvaluationValue : Type _ := Σ C : Type, C
/-- a function of dependent arguments and an input pair -/
abbrev DependentEvaluation : Type _ := Σ A : Type, Σ B : A → Type, Σ C : Type, ((a : A) → B a → C) × PSigma B
noncomputable abbrev SigmaProductElim (x : ProductEvaluation) : PairEvaluationValue := by
  rcases x with ⟨A, B, C, f, p⟩
  exact ⟨C, Sigma.uncurry (γ := fun _ _ => C) f p.toSigma⟩
noncomputable abbrev DirectProductElim (x : ProductEvaluation) : PairEvaluationValue := by
  rcases x with ⟨A, B, C, f, p⟩
  exact ⟨C, f p.1 p.2⟩
noncomputable abbrev SortPairElim (x : DependentEvaluation) : PairEvaluationValue := by
  rcases x with ⟨A, B, C, f, p⟩
  exact ⟨C, PSigma.elim f p⟩
noncomputable abbrev DirectSortElim (x : DependentEvaluation) : PairEvaluationValue := by
  rcases x with ⟨A, B, C, f, p⟩
  exact ⟨C, f p.1 p.2⟩
/-- a dependent function with replacement values on a finite set -/
abbrev FiniteUpdateEntry : Type _ := Σ I : Type, Σ B : I → Type, Σ s : Finset I, ((i : I) → B i) × ((i : ↥s) → B i.val)
/-- a dependent function on a finite subset -/
abbrev FiniteUpdateTable : Type _ := Σ I : Type, Σ B : I → Type, Σ s : Finset I, (i : ↥s) → B i.val
noncomputable abbrev UpdateRestriction (x : FiniteUpdateEntry) : FiniteUpdateTable := by
  classical
  rcases x with ⟨I, B, s, f, y⟩
  exact ⟨I, B, s, s.restrict (Function.updateFinset f s y)⟩
noncomputable abbrev UpdateValues (x : FiniteUpdateEntry) : FiniteUpdateTable := by
  classical
  rcases x with ⟨I, B, s, f, y⟩
  exact ⟨I, B, s, y⟩
/-- a family of finite valued operations and two inputs in distinct fibers -/
abbrev SeparatedFiberEntry : Type _ := Σ I : Type, Σ B : I → Type, Σ _ : (⦃i : I⦄ → B i → B i → Finset (B i)), Σ a b : Sigma B, PLift (a.1 ≠ b.1)
noncomputable abbrev SeparatedLiftEmpty (x : SeparatedFiberEntry) : Prop := by
  classical
  rcases x with ⟨I, B, f, a, b, h⟩
  exact Finset.sigmaLift (γ := B) f a b = ∅
/-- a field with an admissible family of absolute values and a nonzero element -/
abbrev ProductFormulaInput : Type _ := Σ K : Type, Σ _ : Field K, Σ _ : Height.AdmissibleAbsValues K, {x : K // x ≠ 0}
noncomputable abbrev AdmissiblePlaceProduct (y : ProductFormulaInput) : ℝ := by
  rcases y with ⟨K, f, h, x, hx⟩
  exact (h.archAbsVal.map (fun v => v x)).prod * ∏ᶠ v : ↥h.nonarchAbsVal, v.val x
noncomputable abbrev AdmissibleMultiplicity (y : ProductFormulaInput) : ℝ := by
  rcases y with ⟨K, f, h, x, hx⟩
  exact Nat.cast h.archAbsVal.card
noncomputable abbrev AdmissibleTotalWeight (y : ProductFormulaInput) : ℝ := by
  rcases y with ⟨K, f, h, x, hx⟩
  exact Nat.cast (Height.totalWeight K)
/-- a prime together with an integer in the corresponding p-adic ring -/
abbrev PadicReconstructionInput : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), let _ := h.down; PadicInt p
/-- a residue with its modulus -/
abbrev PadicResidueValue : Type _ := Σ p : ℕ, ZMod p
/-- a p-adic integer with its prime and a natural precision -/
abbrev PadicDigitInput : Type _ := Σ p : ℕ, Σ h : PLift (Fact p.Prime), let _ := h.down; PadicInt p × ℕ
noncomputable abbrev PadicFirstReduction (y : PadicReconstructionInput) : PadicResidueValue := by
  rcases y with ⟨p, ⟨h⟩, x⟩
  exact ⟨p, PadicInt.toZMod x⟩
noncomputable abbrev PadicResidueReduction (y : PadicReconstructionInput) : PadicResidueValue := by
  rcases y with ⟨p, ⟨h⟩, x⟩
  exact ⟨p, PadicInt.residueField (IsLocalRing.residue (PadicInt p) x)⟩
noncomputable abbrev PadicReassembly (y : PadicReconstructionInput) : PadicReconstructionInput := by
  rcases y with ⟨p, ⟨h⟩, x⟩
  exact ⟨p, ⟨h⟩, PadicInt.lift PadicInt.zmod_cast_comp_toZModPow x⟩
noncomputable abbrev PadicResidueRepresentative (y : PadicDigitInput) : ℝ := by
  rcases y with ⟨p, ⟨h⟩, x, n⟩
  exact Int.cast (PadicInt.nthHom PadicInt.toZModPow x n)
noncomputable abbrev PadicResidueLeast (y : PadicDigitInput) : ℝ := by
  rcases y with ⟨p, ⟨h⟩, x, n⟩
  exact Int.cast (((PadicInt.toZModPow n x).val : ℤ))
/-- a rational integer and a specified prime -/
abbrev RationalPrimeInput : Type _ := {p : ℕ // p.Prime} × ℤ
/-- a field element and a real infinite place of its field -/
abbrev RealPlaceInput : Type _ := Σ K : Type, Σ _ : Field K, Σ w : NumberField.InfinitePlace K, PLift w.IsReal × K
noncomputable abbrev RationalPadicValue (x : RationalPrimeInput) : ℝ := by
  rcases x with ⟨⟨p, hp⟩, n⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact Rat.AbsoluteValue.padic p (n : ℚ)
noncomputable abbrev RationalRealValue (x : RationalPrimeInput) : ℝ := by
  rcases x with ⟨⟨p, hp⟩, n⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact Rat.AbsoluteValue.real (n : ℚ)
noncomputable abbrev RationalIntAbs (x : RationalPrimeInput) : ℝ := by
  rcases x with ⟨⟨p, hp⟩, n⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact |((n : ℚ) : ℝ)|
noncomputable abbrev ChosenPlaceNorm (x : RealPlaceInput) : ℝ := by
  rcases x with ⟨K, f, w, ⟨h⟩, a⟩
  exact ‖NumberField.InfinitePlace.embedding_of_isReal h a‖
noncomputable abbrev ChosenPlaceValue (x : RealPlaceInput) : ℝ := by
  rcases x with ⟨K, f, w, ⟨h⟩, a⟩
  exact w a
abbrev CharacterDoubleDualBase : Type 1 := Σ M R : Type, Σ _ : CommMonoid M, Σ _ : CommRing R, Σ _ : PLift (Finite M), PLift (HasEnoughRootsOfUnity R (Monoid.exponent (Units M)))

/-- a character of the character group of a finite commutative monoid over a ring with enough roots of unity -/
abbrev CharacterDoubleDualSource : Type _ := Σ z : CharacterDoubleDualBase, let _ := z.2.2.1; let _ := z.2.2.2.1; MulChar (MulChar z.1 z.2.1) z.2.1
/-- a unit of the same monoid with the given coefficient ring -/
abbrev CharacterDoubleDualTarget : Type _ := Σ z : CharacterDoubleDualBase, let _ := z.2.2.1; let _ := z.2.2.2.1; Units z.1
noncomputable abbrev CharacterDoubleDualEquiv : CharacterDoubleDualSource ≃ CharacterDoubleDualTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.1; let _ := z.2.2.2.1; let _ := z.2.2.2.2.1.down; let _ := z.2.2.2.2.2.down; (MulChar.mulCharEquiv z.1 z.2.1).toEquiv
noncomputable abbrev CharacterDoubleDualForward (x : CharacterDoubleDualSource) : CharacterDoubleDualTarget := CharacterDoubleDualEquiv x
noncomputable abbrev CharacterDoubleDualBackward (x : CharacterDoubleDualTarget) : CharacterDoubleDualSource := CharacterDoubleDualEquiv.symm x
abbrev AnnihilatorPairBase : Type 1 := Σ M R : Type, Σ _ : CommMonoid M, Σ _ : CommRing R, Σ _ : PLift (Finite M), PLift (HasEnoughRootsOfUnity R (Monoid.exponent (Units M)))

/-- a subgroup of the units with a coefficient ring having enough roots of unity -/
abbrev AnnihilatorPairSource : Type _ := Σ z : AnnihilatorPairBase, let _ := z.2.2.1; let _ := z.2.2.2.1; Subgroup (Units z.1)
/-- a subgroup of multiplicative characters, ordered by reverse inclusion -/
abbrev AnnihilatorPairTarget : Type _ := Σ z : AnnihilatorPairBase, let _ := z.2.2.1; let _ := z.2.2.2.1; OrderDual (Subgroup (MulChar z.1 z.2.1))
noncomputable abbrev AnnihilatorPairEquiv : AnnihilatorPairSource ≃ AnnihilatorPairTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.1; let _ := z.2.2.2.1; let _ := z.2.2.2.2.1.down; let _ := z.2.2.2.2.2.down; (MulChar.subgroupOrderIsoSubgroupMulChar z.1 z.2.1).toEquiv
noncomputable abbrev AnnihilatorPairForward (x : AnnihilatorPairSource) : AnnihilatorPairTarget := AnnihilatorPairEquiv x
noncomputable abbrev AnnihilatorPairBackward (x : AnnihilatorPairTarget) : AnnihilatorPairSource := AnnihilatorPairEquiv.symm x
/-- a positive conductor, a cyclotomic extension with irreducible cyclotomic polynomial and a chosen primitive root -/
abbrev CyclotomicRootChoice : Type _ := Σ n : ℕ, Σ z : PLift (NeZero n), let _ := z.down; Σ K L : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Σ _ : PLift (IsCyclotomicExtension {n} K L), Σ _ : PLift (Irreducible (Polynomial.cyclotomic n K)), {u : L // IsPrimitiveRoot u n}
/-- a root in its field -/
abbrev CyclotomicRootValue : Type _ := Σ L : Type, L
noncomputable abbrev CyclotomicChosenRoot (x : CyclotomicRootChoice) : CyclotomicRootValue := by
  rcases x with ⟨n, ⟨z⟩, K, L, k, l, a, ⟨e⟩, ⟨h⟩, u, hu⟩
  exact ⟨L, u⟩
noncomputable abbrev CyclotomicMappedRoot (x : CyclotomicRootChoice) : CyclotomicRootValue := by
  rcases x with ⟨n, ⟨z⟩, K, L, k, l, a, ⟨e⟩, ⟨h⟩, u, hu⟩
  exact ⟨L, IsCyclotomicExtension.fromZetaAut hu h (IsCyclotomicExtension.zeta n K L)⟩
noncomputable abbrev CyclotomicEmbeddedRoot (x : CyclotomicRootChoice) : CyclotomicRootValue := by
  rcases x with ⟨n, ⟨z⟩, K, L, k, l, a, ⟨e⟩, ⟨h⟩, u, hu⟩
  exact ⟨L, (hu.embeddingsEquivPrimitiveRoots L h (AlgHom.id K L)).val⟩
/-- two cyclotomic extensions for the same set of orders and an element of the first -/
abbrev FirstCyclotomicModel : Type _ := Σ S : Set ℕ, Σ K L M : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Field M, Σ _ : Algebra K L, Σ _ : Algebra K M, PLift (IsCyclotomicExtension S K L) × PLift (IsCyclotomicExtension S K M) × L
/-- two cyclotomic extensions for the same set of orders and an element of the second -/
abbrev SecondCyclotomicModel : Type _ := Σ S : Set ℕ, Σ K L M : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Field M, Σ _ : Algebra K L, Σ _ : Algebra K M, PLift (IsCyclotomicExtension S K L) × PLift (IsCyclotomicExtension S K M) × M
noncomputable abbrev CyclotomicModelForward (x : FirstCyclotomicModel) : SecondCyclotomicModel := by
  rcases x with ⟨S, K, L, M, k, l, m, a, b, ⟨e⟩, ⟨f⟩, u⟩
  exact ⟨S, K, L, M, k, l, m, a, b, ⟨e⟩, ⟨f⟩, (IsCyclotomicExtension.algEquiv S K L M) u⟩
noncomputable abbrev CyclotomicModelBackward (x : SecondCyclotomicModel) : FirstCyclotomicModel := by
  rcases x with ⟨S, K, L, M, k, l, m, a, b, ⟨e⟩, ⟨f⟩, u⟩
  exact ⟨S, K, L, M, k, l, m, a, b, ⟨e⟩, ⟨f⟩, (IsCyclotomicExtension.algEquiv S K L M).symm u⟩
abbrev MultisetMultiplicityBase : Type 1 := Type

/-- a multiset with its ground type -/
abbrev MultisetMultiplicitySource : Type _ := Σ z : MultisetMultiplicityBase, Multiset z
/-- a finitely supported family of natural multiplicities -/
abbrev MultisetMultiplicityTarget : Type _ := Σ z : MultisetMultiplicityBase, DFinsupp (fun _ : z => ℕ)
noncomputable abbrev MultisetMultiplicityEquiv : MultisetMultiplicitySource ≃ MultisetMultiplicityTarget := Equiv.sigmaCongrRight fun _ => by classical exact Multiset.equivDFinsupp.toEquiv
noncomputable abbrev MultisetMultiplicityForward (x : MultisetMultiplicitySource) : MultisetMultiplicityTarget := MultisetMultiplicityEquiv x
noncomputable abbrev MultisetMultiplicityBackward (x : MultisetMultiplicityTarget) : MultisetMultiplicitySource := MultisetMultiplicityEquiv.symm x
abbrev SizeMarkedSetBase : Type 1 := Type

/-- a finite set with its cardinality as index -/
abbrev SizeMarkedSetSource : Type _ := Σ z : SizeMarkedSetBase, Σ n : ℕ, Set.powersetCard z n
/-- a finite subset of a given type -/
abbrev SizeMarkedSetTarget : Type _ := Σ z : SizeMarkedSetBase, Finset z
noncomputable abbrev SizeMarkedSetEquiv : SizeMarkedSetSource ≃ SizeMarkedSetTarget := Equiv.sigmaCongrRight fun _ => Set.powersetCard.prodEquiv
noncomputable abbrev SizeMarkedSetForward (x : SizeMarkedSetSource) : SizeMarkedSetTarget := SizeMarkedSetEquiv x
noncomputable abbrev SizeMarkedSetBackward (x : SizeMarkedSetTarget) : SizeMarkedSetSource := SizeMarkedSetEquiv.symm x
abbrev CyclicGeneratorBase : Type 1 := Σ A : Type, AddCommGroup A

/-- an element of an additive commutative group -/
abbrev CyclicGeneratorSource : Type _ := Σ z : CyclicGeneratorBase, z.1
/-- an additive map out of the integers with its target group -/
abbrev CyclicGeneratorTarget : Type _ := Σ z : CyclicGeneratorBase, let _ := z.2; ℤ →+ z.1
noncomputable abbrev CyclicGeneratorEquiv : CyclicGeneratorSource ≃ CyclicGeneratorTarget := Equiv.sigmaCongrRight fun z => let _ := z.2; (zmultiplesAddHom z.1).toEquiv
noncomputable abbrev CyclicGeneratorForward (x : CyclicGeneratorSource) : CyclicGeneratorTarget := CyclicGeneratorEquiv x
noncomputable abbrev CyclicGeneratorBackward (x : CyclicGeneratorTarget) : CyclicGeneratorSource := CyclicGeneratorEquiv.symm x
abbrev GeneralCyclicGeneratorBase : Type 1 := Σ A : Type, AddGroup A

/-- an element of an arbitrary additive group -/
abbrev GeneralCyclicGeneratorSource : Type _ := Σ z : GeneralCyclicGeneratorBase, z.1
/-- an additive map from the integers to that group -/
abbrev GeneralCyclicGeneratorTarget : Type _ := Σ z : GeneralCyclicGeneratorBase, let _ := z.2; ℤ →+ z.1
noncomputable abbrev GeneralCyclicGeneratorEquiv : GeneralCyclicGeneratorSource ≃ GeneralCyclicGeneratorTarget := Equiv.sigmaCongrRight fun z => let _ := z.2; zmultiplesHom z.1
noncomputable abbrev GeneralCyclicGeneratorForward (x : GeneralCyclicGeneratorSource) : GeneralCyclicGeneratorTarget := GeneralCyclicGeneratorEquiv x
noncomputable abbrev GeneralCyclicGeneratorBackward (x : GeneralCyclicGeneratorTarget) : GeneralCyclicGeneratorSource := GeneralCyclicGeneratorEquiv.symm x
/-- two specified vertices of a simple graph -/
abbrev SimpleAdjacencyTest : Type _ := Σ V : Type, SimpleGraph V × V × V
/-- one vertex in each part of a complete bipartite digraph -/
abbrev BipartiteAdjacencyTest : Type _ := Σ V W : Type, V × W
noncomputable abbrev GraphOriginalAdjacent (x : SimpleAdjacencyTest) : Prop := by
  rcases x with ⟨V, G, u, v⟩
  exact G.Adj u v
noncomputable abbrev GraphEdgeAdjacent (x : SimpleAdjacencyTest) : Prop := by
  rcases x with ⟨V, G, u, v⟩
  exact (Graph.ofSimpleGraph G).Adj u v
noncomputable abbrev GraphReturnAdjacent (x : SimpleAdjacencyTest) : Prop := by
  rcases x with ⟨V, G, u, v⟩
  exact (Graph.ofSimpleGraph G).toSimpleGraph.Adj ⟨u, Set.mem_univ _⟩ ⟨v, Set.mem_univ _⟩
noncomputable abbrev GraphForwardAdjacent (x : BipartiteAdjacencyTest) : Prop := by
  rcases x with ⟨V, W, u, v⟩
  exact (Digraph.completeBipartiteGraph V W).Adj (.inl u) (.inr v)
noncomputable abbrev GraphBackwardAdjacent (x : BipartiteAdjacencyTest) : Prop := by
  rcases x with ⟨V, W, u, v⟩
  exact (Digraph.completeBipartiteGraph V W).Adj (.inr v) (.inl u)
/-- a strictly positive natural number -/
abbrev FactorizationArgument : Type _ := PNat
/-- a finitely supported family of natural exponents supported on primes -/
abbrev PrimeExponentTable : Type _ := {f : Finsupp ℕ ℕ // ∀ p ∈ f.support, Nat.Prime p}
noncomputable abbrev PrimeExponentForward (x : FactorizationArgument) : PrimeExponentTable := Nat.factorizationEquiv x
noncomputable abbrev PrimeExponentBackward (x : PrimeExponentTable) : FactorizationArgument := Nat.factorizationEquiv.symm x
/-- a labeled binary tree and two successive changes of label type -/
abbrev TreeRelabelingInput : Type _ := Σ A B C : Type, (A → B) × (B → C) × BinaryTree A
/-- a binary tree with labels in the target type -/
abbrev TreeRelabelingResult : Type _ := Σ C : Type, BinaryTree C
noncomputable abbrev TreeCompositeChange (x : TreeRelabelingInput) : TreeRelabelingResult := by
  rcases x with ⟨A, B, C, f, g, t⟩
  exact ⟨C, t.map (g ∘ f)⟩
noncomputable abbrev TreeSuccessiveChange (x : TreeRelabelingInput) : TreeRelabelingResult := by
  rcases x with ⟨A, B, C, f, g, t⟩
  exact ⟨C, (t.map f).map g⟩
abbrev LawfulFunctorTransportBase : Type 1 := Σ F : (Type → Type), Σ _ : Functor F, PLift (LawfulFunctor F) × (Σ A B : Type, A ≃ B)

/-- a value in a lawful functor with equivalences on the argument types -/
abbrev LawfulFunctorTransportSource : Type _ := Σ z : LawfulFunctorTransportBase, z.1 z.2.2.2.1
/-- the transported value of the functor -/
abbrev LawfulFunctorTransportTarget : Type _ := Σ z : LawfulFunctorTransportBase, z.1 z.2.2.2.2.1
noncomputable abbrev LawfulFunctorTransportEquiv : LawfulFunctorTransportSource ≃ LawfulFunctorTransportTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1; let _ := z.2.2.1.down; Functor.mapEquiv z.1 z.2.2.2.2.2
noncomputable abbrev LawfulFunctorTransportForward (x : LawfulFunctorTransportSource) : LawfulFunctorTransportTarget := LawfulFunctorTransportEquiv x
noncomputable abbrev LawfulFunctorTransportBackward (x : LawfulFunctorTransportTarget) : LawfulFunctorTransportSource := LawfulFunctorTransportEquiv.symm x
abbrev LawfulBifunctorTransportBase : Type 1 := Σ F : (Type → Type → Type), Σ _ : Bifunctor F, PLift (LawfulBifunctor F) × (Σ A B : Type, Σ C D : Type, (A ≃ B) × (C ≃ D))

/-- a value in a lawful bifunctor with equivalences on the argument types -/
abbrev LawfulBifunctorTransportSource : Type _ := Σ z : LawfulBifunctorTransportBase, z.1 z.2.2.2.1 z.2.2.2.2.2.1
/-- the transported value of the bifunctor -/
abbrev LawfulBifunctorTransportTarget : Type _ := Σ z : LawfulBifunctorTransportBase, z.1 z.2.2.2.2.1 z.2.2.2.2.2.2.1
noncomputable abbrev LawfulBifunctorTransportEquiv : LawfulBifunctorTransportSource ≃ LawfulBifunctorTransportTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1; let _ := z.2.2.1.down; Bifunctor.mapEquiv z.1 z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2
noncomputable abbrev LawfulBifunctorTransportForward (x : LawfulBifunctorTransportSource) : LawfulBifunctorTransportTarget := LawfulBifunctorTransportEquiv x
noncomputable abbrev LawfulBifunctorTransportBackward (x : LawfulBifunctorTransportTarget) : LawfulBifunctorTransportSource := LawfulBifunctorTransportEquiv.symm x
/-- an embedding of indices, compatible embeddings of fibers and a dependent pair -/
abbrev SigmaEmbeddingInput : Type _ := Σ A B : Type, Σ X : A → Type, Σ Y : B → Type, Σ e : A ↪ B, ((a : A) → X a ↪ Y (e a)) × Sigma X
/-- a pair in the target family -/
abbrev SigmaEmbeddingOutput : Type _ := Σ B : Type, Σ Y : B → Type, Sigma Y
noncomputable abbrev SigmaEmbeddedPair (x : SigmaEmbeddingInput) : SigmaEmbeddingOutput := by
  rcases x with ⟨A, B, X, Y, e, g, p⟩
  exact ⟨B, Y, Function.Embedding.sigmaMap (β := X) (β' := Y) e g p⟩
noncomputable abbrev SigmaCoordinatePair (x : SigmaEmbeddingInput) : SigmaEmbeddingOutput := by
  rcases x with ⟨A, B, X, Y, e, g, p⟩
  exact ⟨B, Y, ⟨e p.1, g p.1 p.2⟩⟩
/-- a dependent pair with encodings for the indices and fibers -/
abbrev EncodableSigmaPair : Type _ := Σ A : Type, Σ X : A → Type, Σ _ : Encodable A, Σ _ : ((a : A) → Encodable (X a)), Sigma X
noncomputable abbrev SigmaPairCode (x : EncodableSigmaPair) : ℝ := by
  rcases x with ⟨A, X, a, b, p⟩
  exact Nat.cast (Encodable.encodeSigma p)
noncomputable abbrev SigmaPairedCode (x : EncodableSigmaPair) : ℝ := by
  rcases x with ⟨A, X, a, b, p⟩
  exact Nat.cast (Nat.pair (Encodable.encode p.1) (Encodable.encode p.2))
abbrev NestedSetoidBase : Type 1 := Σ A : Type, Σ r s : Setoid A, PLift (r ≤ s)

/-- a coarse equivalence class together with a finer class inside it -/
abbrev NestedSetoidSource : Type _ := Σ z : NestedSetoidBase, Σ q : Quotient z.2.2.1, Quotient (z.2.1.comap (Subtype.val : Quotient.mk z.2.2.1 ⁻¹' {q} → z.1))
/-- a class of the finer equivalence relation -/
abbrev NestedSetoidTarget : Type _ := Σ z : NestedSetoidBase, Quotient z.2.1
noncomputable abbrev NestedSetoidEquiv : NestedSetoidSource ≃ NestedSetoidTarget := Equiv.sigmaCongrRight fun z => Setoid.sigmaQuotientEquivOfLe z.2.2.2.down
noncomputable abbrev NestedSetoidForward (x : NestedSetoidSource) : NestedSetoidTarget := NestedSetoidEquiv x
noncomputable abbrev NestedSetoidBackward (x : NestedSetoidTarget) : NestedSetoidSource := NestedSetoidEquiv.symm x
/-- a finite set of indices and finite choices of values for a family of pointed types -/
abbrev FiniteSectionChoices : Type _ := Σ I : Type, Σ B : I → Type, Σ _ : ((i : I) → Zero (B i)), Finset I × ((i : I) → Finset (B i))
/-- a natural base and a finite vector of natural coefficients, starting with the constant term -/
abbrev PlaceValueChoices : Type _ := Σ n : ℕ, ℕ × (Fin n → ℕ)
/-- a pair of incidence algebra elements and two points of the product order -/
abbrev IncidenceProductEntry : Type _ := Σ A B R : Type, Σ _ : Preorder A, Σ _ : Preorder B, Σ _ : Ring R, IncidenceAlgebra R A × IncidenceAlgebra R B × (A × B) × (A × B)
/-- a value in the coefficient ring -/
abbrev IncidenceProductValue : Type _ := Σ R : Type, R
noncomputable abbrev AllowedSections (x : FiniteSectionChoices) : ℝ := by
  classical
  rcases x with ⟨I, B, b, s, t⟩
  exact Nat.cast ((Finset.dfinsupp (α := B) s t).card)
noncomputable abbrev AllowedProduct (x : FiniteSectionChoices) : ℝ := by
  classical
  rcases x with ⟨I, B, b, s, t⟩
  exact Nat.cast (∏ i ∈ s, (t i).card)
noncomputable abbrev VectorPlaceValue (x : PlaceValueChoices) : ℝ := by
  rcases x with ⟨n, d, f⟩
  exact Nat.cast (Behrend.map d f)
noncomputable abbrev VectorPlaceSum (x : PlaceValueChoices) : ℝ := by
  rcases x with ⟨n, d, f⟩
  exact Nat.cast (∑ i, f i * d ^ (i : ℕ))
noncomputable abbrev IncidenceProdValue (q : IncidenceProductEntry) : IncidenceProductValue := by
  rcases q with ⟨A, B, R, a, b, r, f, g, x, y⟩
  exact ⟨R, f.prod g x y⟩
noncomputable abbrev IncidenceEntryProd (q : IncidenceProductEntry) : IncidenceProductValue := by
  rcases q with ⟨A, B, R, a, b, r, f, g, x, y⟩
  exact ⟨R, f x.1 y.1 * g x.2 y.2⟩
/-- permutations of a subset and its complement with a marked element of the subset -/
abbrev PartitionPermutation : Type _ := Σ A : Type, Σ p : A → Prop, Equiv.Perm (Subtype p) × Equiv.Perm {x // ¬ p x} × Subtype p
/-- an element of the original set -/
abbrev PartitionImage : Type _ := Σ A : Type, A
noncomputable abbrev JoinedPermutation (y : PartitionPermutation) : PartitionImage := by
  classical
  rcases y with ⟨A, p, e, f, x⟩
  exact ⟨A, e.subtypeCongr f x.val⟩
noncomputable abbrev RestrictedPermutation (y : PartitionPermutation) : PartitionImage := by
  classical
  rcases y with ⟨A, p, e, f, x⟩
  exact ⟨A, (e x).val⟩
abbrev UniquePairFiberBase : Type 1 := Σ A : Type, Σ B : A → Type, Σ _ : ((a : A) → B a → Type), Σ p : Sigma B → Prop, Σ _ : Unique (Subtype p), Σ i : Sigma B, PLift (p i)

/-- a dependent triple whose first pair satisfies a uniquely realized predicate -/
abbrev UniquePairFiberSource : Type _ := Σ z : UniquePairFiberBase, {s : (Σ a : z.1, Σ b : z.2.1 a, z.2.2.1 a b) // z.2.2.2.1 ⟨s.1, s.2.1⟩}
/-- an element of the fiber at that unique pair -/
abbrev UniquePairFiberTarget : Type _ := Σ z : UniquePairFiberBase, z.2.2.1 z.2.2.2.2.2.1.1 z.2.2.2.2.2.1.2
noncomputable abbrev UniquePairFiberEquiv : UniquePairFiberSource ≃ UniquePairFiberTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.2.1; Equiv.sigmaSigmaSubtype (γ := z.2.2.1) z.2.2.2.1 (a := z.2.2.2.2.2.1.1) (b := z.2.2.2.2.2.1.2) z.2.2.2.2.2.2.down
noncomputable abbrev UniquePairFiberForward (x : UniquePairFiberSource) : UniquePairFiberTarget := UniquePairFiberEquiv x
noncomputable abbrev UniquePairFiberBackward (x : UniquePairFiberTarget) : UniquePairFiberSource := UniquePairFiberEquiv.symm x
/-- a filter on time, a family of maps into a topological space and a set of starting points -/
abbrev FilteredOrbitInput : Type _ := Σ T A B : Type, Σ _ : TopologicalSpace B, Filter T × (T → A → B) × Set A
/-- a subset of the topological target of an orbit family -/
abbrev OrbitTargetSubset : Type _ := Σ B : Type, Σ _ : TopologicalSpace B, Set B
noncomputable abbrev OrbitOmegaLimit (x : FilteredOrbitInput) : OrbitTargetSubset := by
  rcases x with ⟨T, A, B, b, f, g, s⟩
  exact ⟨B, b, omegaLimit f g s⟩
noncomputable abbrev OrbitTailIntersection (x : FilteredOrbitInput) : OrbitTargetSubset := by
  rcases x with ⟨T, A, B, b, f, g, s⟩
  exact ⟨B, b, ⋂ u ∈ f, closure (Set.image2 g u s)⟩
noncomputable abbrev ClosedOrbitTarget (x : OrbitTargetSubset) : Prop := by
  rcases x with ⟨B, b, s⟩
  exact IsClosed s
/-- a number field equation and a complex argument where the defining L-series is summable -/
abbrev ConvergentCurveSeriesInput : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; Σ W : WeierstrassCurve K, {s : ℂ // LSeriesSummable ((↑) ∘ W.LFunction) s}
/-- a complex value of a convergent series -/
abbrev CurveSeriesValue : Type _ := ℂ
noncomputable abbrev EvaluatedCurveSeries (x : ConvergentCurveSeriesInput) : CurveSeriesValue := by
  rcases x with ⟨K, f, ⟨n⟩, W, s, h⟩
  exact W.LSeries s
noncomputable abbrev CoefficientCurveSeries (x : ConvergentCurveSeriesInput) : CurveSeriesValue := by
  rcases x with ⟨K, f, ⟨n⟩, W, s, h⟩
  exact LSeries ((↑) ∘ W.LFunction) s
noncomputable abbrev CurveSeriesConverges (x : ConvergentCurveSeriesInput) : Prop := by
  rcases x with ⟨K, f, ⟨n⟩, W, s, h⟩
  exact LSeriesHasSum ((↑) ∘ W.LFunction) s (W.LSeries s)
/-- two decomposition fields for the same ideal and action with an element of the first -/
abbrev DecompositionSourcePoint : Type _ := Σ K L B D E : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Σ _ : CommRing B, Σ P : Ideal B, Σ _ : Field D, Σ _ : Algebra D L, Σ _ : Field E, Σ _ : Algebra E L, Σ _ : MulSemiringAction (L ≃ₐ[K] L) B, PLift (IsDecompositionField K L P D) × PLift (IsDecompositionField K L P E) × D
/-- two decomposition fields for the same ideal and action with an element of the second -/
abbrev DecompositionTargetPoint : Type _ := Σ K L B D E : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Σ _ : CommRing B, Σ P : Ideal B, Σ _ : Field D, Σ _ : Algebra D L, Σ _ : Field E, Σ _ : Algebra E L, Σ _ : MulSemiringAction (L ≃ₐ[K] L) B, PLift (IsDecompositionField K L P D) × PLift (IsDecompositionField K L P E) × E
noncomputable abbrev ForwardDecompositionField (x : DecompositionSourcePoint) : DecompositionTargetPoint := by
  rcases x with ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, z⟩
  exact ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, (IsDecompositionField.ringEquiv K L P D E) z⟩
noncomputable abbrev BackwardDecompositionField (x : DecompositionTargetPoint) : DecompositionSourcePoint := by
  rcases x with ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, z⟩
  exact ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, (IsDecompositionField.ringEquiv K L P D E).symm z⟩
/-- two inertia fields for the same ideal and action with an element of the first -/
abbrev InertiaSourcePoint : Type _ := Σ K L B D E : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Σ _ : CommRing B, Σ P : Ideal B, Σ _ : Field D, Σ _ : Algebra D L, Σ _ : Field E, Σ _ : Algebra E L, Σ _ : MulSemiringAction (L ≃ₐ[K] L) B, PLift (IsInertiaField K L P D) × PLift (IsInertiaField K L P E) × D
/-- two inertia fields for the same ideal and action with an element of the second -/
abbrev InertiaTargetPoint : Type _ := Σ K L B D E : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, Σ _ : CommRing B, Σ P : Ideal B, Σ _ : Field D, Σ _ : Algebra D L, Σ _ : Field E, Σ _ : Algebra E L, Σ _ : MulSemiringAction (L ≃ₐ[K] L) B, PLift (IsInertiaField K L P D) × PLift (IsInertiaField K L P E) × E
noncomputable abbrev ForwardInertiaField (x : InertiaSourcePoint) : InertiaTargetPoint := by
  rcases x with ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, z⟩
  exact ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, (IsInertiaField.ringEquiv K L P D E) z⟩
noncomputable abbrev BackwardInertiaField (x : InertiaTargetPoint) : InertiaSourcePoint := by
  rcases x with ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, z⟩
  exact ⟨K, L, B, D, E, k, l, a, b, P, d, u, e, v, t, ⟨i⟩, ⟨j⟩, (IsInertiaField.ringEquiv K L P D E).symm z⟩
/-- a scheme morphism, a family of global sections on its source and a coordinate index -/
abbrev VectorSchemePoint : Type _ := Σ I : Type, Σ X S : LZSchemeOf, AlgebraicGeometry.Scheme.Hom X S × (I → ↥(X.presheaf.obj (.op ⊤))) × I
/-- a global section with its scheme -/
abbrev AffineGlobalValue : Type _ := Σ X : LZSchemeOf, ↥(X.presheaf.obj (.op ⊤))
/-- a base scheme, a function between coordinate types and a chosen target coordinate -/
abbrev AffineReindexInput : Type _ := Σ I J : Type, LZSchemeOf × (J → I) × J
noncomputable abbrev AffineVectorPullback (y : VectorSchemePoint) : AffineGlobalValue := by
  rcases y with ⟨I, X, S, f, v, i⟩
  exact ⟨X, (AlgebraicGeometry.AffineSpace.homOfVector f v).appTop (AlgebraicGeometry.AffineSpace.coord S i)⟩
noncomputable abbrev AffineVectorSelected (y : VectorSchemePoint) : AffineGlobalValue := by
  rcases y with ⟨I, X, S, f, v, i⟩
  exact ⟨X, v i⟩
noncomputable abbrev AffineReindexedPullback (y : AffineReindexInput) : AffineGlobalValue := by
  rcases y with ⟨I, J, S, f, j⟩
  exact ⟨AlgebraicGeometry.AffineSpace I S, (AlgebraicGeometry.AffineSpace.reindex f S).appTop (AlgebraicGeometry.AffineSpace.coord S j)⟩
noncomputable abbrev AffineReindexedCoordinate (y : AffineReindexInput) : AffineGlobalValue := by
  rcases y with ⟨I, J, S, f, j⟩
  exact ⟨AlgebraicGeometry.AffineSpace I S, AlgebraicGeometry.AffineSpace.coord S (f j)⟩
/-- a partial scheme map with a dense open subset of its domain -/
abbrev PartialSchemeRestriction : Type _ := Σ X Y : LZSchemeOf, Σ f : X.PartialMap Y, Σ U : X.Opens, PLift (Dense (U : Set X) ∧ U ≤ f.domain)
/-- a partial scheme isomorphism with a dense open subset of its source -/
abbrev PartialIsoRestriction : Type _ := Σ X Y : LZSchemeOf, Σ f : X.PartialIso Y, Σ U : X.Opens, PLift (Dense (U : Set X) ∧ U ≤ f.source)
/-- an open subset together with its ambient scheme -/
abbrev PartialDomainValue : Type _ := Σ X : LZSchemeOf, X.Opens
noncomputable abbrev RestrictedSchemeDomain (x : PartialSchemeRestriction) : PartialDomainValue := by
  rcases x with ⟨X, Y, f, U, ⟨h, s⟩⟩
  exact ⟨X, (f.restrict U h s).domain⟩
noncomputable abbrev SpecifiedSchemeDomain (x : PartialSchemeRestriction) : PartialDomainValue := by
  rcases x with ⟨X, Y, f, U, ⟨h, s⟩⟩
  exact ⟨X, U⟩
noncomputable abbrev RestrictedIsoDomain (x : PartialIsoRestriction) : PartialDomainValue := by
  rcases x with ⟨X, Y, f, U, ⟨h, s⟩⟩
  exact ⟨X, (f.restrictSource U h s).source⟩
noncomputable abbrev RestrictedInverseDomain (x : PartialIsoRestriction) : PartialDomainValue := by
  rcases x with ⟨X, Y, f, U, ⟨h, s⟩⟩
  exact ⟨X, (f.symm.restrictTarget U h s).target⟩
noncomputable abbrev SpecifiedIsoDomain (x : PartialIsoRestriction) : PartialDomainValue := by
  rcases x with ⟨X, Y, f, U, ⟨h, s⟩⟩
  exact ⟨X, U⟩
/-- a commutative ring and a module over it -/
abbrev SpecModuleInput : Type _ := Σ R : CommRingCat.{0}, ModuleCat.{0} R
/-- a morphism of modules over the same commutative ring -/
abbrev SpecUnitValue : Type _ := Σ R : CommRingCat.{0}, Σ M N : ModuleCat.{0} R, ModuleCat.Hom M N
noncomputable abbrev ModuleUnitComponent (x : SpecModuleInput) : SpecUnitValue := by
  rcases x with ⟨R, M⟩
  exact ⟨R, M, AlgebraicGeometry.moduleSpecΓFunctor.obj ((AlgebraicGeometry.tilde.functor R).obj M), (AlgebraicGeometry.tilde.adjunction (R := R)).unit.app M⟩
noncomputable abbrev ModuleUnitNatural (x : SpecModuleInput) : SpecUnitValue := by
  rcases x with ⟨R, M⟩
  exact ⟨R, M, AlgebraicGeometry.moduleSpecΓFunctor.obj ((AlgebraicGeometry.tilde.functor R).obj M), (AlgebraicGeometry.tilde.toTildeΓNatIso (R := R)).hom.app M⟩
noncomputable abbrev ModuleUnitTop (x : SpecModuleInput) : SpecUnitValue := by
  rcases x with ⟨R, M⟩
  exact ⟨R, M, AlgebraicGeometry.moduleSpecΓFunctor.obj ((AlgebraicGeometry.tilde.functor R).obj M), (AlgebraicGeometry.tilde.isoTop M).hom⟩
noncomputable abbrev ModuleUnitOpen (x : SpecModuleInput) : SpecUnitValue := by
  rcases x with ⟨R, M⟩
  exact ⟨R, M, AlgebraicGeometry.moduleSpecΓFunctor.obj ((AlgebraicGeometry.tilde.functor R).obj M), (AlgebraicGeometry.tilde.toOpen M ⊤)⟩
/-- a sheaf of modules on the spectrum of a ring -/
abbrev SpecSheafInput : Type _ := Σ R : CommRingCat.{0}, (AlgebraicGeometry.Spec R).Modules
/-- a comparison of sheaves of modules on the given spectrum -/
abbrev SpecSheafComparison : Type _ := Σ R : CommRingCat.{0}, Σ M N : (AlgebraicGeometry.Spec R).Modules, Quiver.Hom M N
noncomputable abbrev SheafCounitComponent (x : SpecSheafInput) : SpecSheafComparison := by
  rcases x with ⟨R, M⟩
  exact ⟨R, _, M, (AlgebraicGeometry.tilde.adjunction (R := R)).counit.app M⟩
noncomputable abbrev SheafFromGlobals (x : SpecSheafInput) : SpecSheafComparison := by
  rcases x with ⟨R, M⟩
  exact ⟨R, _, M, AlgebraicGeometry.Scheme.Modules.fromTildeΓ M⟩
/-- a module over a commutative ring and a prime of the ring -/
abbrev SpecStalkInput : Type _ := Σ R : CommRingCat.{0}, ModuleCat.{0} R × PrimeSpectrum R
/-- a module map over the given ring -/
abbrev SpecStalkArrow : Type _ := Σ R : CommRingCat.{0}, Σ M N : ModuleCat.{0} R, ModuleCat.Hom M N
noncomputable abbrev ModuleStalkArrow (x : SpecStalkInput) : SpecStalkArrow := by
  rcases x with ⟨R, M, p⟩
  exact ⟨R, _, _, AlgebraicGeometry.tilde.toStalk M p⟩
noncomputable abbrev StructureStalkArrow (x : SpecStalkInput) : SpecStalkArrow := by
  rcases x with ⟨R, M, p⟩
  exact ⟨R, _, _, ModuleCat.ofHom (AlgebraicGeometry.StructureSheaf.toStalkₗ R M p)⟩
/-- a module over a commutative ring and an open of its spectrum -/
abbrev SpecOpenInput : Type _ := Σ R : CommRingCat.{0}, ModuleCat.{0} R × (AlgebraicGeometry.Spec R).Opens
noncomputable abbrev SpecOpenArrow (x : SpecOpenInput) : SpecStalkArrow := by
  rcases x with ⟨R, M, U⟩
  exact ⟨R, _, _, AlgebraicGeometry.tilde.toOpen M U⟩
noncomputable abbrev StructureOpenArrow (x : SpecOpenInput) : SpecStalkArrow := by
  rcases x with ⟨R, M, U⟩
  exact ⟨R, _, _, CategoryTheory.CategoryStruct.comp (ModuleCat.ofHom (AlgebraicGeometry.StructureSheaf.toOpenₗ R M U)) (((AlgebraicGeometry.tilde.modulesSpecToSheafIso M).app (.op U)).inv)⟩
/-- a morphism from the pullback of a sheaf of modules to another sheaf -/
abbrev SheafPullbackArrow : Type _ := Σ X Y : LZSchemeOf, Σ f : AlgebraicGeometry.Scheme.Hom X Y, Σ M : Y.Modules, Σ N : X.Modules, Quiver.Hom ((AlgebraicGeometry.Scheme.Modules.pullback f).obj M) N
/-- a morphism from a sheaf of modules to the pushforward of another -/
abbrev SheafPushforwardArrow : Type _ := Σ X Y : LZSchemeOf, Σ f : AlgebraicGeometry.Scheme.Hom X Y, Σ M : Y.Modules, Σ N : X.Modules, Quiver.Hom M ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj N)
noncomputable abbrev ModuleArrowTranspose (x : SheafPullbackArrow) : SheafPushforwardArrow := by
  rcases x with ⟨X, Y, f, M, N, g⟩
  exact ⟨X, Y, f, M, N, ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N) g⟩
noncomputable abbrev ModuleArrowUntranspose (x : SheafPushforwardArrow) : SheafPullbackArrow := by
  rcases x with ⟨X, Y, f, M, N, g⟩
  exact ⟨X, Y, f, M, N, ((AlgebraicGeometry.Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv M N).symm g⟩
/-- two composable morphisms of sheaves of modules and a section on an open subset -/
abbrev ModuleSectionChain : Type _ := Σ X : LZSchemeOf, Σ U : X.Opens, Σ M N P : X.Modules, Quiver.Hom M N × Quiver.Hom N P × ↥(M.presheaf.obj (.op U))
/-- a section of a sheaf of modules over an open subset -/
abbrev ModuleSectionValue : Type _ := Σ X : LZSchemeOf, Σ U : X.Opens, Σ M : X.Modules, ↥(M.presheaf.obj (.op U))
noncomputable abbrev ModuleCompositeValue (y : ModuleSectionChain) : ModuleSectionValue := by
  rcases y with ⟨X, U, M, N, P, f, g, x⟩
  exact ⟨X, U, P, (AlgebraicGeometry.Scheme.Modules.Hom.app (CategoryTheory.CategoryStruct.comp f g) U) x⟩
noncomputable abbrev ModuleStagedValue (y : ModuleSectionChain) : ModuleSectionValue := by
  rcases y with ⟨X, U, M, N, P, f, g, x⟩
  exact ⟨X, U, P, (AlgebraicGeometry.Scheme.Modules.Hom.app g U) ((AlgebraicGeometry.Scheme.Modules.Hom.app f U) x)⟩
/-- a CM extension of number fields with a chosen element of its totally real base -/
abbrev CMBaseEntry : Type _ := Σ F K : Type, Σ _ : Field F, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; Σ _ : Algebra F K, PLift (NumberField.IsTotallyReal F) × PLift (NumberField.IsTotallyComplex K) × PLift (Algebra.IsQuadraticExtension F K) × F
/-- a CM extension of number fields with an element of the maximal real subfield -/
abbrev CMRealSubfieldEntry : Type _ := Σ F K : Type, Σ _ : Field F, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; Σ _ : Algebra F K, PLift (NumberField.IsTotallyReal F) × PLift (NumberField.IsTotallyComplex K) × PLift (Algebra.IsQuadraticExtension F K) × ↥(NumberField.maximalRealSubfield K)
noncomputable abbrev CMBaseForward (x : CMBaseEntry) : CMRealSubfieldEntry := by
  rcases x with ⟨F, K, f, k, ⟨n⟩, a, ⟨r⟩, ⟨c⟩, ⟨q⟩, y⟩
  exact ⟨F, K, f, k, ⟨n⟩, a, ⟨r⟩, ⟨c⟩, ⟨q⟩, (NumberField.CMExtension.equivMaximalRealSubfield F K) y⟩
noncomputable abbrev CMBaseInverse (x : CMRealSubfieldEntry) : CMBaseEntry := by
  rcases x with ⟨F, K, f, k, ⟨n⟩, a, ⟨r⟩, ⟨c⟩, ⟨q⟩, y⟩
  exact ⟨F, K, f, k, ⟨n⟩, a, ⟨r⟩, ⟨c⟩, ⟨q⟩, (NumberField.CMExtension.equivMaximalRealSubfield F K).symm y⟩
abbrev IntegerClosureModelBase : Type 1 := Σ R : Type, Σ _ : CommRing R, Σ _ : Algebra R ℚ, PLift (IsIntegralClosure R ℤ ℚ)

/-- an element of an integral closure of the integers in the rationals -/
abbrev IntegerClosureModelSource : Type _ := Σ z : IntegerClosureModelBase, z.1
/-- an integer with its choice of integral closure model -/
abbrev IntegerClosureModelTarget : Type _ := Σ _ : IntegerClosureModelBase, ℤ
noncomputable abbrev IntegerClosureModelEquiv : IntegerClosureModelSource ≃ IntegerClosureModelTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1; let _ := z.2.2.1; let _ := z.2.2.2.down; (Rat.IsIntegralClosure.intEquiv z.1).toEquiv
noncomputable abbrev IntegerClosureModelForward (x : IntegerClosureModelSource) : IntegerClosureModelTarget := IntegerClosureModelEquiv x
noncomputable abbrev IntegerClosureModelBackward (x : IntegerClosureModelTarget) : IntegerClosureModelSource := IntegerClosureModelEquiv.symm x
/-- a module map and an open of the base spectrum -/
abbrev SheafNaturalitySquare : Type _ := Σ R : CommRingCat.{0}, Σ M N : ModuleCat.{0} R, ModuleCat.Hom M N × (AlgebraicGeometry.Spec R).Opens
/-- a module map to sections on an open -/
abbrev AffineSectionArrow : Type _ := Σ R : CommRingCat.{0}, Σ M N : ModuleCat.{0} R, ModuleCat.Hom M N
noncomputable abbrev ModuleSectionsFirst (x : SheafNaturalitySquare) : AffineSectionArrow := by
  rcases x with ⟨R, M, N, f, U⟩
  exact ⟨R, M, (AlgebraicGeometry.modulesSpecToSheaf.obj (AlgebraicGeometry.tilde N)).presheaf.obj (.op U), CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.tilde.toOpen M U) ((AlgebraicGeometry.modulesSpecToSheaf.map (AlgebraicGeometry.tilde.map f)).1.app (.op U))⟩
noncomputable abbrev ModuleMapFirst (x : SheafNaturalitySquare) : AffineSectionArrow := by
  rcases x with ⟨R, M, N, f, U⟩
  exact ⟨R, M, (AlgebraicGeometry.modulesSpecToSheaf.obj (AlgebraicGeometry.tilde N)).presheaf.obj (.op U), CategoryTheory.CategoryStruct.comp f (AlgebraicGeometry.tilde.toOpen N U)⟩
/-- a nonzero period, periodic coefficients, an argument with real part greater than one and a complex scalar -/
abbrev PeriodicSeriesInput : Type _ := Σ N : ℕ, Σ z : PLift (NeZero N), let _ := z.down; (ZMod N → ℂ) × {s : ℂ // 1 < s.re} × ℂ
/-- a complex value in the half plane of convergence -/
abbrev PeriodicSeriesValue : Type _ := ℂ
noncomputable abbrev PeriodicLValue (x : PeriodicSeriesInput) : PeriodicSeriesValue := by
  rcases x with ⟨N, ⟨z⟩, f, ⟨s, h⟩, a⟩
  exact ZMod.LFunction f s
noncomputable abbrev PeriodicSeriesSum (x : PeriodicSeriesInput) : PeriodicSeriesValue := by
  rcases x with ⟨N, ⟨z⟩, f, ⟨s, h⟩, a⟩
  exact LSeries (fun n => f n) s
noncomputable abbrev PeriodicCompletedScale (x : PeriodicSeriesInput) : PeriodicSeriesValue := by
  rcases x with ⟨N, ⟨z⟩, f, ⟨s, h⟩, a⟩
  exact a * ZMod.completedLFunction f s
noncomputable abbrev PeriodicScaleCompleted (x : PeriodicSeriesInput) : PeriodicSeriesValue := by
  rcases x with ⟨N, ⟨z⟩, f, ⟨s, h⟩, a⟩
  exact ZMod.completedLFunction (fun j => a * f j) s
/-- a type of complex functions on the upper half plane with a subgroup and integral weight -/
abbrev FormFamilyInput : Type _ := Σ F : Type, Σ _ : FunLike F UpperHalfPlane ℂ, JBMatrixGroupOf × ℤ
noncomputable abbrev FormFamilySlash (x : FormFamilyInput) : Prop := by
  rcases x with ⟨F, i, G, k⟩
  exact SlashInvariantFormClass F G k
noncomputable abbrev FormFamilyModular (x : FormFamilyInput) : Prop := by
  rcases x with ⟨F, i, G, k⟩
  exact ModularFormClass F G k
noncomputable abbrev FormFamilyCusp (x : FormFamilyInput) : Prop := by
  rcases x with ⟨F, i, G, k⟩
  exact CuspFormClass F G k
/-- a form for a determinant one group with a positive strict period -/
abbrev ExpansionFormInput : Type _ := Σ G : JBMatrixGroupOf, Σ k : ℤ, Σ h : ℝ, PLift G.HasDetOne × PLift (0 < h) × PLift (h ∈ G.strictPeriods) × ModularForm G k
/-- a formal power series over the complex numbers -/
abbrev ExpansionFormOutput : Type _ := PowerSeries ℂ
noncomputable abbrev GradedRingExpansion (x : ExpansionFormInput) : ExpansionFormOutput := by
  classical
  rcases x with ⟨G, k, h, ⟨d⟩, ⟨hp⟩, ⟨hg⟩, f⟩
  exact ModularForm.qExpansionRingHom h hp hg (DirectSum.of _ k f)
noncomputable abbrev GradedAlgebraExpansion (x : ExpansionFormInput) : ExpansionFormOutput := by
  classical
  rcases x with ⟨G, k, h, ⟨d⟩, ⟨hp⟩, ⟨hg⟩, f⟩
  exact ModularForm.qExpansionAlgHom h hp hg (DirectSum.of _ k f)
noncomputable abbrev OrdinaryFormExpansion (x : ExpansionFormInput) : ExpansionFormOutput := by
  classical
  rcases x with ⟨G, k, h, ⟨d⟩, ⟨hp⟩, ⟨hg⟩, f⟩
  exact UpperHalfPlane.qExpansion h f
/-- a finite separable extension of a rational function field over a finite field -/
abbrev SeparableFunctionFieldEntry : Type _ := Σ k K : Type, Σ _ : Field k, Σ _ : Fintype k, Σ _ : Field K, Σ _ : Algebra (Polynomial k) K, Σ _ : Algebra (RatFunc k) K, PLift (IsScalarTower (Polynomial k) (RatFunc k) K) × PLift (FunctionField k K) × PLift (Algebra.IsSeparable (RatFunc k) K)
noncomputable abbrev FunctionFieldPrincipal (x : SeparableFunctionFieldEntry) : Prop := by
  rcases x with ⟨k, K, a, b, c, d, e, ⟨u⟩, ⟨v⟩, ⟨w⟩⟩
  exact IsPrincipalIdealRing (FunctionField.ringOfIntegers k K)
noncomputable abbrev FunctionFieldClassOne (x : SeparableFunctionFieldEntry) : Prop := by
  rcases x with ⟨k, K, a, b, c, d, e, ⟨u⟩, ⟨v⟩, ⟨w⟩⟩
  exact FunctionField.classNumber k K = 1
/-- a partial natural valued function on tuples of natural numbers -/
abbrev PartialNaturalOperation : Type _ := Σ I : Type, PFun (I → ℕ) ℕ
/-- a set of tuples of natural numbers -/
abbrev NaturalTupleDomain : Type _ := Σ I : Type, Set (I → ℕ)
noncomputable abbrev NaturalOperationDomain (x : PartialNaturalOperation) : NaturalTupleDomain := ⟨x.1, x.2.Dom⟩
noncomputable abbrev PartialNaturalDiophantine (x : PartialNaturalOperation) : Prop := Dioph.DiophPFun x.2
noncomputable abbrev TupleSetDiophantine (x : NaturalTupleDomain) : Prop := Dioph x.2
/-- an algebraic integer in a number field and a prime of reduction -/
abbrev ReducedMinimalInput : Type _ := Σ K : Type, Σ _ : Field K, Σ n : PLift (NumberField K), let _ := n.down; NumberField.RingOfIntegers K × {p : ℕ // p.Prime}
/-- a finite set of residue polynomials with its modulus -/
abbrev ReducedFactorSet : Type _ := Σ p : ℕ, Finset (Polynomial (ZMod p))
noncomputable abbrev ReducedMonicFactors (y : ReducedMinimalInput) : ReducedFactorSet := by
  rcases y with ⟨K, f, ⟨n⟩, x, ⟨p, hp⟩⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p, RingOfIntegers.monicFactorsMod x p⟩
noncomputable abbrev ReducedNormalizedFactors (y : ReducedMinimalInput) : ReducedFactorSet := by
  rcases y with ⟨K, f, ⟨n⟩, x, ⟨p, hp⟩⟩
  let _ : Fact p.Prime := ⟨hp⟩
  exact ⟨p, (UniqueFactorizationMonoid.normalizedFactors (Polynomial.map (Int.castRingHom (ZMod p)) (minpoly ℤ x))).toFinset⟩
/-- a character of a finite commutative monoid with cyclic unit group -/
abbrev CyclicCharacterEntry : Type _ := Σ M R : Type, Σ _ : CommMonoid M, Σ _ : Fintype M, Σ _ : DecidableEq M, Σ _ : CommMonoidWithZero R, PLift (IsCyclic (Units M)) × MulChar M R
/-- a root of unity of order dividing the number of units, with its source monoid -/
abbrev CyclicRootEntry : Type _ := Σ M R : Type, Σ _ : CommMonoid M, Σ _ : Fintype M, Σ _ : DecidableEq M, Σ _ : CommMonoidWithZero R, PLift (IsCyclic (Units M)) × ↥(rootsOfUnity (Fintype.card (Units M)) R)
noncomputable abbrev CharacterRootForward (x : CyclicCharacterEntry) : CyclicRootEntry := by
  rcases x with ⟨M, R, m, f, d, r, ⟨h⟩, a⟩
  exact ⟨M, R, m, f, d, r, ⟨h⟩, (MulChar.equiv_rootsOfUnity M R) a⟩
noncomputable abbrev CharacterRootBackward (x : CyclicRootEntry) : CyclicCharacterEntry := by
  rcases x with ⟨M, R, m, f, d, r, ⟨h⟩, a⟩
  exact ⟨M, R, m, f, d, r, ⟨h⟩, (MulChar.equiv_rootsOfUnity M R).symm a⟩
/-- a positive order, an automorphism of an integral domain and a root of unity of that order -/
abbrev RootActionEntry : Type _ := Σ L : Type, Σ _ : CommRing L, Σ _ : PLift (IsDomain L), Σ n : ℕ, PLift (NeZero n) × (L ≃+* L) × ↥(rootsOfUnity n L)
/-- an element of the same integral domain -/
abbrev RootActionResult : Type _ := Σ L : Type, L
noncomputable abbrev DirectRootAction (x : RootActionEntry) : RootActionResult := by
  rcases x with ⟨L, l, ⟨d⟩, n, ⟨z⟩, g, t, h⟩
  exact ⟨L, g t⟩
noncomputable abbrev CharacterRootAction (x : RootActionEntry) : RootActionResult := by
  rcases x with ⟨L, l, ⟨d⟩, n, ⟨z⟩, g, t, h⟩
  exact ⟨L, (t ^ (modularCyclotomicCharacter' L n g).val.val : Units L).val⟩
/-- a row of two integers -/
abbrev IntegralRowVector : Type _ := Fin 2 → ℤ
/-- an integral row together with its nonnegative greatest common divisor -/
abbrev GcdClassifiedRow : Type _ := Σ r : ℕ, EisensteinSeries.gammaSet 1 r 0
noncomputable abbrev RowGcdClassify (x : IntegralRowVector) : GcdClassifiedRow := EisensteinSeries.gammaSetDivGcdSigmaEquiv x
noncomputable abbrev RowGcdForget (x : GcdClassifiedRow) : IntegralRowVector := EisensteinSeries.gammaSetDivGcdSigmaEquiv.symm x
/-- an integral special linear subgroup of degree two and an invertible real matrix -/
abbrev IntegralConjugation : Type _ := Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ) × Matrix.GeneralLinearGroup (Fin 2) ℝ
/-- a subgroup of the integral special linear group of degree two -/
abbrev IntegralModularSubgroup : Type _ := Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℤ)
noncomputable abbrev ConjugatedIntegralGroup (x : IntegralConjugation) : IntegralModularSubgroup := CongruenceSubgroup.conjGL x.1 x.2
noncomputable abbrev ContainsIdentityMatrix (x : IntegralModularSubgroup) : Prop := 1 ∈ x
/-- a domain algebra with a finite basis over a Euclidean domain and an integer valued absolute value -/
abbrev ClassGroupBoundInput : Type _ := Σ R S I : Type, Σ _ : EuclideanDomain R, Σ _ : CommRing S, Σ _ : Algebra R S, Σ _ : Fintype I, PLift (IsDomain S) × AbsoluteValue R ℤ × Module.Basis I R S
noncomputable abbrev ClassGroupBasisBound (x : ClassGroupBoundInput) : ℝ := by
  classical
  rcases x with ⟨R, S, I, r, s, a, i, ⟨d⟩, v, b⟩
  exact Int.cast (ClassGroup.normBound v b)
/-- a field extension and an embedding of the base into the complex numbers -/
abbrev EmbeddingPartitionInput : Type _ := Σ K L : Type, Σ _ : Field K, Σ _ : Field L, Σ _ : Algebra K L, K →+* ℂ
/-- two families of complex embeddings of the same field -/
abbrev ExtensionFamilyPair : Type _ := Σ L : Type, Σ _ : Field L, Set (L →+* ℂ) × Set (L →+* ℂ)
noncomputable abbrev EmbeddingSplit (x : EmbeddingPartitionInput) : ExtensionFamilyPair := by
  rcases x with ⟨K, L, k, l, a, f⟩
  exact ⟨L, l, NumberField.ComplexEmbedding.unmixedEmbeddingsOver L f, NumberField.ComplexEmbedding.mixedEmbeddingsOver L f⟩
noncomputable abbrev EmbeddingDisjoint (x : ExtensionFamilyPair) : Prop := Disjoint x.2.2.1 x.2.2.2
/-- a finite family of nonzero homogeneous polynomials of one degree over a field with admissible absolute values and a nonzero vector with nonzero image -/
abbrev PolynomialHeightInput : Type _ := Σ K I J : Type, Σ _ : Field K, Σ _ : Height.AdmissibleAbsValues K, Σ _ : Fintype I, Σ _ : Fintype J, Σ n : ℕ, Σ p : J → MvPolynomial I K, Σ x : I → K, PLift ((∀ j, (p j).IsHomogeneous n) ∧ (∀ j, p j ≠ 0) ∧ x ≠ 0 ∧ (fun j => (p j).eval x) ≠ 0)
noncomputable abbrev PolynomialEvaluatedHeight (y : PolynomialHeightInput) : ℝ := by
  rcases y with ⟨K, I, J, k, h, i, j, n, p, x, t⟩
  exact Height.mulHeight (fun j => (p j).eval x)
noncomputable abbrev PolynomialHeightEstimate (y : PolynomialHeightInput) : ℝ := by
  rcases y with ⟨K, I, J, k, h, i, j, n, p, x, t⟩
  exact max (Height.mulHeightBound p) 1 * Height.mulHeight x ^ n
/-- a local section on a scheme and a point of its open domain -/
abbrev LocalSectionPoint : Type _ := Σ X : LZSchemeOf, Σ U : X.Opens, ↥U × ↥(X.presheaf.obj (.op U))
/-- an element of the residue field at the specified point -/
abbrev ResidueAtPoint : Type _ := Σ X : LZSchemeOf, Σ x : X, ↥(X.residueField x)
noncomputable abbrev SchemeSectionEvaluation (y : LocalSectionPoint) : ResidueAtPoint := by
  rcases y with ⟨X, U, ⟨x, h⟩, f⟩
  exact ⟨X, x, X.evaluation U x h f⟩
noncomputable abbrev SchemeGermResidue (y : LocalSectionPoint) : ResidueAtPoint := by
  rcases y with ⟨X, U, ⟨x, h⟩, f⟩
  exact ⟨X, x, X.residue x (X.presheaf.germ U x h f)⟩
/-- a ring element and a prime not containing it -/
abbrev DenominatorPoint : Type _ := Σ R : CommRingCat.{0}, Σ r : R, ↥(PrimeSpectrum.basicOpen r)
/-- a ring map and opens whose inverse image inclusion permits restriction -/
abbrev AffineChangeOpen : Type _ := Σ R S : CommRingCat.{0}, Σ f : R →+* S, Σ U : TopologicalSpace.Opens (PrimeSpectrum R), Σ V : TopologicalSpace.Opens (PrimeSpectrum S), PLift (V.1 ⊆ PrimeSpectrum.comap f ⁻¹' U.1)
noncomputable abbrev UnitAtPrime (x : DenominatorPoint) : Prop := by
  rcases x with ⟨R, r, p, h⟩
  exact IsUnit (AlgebraicGeometry.StructureSheaf.toStalk R p r)
noncomputable abbrev DenominatorRatio (x : DenominatorPoint) : Prop := by
  rcases x with ⟨R, r, p, h⟩
  exact AlgebraicGeometry.StructureSheaf.const r r (PrimeSpectrum.basicOpen r) le_rfl = 1
noncomputable abbrev SectionComapUnital (x : AffineChangeOpen) : Prop := by
  rcases x with ⟨R, S, f, U, V, ⟨h⟩⟩
  exact AlgebraicGeometry.StructureSheaf.comap f U V h 1 = 1
abbrev RelativeAffineBase : Type 1 := Σ R : CommRingCat.{0}, CategoryTheory.Over (AlgebraicGeometry.Spec R) × Opposite (CommAlgCat.{0} R)

/-- a reversed algebra map into the global sections of a scheme over an affine base -/
abbrev RelativeAffineSource : Type _ := Σ z : RelativeAffineBase, Quiver.Hom ((AlgebraicGeometry.algΓ z.1).obj z.2.1) z.2.2
/-- a scheme map to the relative spectrum over the given base -/
abbrev RelativeAffineTarget : Type _ := Σ z : RelativeAffineBase, Quiver.Hom z.2.1 ((AlgebraicGeometry.algSpec z.1).obj z.2.2)
noncomputable abbrev RelativeAffineEquiv : RelativeAffineSource ≃ RelativeAffineTarget := Equiv.sigmaCongrRight fun z => (AlgebraicGeometry.algΓAlgSpecAdjunction z.1).homEquiv z.2.1 z.2.2
noncomputable abbrev RelativeAffineForward (x : RelativeAffineSource) : RelativeAffineTarget := RelativeAffineEquiv x
noncomputable abbrev RelativeAffineBackward (x : RelativeAffineTarget) : RelativeAffineSource := RelativeAffineEquiv.symm x
abbrev algMapTransferBase : Type 1 := Σ R : CommRingCat.{0}, Opposite (CommAlgCat.{0} R) × Opposite (CommAlgCat.{0} R)

/-- an arrow in the opposite category of commutative algebras -/
abbrev algMapTransferSource : Type _ := Σ z : algMapTransferBase, Quiver.Hom z.2.1 z.2.2
/-- an arrow of affine schemes over the base -/
abbrev algMapTransferTarget : Type _ := Σ z : algMapTransferBase, Quiver.Hom ((AlgebraicGeometry.algSpec z.1).obj z.2.1) ((AlgebraicGeometry.algSpec z.1).obj z.2.2)
noncomputable abbrev algMapTransferEquiv : algMapTransferSource ≃ algMapTransferTarget := Equiv.sigmaCongrRight fun z => (AlgebraicGeometry.algSpec.fullyFaithful (R := z.1)).homEquiv
noncomputable abbrev algMapTransferForward (x : algMapTransferSource) : algMapTransferTarget := algMapTransferEquiv x
noncomputable abbrev algMapTransferBackward (x : algMapTransferTarget) : algMapTransferSource := algMapTransferEquiv.symm x
abbrev bialgMapTransferBase : Type 1 := Σ R : CommRingCat.{0}, Opposite (CommBialgCat.{0} R) × Opposite (CommBialgCat.{0} R)

/-- an arrow in the opposite category of commutative bialgebras -/
abbrev bialgMapTransferSource : Type _ := Σ z : bialgMapTransferBase, Quiver.Hom z.2.1 z.2.2
/-- an arrow of affine monoid schemes over the base -/
abbrev bialgMapTransferTarget : Type _ := Σ z : bialgMapTransferBase, Quiver.Hom ((AlgebraicGeometry.bialgSpec z.1).obj z.2.1) ((AlgebraicGeometry.bialgSpec z.1).obj z.2.2)
noncomputable abbrev bialgMapTransferEquiv : bialgMapTransferSource ≃ bialgMapTransferTarget := Equiv.sigmaCongrRight fun z => (AlgebraicGeometry.bialgSpec.fullyFaithful (R := z.1)).homEquiv
noncomputable abbrev bialgMapTransferForward (x : bialgMapTransferSource) : bialgMapTransferTarget := bialgMapTransferEquiv x
noncomputable abbrev bialgMapTransferBackward (x : bialgMapTransferTarget) : bialgMapTransferSource := bialgMapTransferEquiv.symm x
abbrev hopfMapTransferBase : Type 1 := Σ R : CommRingCat.{0}, Opposite (CommHopfAlgCat.{0} R) × Opposite (CommHopfAlgCat.{0} R)

/-- an arrow in the opposite category of commutative Hopf algebras -/
abbrev hopfMapTransferSource : Type _ := Σ z : hopfMapTransferBase, Quiver.Hom z.2.1 z.2.2
/-- an arrow of affine group schemes over the base -/
abbrev hopfMapTransferTarget : Type _ := Σ z : hopfMapTransferBase, Quiver.Hom ((AlgebraicGeometry.hopfSpec z.1).obj z.2.1) ((AlgebraicGeometry.hopfSpec z.1).obj z.2.2)
noncomputable abbrev hopfMapTransferEquiv : hopfMapTransferSource ≃ hopfMapTransferTarget := Equiv.sigmaCongrRight fun z => (AlgebraicGeometry.hopfSpec.fullyFaithful (R := z.1)).homEquiv
noncomputable abbrev hopfMapTransferForward (x : hopfMapTransferSource) : hopfMapTransferTarget := hopfMapTransferEquiv x
noncomputable abbrev hopfMapTransferBackward (x : hopfMapTransferTarget) : hopfMapTransferSource := hopfMapTransferEquiv.symm x
abbrev CompactlyGeneratedCounitBase : Type 2 := CompactlyGenerated.{0, 1}

/-- a point in the space reconstructed from its condensed set -/
abbrev CompactlyGeneratedCounitSource : Type _ := Σ z : CompactlyGeneratedCounitBase, ↥(CondensedSet.condensedSetToCompactlyGenerated.obj (CondensedSet.compactlyGeneratedToCondensedSet.obj z))
/-- a point of a compactly generated space -/
abbrev CompactlyGeneratedCounitTarget : Type _ := Σ z : CompactlyGeneratedCounitBase, ↥z
noncomputable abbrev CompactlyGeneratedCounitEquiv : CompactlyGeneratedCounitSource ≃ CompactlyGeneratedCounitTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (CondensedSet.compactlyGeneratedAdjunctionCounitIso z)).toEquiv
noncomputable abbrev CompactlyGeneratedCounitForward (x : CompactlyGeneratedCounitSource) : CompactlyGeneratedCounitTarget := CompactlyGeneratedCounitEquiv x
noncomputable abbrev CompactlyGeneratedCounitBackward (x : CompactlyGeneratedCounitTarget) : CompactlyGeneratedCounitSource := CompactlyGeneratedCounitEquiv.symm x
abbrev CompactlyGeneratedTransposeBase : Type 2 := CondensedSet.{0} × CompactlyGenerated.{0, 1}

/-- a continuous map out of the compactly generated realization -/
abbrev CompactlyGeneratedTransposeSource : Type _ := Σ z : CompactlyGeneratedTransposeBase, Quiver.Hom (CondensedSet.condensedSetToCompactlyGenerated.obj z.1) z.2
/-- a map into the condensed object of a compactly generated space -/
abbrev CompactlyGeneratedTransposeTarget : Type _ := Σ z : CompactlyGeneratedTransposeBase, Quiver.Hom z.1 (CondensedSet.compactlyGeneratedToCondensedSet.obj z.2)
noncomputable abbrev CompactlyGeneratedTransposeEquiv : CompactlyGeneratedTransposeSource ≃ CompactlyGeneratedTransposeTarget := Equiv.sigmaCongrRight fun z => CondensedSet.compactlyGeneratedAdjunction.homEquiv z.1 z.2
noncomputable abbrev CompactlyGeneratedTransposeForward (x : CompactlyGeneratedTransposeSource) : CompactlyGeneratedTransposeTarget := CompactlyGeneratedTransposeEquiv x
noncomputable abbrev CompactlyGeneratedTransposeBackward (x : CompactlyGeneratedTransposeTarget) : CompactlyGeneratedTransposeSource := CompactlyGeneratedTransposeEquiv.symm x
abbrev SequentialCounitBase : Type 1 := Sequential.{0}

/-- a point in the space reconstructed from its light condensed set -/
abbrev SequentialCounitSource : Type _ := Σ z : SequentialCounitBase, ↥(LightCondSet.lightCondSetToSequential.obj (LightCondSet.sequentialToLightCondSet.obj z))
/-- a point of a sequential space -/
abbrev SequentialCounitTarget : Type _ := Σ z : SequentialCounitBase, ↥z
noncomputable abbrev SequentialCounitEquiv : SequentialCounitSource ≃ SequentialCounitTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (LightCondSet.sequentialAdjunctionCounitIso z)).toEquiv
noncomputable abbrev SequentialCounitForward (x : SequentialCounitSource) : SequentialCounitTarget := SequentialCounitEquiv x
noncomputable abbrev SequentialCounitBackward (x : SequentialCounitTarget) : SequentialCounitSource := SequentialCounitEquiv.symm x
abbrev SequentialTransposeBase : Type 1 := LightCondSet.{0} × Sequential.{0}

/-- a continuous map out of the sequential realization -/
abbrev SequentialTransposeSource : Type _ := Σ z : SequentialTransposeBase, Quiver.Hom (LightCondSet.lightCondSetToSequential.obj z.1) z.2
/-- a map into the condensed object of a sequential space -/
abbrev SequentialTransposeTarget : Type _ := Σ z : SequentialTransposeBase, Quiver.Hom z.1 (LightCondSet.sequentialToLightCondSet.obj z.2)
noncomputable abbrev SequentialTransposeEquiv : SequentialTransposeSource ≃ SequentialTransposeTarget := Equiv.sigmaCongrRight fun z => LightCondSet.sequentialAdjunction.homEquiv z.1 z.2
noncomputable abbrev SequentialTransposeForward (x : SequentialTransposeSource) : SequentialTransposeTarget := SequentialTransposeEquiv x
noncomputable abbrev SequentialTransposeBackward (x : SequentialTransposeTarget) : SequentialTransposeSource := SequentialTransposeEquiv.symm x
abbrev LightCondModHomTransferBase : Type 1 := Σ R : RingCat.{0}, ModuleCat.{0} R × LightCondMod.{0} R

/-- a morphism from the locally constant light condensed module -/
abbrev LightCondModHomTransferSource : Type _ := Σ z : LightCondModHomTransferBase, Quiver.Hom ((LightCondMod.LocallyConstant.functor z.1).obj z.2.1) z.2.2
/-- a linear map to the underlying module -/
abbrev LightCondModHomTransferTarget : Type _ := Σ z : LightCondModHomTransferBase, Quiver.Hom z.2.1 ((LightCondensed.underlying (ModuleCat z.1)).obj z.2.2)
noncomputable abbrev LightCondModHomTransferEquiv : LightCondModHomTransferSource ≃ LightCondModHomTransferTarget := Equiv.sigmaCongrRight fun z => (LightCondMod.LocallyConstant.adjunction z.1).homEquiv z.2.1 z.2.2
noncomputable abbrev LightCondModHomTransferForward (x : LightCondModHomTransferSource) : LightCondModHomTransferTarget := LightCondModHomTransferEquiv x
noncomputable abbrev LightCondModHomTransferBackward (x : LightCondModHomTransferTarget) : LightCondModHomTransferSource := LightCondModHomTransferEquiv.symm x
abbrev LightCondModSectionTransferBase : Type 1 := Σ R : RingCat.{0}, ModuleCat.{0} R × Opposite (LightProfinite.{0})

/-- a locally constant function on the test space with values in a module -/
abbrev LightCondModSectionTransferSource : Type _ := Σ z : LightCondModSectionTransferBase, ↥(((LightCondMod.LocallyConstant.functorToPresheaves z.1).obj z.2.1).obj z.2.2)
/-- a section of its associated discrete light condensed module -/
abbrev LightCondModSectionTransferTarget : Type _ := Σ z : LightCondModSectionTransferBase, ↥(((LightCondensed.discrete (ModuleCat z.1)).obj z.2.1).obj.obj z.2.2)
noncomputable abbrev LightCondModSectionTransferEquiv : LightCondModSectionTransferSource ≃ LightCondModSectionTransferTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso ((((CategoryTheory.sheafToPresheaf _ _).mapIso (LightCondMod.LocallyConstant.functorIsoDiscreteComponents z.1 z.2.1).symm).app z.2.2))).toEquiv
noncomputable abbrev LightCondModSectionTransferForward (x : LightCondModSectionTransferSource) : LightCondModSectionTransferTarget := LightCondModSectionTransferEquiv x
noncomputable abbrev LightCondModSectionTransferBackward (x : LightCondModSectionTransferTarget) : LightCondModSectionTransferSource := LightCondModSectionTransferEquiv.symm x
abbrev CondensedModHomTransferBase : Type 2 := Σ R : RingCat.{1}, ModuleCat.{1} R × CondensedMod.{0} R

/-- a morphism from the locally constant condensed module -/
abbrev CondensedModHomTransferSource : Type _ := Σ z : CondensedModHomTransferBase, Quiver.Hom ((CondensedMod.LocallyConstant.functor z.1).obj z.2.1) z.2.2
/-- a linear map to the underlying module -/
abbrev CondensedModHomTransferTarget : Type _ := Σ z : CondensedModHomTransferBase, Quiver.Hom z.2.1 ((Condensed.underlying (ModuleCat z.1)).obj z.2.2)
noncomputable abbrev CondensedModHomTransferEquiv : CondensedModHomTransferSource ≃ CondensedModHomTransferTarget := Equiv.sigmaCongrRight fun z => (CondensedMod.LocallyConstant.adjunction z.1).homEquiv z.2.1 z.2.2
noncomputable abbrev CondensedModHomTransferForward (x : CondensedModHomTransferSource) : CondensedModHomTransferTarget := CondensedModHomTransferEquiv x
noncomputable abbrev CondensedModHomTransferBackward (x : CondensedModHomTransferTarget) : CondensedModHomTransferSource := CondensedModHomTransferEquiv.symm x
abbrev CondensedModSectionTransferBase : Type 2 := Σ R : RingCat.{1}, ModuleCat.{1} R × Opposite (CompHaus.{0})

/-- a locally constant function on the test space with values in a module -/
abbrev CondensedModSectionTransferSource : Type _ := Σ z : CondensedModSectionTransferBase, ↥(((CondensedMod.LocallyConstant.functorToPresheaves z.1).obj z.2.1).obj z.2.2)
/-- a section of its associated discrete condensed module -/
abbrev CondensedModSectionTransferTarget : Type _ := Σ z : CondensedModSectionTransferBase, ↥(((Condensed.discrete (ModuleCat z.1)).obj z.2.1).obj.obj z.2.2)
noncomputable abbrev CondensedModSectionTransferEquiv : CondensedModSectionTransferSource ≃ CondensedModSectionTransferTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso ((((CategoryTheory.sheafToPresheaf _ _).mapIso (CondensedMod.LocallyConstant.functorIsoDiscreteComponents z.1 z.2.1).symm).app z.2.2))).toEquiv
noncomputable abbrev CondensedModSectionTransferForward (x : CondensedModSectionTransferSource) : CondensedModSectionTransferTarget := CondensedModSectionTransferEquiv x
noncomputable abbrev CondensedModSectionTransferBackward (x : CondensedModSectionTransferTarget) : CondensedModSectionTransferSource := CondensedModSectionTransferEquiv.symm x
abbrev OpenRestrictionSectionsBase : Type 1 := Σ X : AlgebraicGeometry.Scheme.{0}, Opposite X.Opens

/-- a global section of the open subscheme -/
abbrev OpenRestrictionSectionsSource : Type _ := Σ z : OpenRestrictionSectionsBase, ↥(AlgebraicGeometry.Scheme.Γ.obj (Opposite.op ((z.1.restrictFunctor.obj z.2.unop).left)))
/-- a section of the ambient structure sheaf over the given open -/
abbrev OpenRestrictionSectionsTarget : Type _ := Σ z : OpenRestrictionSectionsBase, ↥(z.1.presheaf.obj z.2)
noncomputable abbrev OpenRestrictionSectionsEquiv : OpenRestrictionSectionsSource ≃ OpenRestrictionSectionsTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (z.1.restrictFunctorΓ.app z.2)).toEquiv
noncomputable abbrev OpenRestrictionSectionsForward (x : OpenRestrictionSectionsSource) : OpenRestrictionSectionsTarget := OpenRestrictionSectionsEquiv x
noncomputable abbrev OpenRestrictionSectionsBackward (x : OpenRestrictionSectionsTarget) : OpenRestrictionSectionsSource := OpenRestrictionSectionsEquiv.symm x
abbrev IdealSubschemeArrowBase : Type 1 := Σ X : AlgebraicGeometry.Scheme.{0}, Opposite X.IdealSheafData × Opposite X.IdealSheafData

/-- an inclusion in the opposite order of ideal sheaves -/
abbrev IdealSubschemeArrowSource : Type _ := Σ z : IdealSubschemeArrowBase, Quiver.Hom z.2.1 z.2.2
/-- a map between the corresponding closed subschemes over the common base -/
abbrev IdealSubschemeArrowTarget : Type _ := Σ z : IdealSubschemeArrowBase, Quiver.Hom ((AlgebraicGeometry.Scheme.IdealSheafData.subschemeFunctor z.1).obj z.2.1) ((AlgebraicGeometry.Scheme.IdealSheafData.subschemeFunctor z.1).obj z.2.2)
noncomputable abbrev IdealSubschemeArrowEquiv : IdealSubschemeArrowSource ≃ IdealSubschemeArrowTarget := Equiv.sigmaCongrRight fun z => (CategoryTheory.Functor.FullyFaithful.ofFullyFaithful (AlgebraicGeometry.Scheme.IdealSheafData.subschemeFunctor z.1)).homEquiv
noncomputable abbrev IdealSubschemeArrowForward (x : IdealSubschemeArrowSource) : IdealSubschemeArrowTarget := IdealSubschemeArrowEquiv x
noncomputable abbrev IdealSubschemeArrowBackward (x : IdealSubschemeArrowTarget) : IdealSubschemeArrowSource := IdealSubschemeArrowEquiv.symm x
/-- a morphism of schemes whose target is affine -/
abbrev AffineTestArrow : Type _ := Σ X Y : AlgebraicGeometry.Scheme.{0}, PLift (AlgebraicGeometry.IsAffine Y) × Quiver.Hom X Y
/-- a base scheme and a multiplicative morphism property stable under base change -/
abbrev SiteTestBase : Type _ := Σ P : CategoryTheory.MorphismProperty AlgebraicGeometry.Scheme.{0}, PLift P.IsStableUnderBaseChange × PLift P.IsMultiplicative × AlgebraicGeometry.Scheme.{0}
noncomputable abbrev AffineDiagonalTest (x : AffineTestArrow) : Prop := by
  rcases x with ⟨X, Y, ⟨ha⟩, f⟩
  exact AlgebraicGeometry.AffineTargetMorphismProperty.diagonal (fun X _ _ _ ↦ AlgebraicGeometry.IsAffine X) f
noncomputable abbrev CompactDiagonalTest (x : AffineTestArrow) : Prop := by
  rcases x with ⟨X, Y, ⟨ha⟩, f⟩
  exact AlgebraicGeometry.AffineTargetMorphismProperty.diagonal (fun X _ _ _ ↦ CompactSpace X) f
noncomputable abbrev SourceQuasiSeparated (x : AffineTestArrow) : Prop := by
  rcases x with ⟨X, Y, ⟨ha⟩, f⟩
  exact QuasiSeparatedSpace X
noncomputable abbrev AffineOpenIntersections (x : AffineTestArrow) : Prop := by
  rcases x with ⟨X, Y, ⟨ha⟩, f⟩
  exact ∀ U V : X.Opens, AlgebraicGeometry.IsAffineOpen U → AlgebraicGeometry.IsAffineOpen V → AlgebraicGeometry.IsAffineOpen (U ⊓ V)
noncomputable abbrev OverCoverageAgreement (x : SiteTestBase) : Prop := by
  rcases x with ⟨P, ⟨hb⟩, ⟨hm⟩, S⟩
  exact S.overGrothendieckTopology P = (S.overPretopology P).toGrothendieck
abbrev LightCondensedLanSectionsBase : Type 1 := Type 0 × LightProfinite.{0}

/-- an element of the left Kan extension from finite spaces -/
abbrev LightCondensedLanSectionsSource : Type _ := Σ z : LightCondensedLanSectionsBase, (LightCondensed.lanPresheaf (LightCondensed.locallyConstantPresheaf z.1)).obj (Opposite.op z.2)
/-- a locally constant map from the light profinite space -/
abbrev LightCondensedLanSectionsTarget : Type _ := Σ z : LightCondensedLanSectionsBase, (LightCondensed.locallyConstantPresheaf z.1).obj (Opposite.op z.2)
noncomputable abbrev LightCondensedLanSectionsEquiv : LightCondensedLanSectionsSource ≃ LightCondensedLanSectionsTarget := Equiv.sigmaCongrRight fun z => (LightCondensed.lanPresheafIso (F := (LightCondensed.locallyConstantPresheaf z.1)) (S := z.2) (LightCondensed.isColimitLocallyConstantPresheafDiagram z.1 z.2)).toEquiv
noncomputable abbrev LightCondensedLanSectionsForward (x : LightCondensedLanSectionsSource) : LightCondensedLanSectionsTarget := LightCondensedLanSectionsEquiv x
noncomputable abbrev LightCondensedLanSectionsBackward (x : LightCondensedLanSectionsTarget) : LightCondensedLanSectionsSource := LightCondensedLanSectionsEquiv.symm x
abbrev LightCondensedLanNaturalBase : Type 1 := Type 0 × LightProfinite.{0}

/-- a section of the Kan extension at the test object -/
abbrev LightCondensedLanNaturalSource : Type _ := Σ z : LightCondensedLanNaturalBase, (LightCondensed.lanPresheaf (LightCondensed.locallyConstantPresheaf z.1)).obj (Opposite.op z.2)
/-- a section of the locally constant presheaf -/
abbrev LightCondensedLanNaturalTarget : Type _ := Σ z : LightCondensedLanNaturalBase, (LightCondensed.locallyConstantPresheaf z.1).obj (Opposite.op z.2)
noncomputable abbrev LightCondensedLanNaturalEquiv : LightCondensedLanNaturalSource ≃ LightCondensedLanNaturalTarget := Equiv.sigmaCongrRight fun z => ((LightCondensed.lanPresheafNatIso (F := (LightCondensed.locallyConstantPresheaf z.1)) (LightCondensed.isColimitLocallyConstantPresheafDiagram z.1)).app (Opposite.op z.2)).toEquiv
noncomputable abbrev LightCondensedLanNaturalForward (x : LightCondensedLanNaturalSource) : LightCondensedLanNaturalTarget := LightCondensedLanNaturalEquiv x
noncomputable abbrev LightCondensedLanNaturalBackward (x : LightCondensedLanNaturalTarget) : LightCondensedLanNaturalSource := LightCondensedLanNaturalEquiv.symm x
abbrev CondensedLanSectionsBase : Type 2 := Type 1 × Profinite.{0}

/-- an element of the left Kan extension from finite spaces -/
abbrev CondensedLanSectionsSource : Type _ := Σ z : CondensedLanSectionsBase, (Condensed.lanPresheaf (Condensed.locallyConstantPresheaf z.1)).obj (Opposite.op z.2)
/-- a locally constant map from the profinite space -/
abbrev CondensedLanSectionsTarget : Type _ := Σ z : CondensedLanSectionsBase, (Condensed.locallyConstantPresheaf z.1).obj (Opposite.op z.2)
noncomputable abbrev CondensedLanSectionsEquiv : CondensedLanSectionsSource ≃ CondensedLanSectionsTarget := Equiv.sigmaCongrRight fun z => (Condensed.lanPresheafIso (F := (Condensed.locallyConstantPresheaf z.1)) (S := z.2) (Condensed.isColimitLocallyConstantPresheafDiagram z.1 z.2)).toEquiv
noncomputable abbrev CondensedLanSectionsForward (x : CondensedLanSectionsSource) : CondensedLanSectionsTarget := CondensedLanSectionsEquiv x
noncomputable abbrev CondensedLanSectionsBackward (x : CondensedLanSectionsTarget) : CondensedLanSectionsSource := CondensedLanSectionsEquiv.symm x
abbrev CondensedLanNaturalBase : Type 2 := Type 1 × Profinite.{0}

/-- a section of the Kan extension at the test object -/
abbrev CondensedLanNaturalSource : Type _ := Σ z : CondensedLanNaturalBase, (Condensed.lanPresheaf (Condensed.locallyConstantPresheaf z.1)).obj (Opposite.op z.2)
/-- a section of the locally constant presheaf -/
abbrev CondensedLanNaturalTarget : Type _ := Σ z : CondensedLanNaturalBase, (Condensed.locallyConstantPresheaf z.1).obj (Opposite.op z.2)
noncomputable abbrev CondensedLanNaturalEquiv : CondensedLanNaturalSource ≃ CondensedLanNaturalTarget := Equiv.sigmaCongrRight fun z => ((Condensed.lanPresheafNatIso (F := (Condensed.locallyConstantPresheaf z.1)) (Condensed.isColimitLocallyConstantPresheafDiagram z.1)).app (Opposite.op z.2)).toEquiv
noncomputable abbrev CondensedLanNaturalForward (x : CondensedLanNaturalSource) : CondensedLanNaturalTarget := CondensedLanNaturalEquiv x
noncomputable abbrev CondensedLanNaturalBackward (x : CondensedLanNaturalTarget) : CondensedLanNaturalSource := CondensedLanNaturalEquiv.symm x
abbrev LightCondensedContinuityComparisonBase : Type 1 := Σ F : CategoryTheory.Functor (Opposite LightProfinite.{0}) (Type 0), PLift (CategoryTheory.Limits.PreservesFiniteProducts F) × (∀ S : LightProfinite.{0}, CategoryTheory.Limits.IsColimit (F.mapCocone (CategoryTheory.Limits.coconeRightOpOfCone S.asLimitCone))) × Opposite LightProfinite.{0}

/-- a section of a finite-product preserving presheaf carrying canonical finite presentations to colimits -/
abbrev LightCondensedContinuityComparisonSource : Type _ := Σ z : LightCondensedContinuityComparisonBase, z.1.obj z.2.2.2
/-- a locally constant function into the value of the presheaf at a point -/
abbrev LightCondensedContinuityComparisonTarget : Type _ := Σ z : LightCondensedContinuityComparisonBase, (LightCondensed.locallyConstantPresheaf (z.1.obj (FintypeCat.toLightProfinite.op.obj (Opposite.op (FintypeCat.of PUnit.{1}))))).obj z.2.2.2
noncomputable abbrev LightCondensedContinuityComparisonEquiv : LightCondensedContinuityComparisonSource ≃ LightCondensedContinuityComparisonTarget := Equiv.sigmaCongrRight fun z => by
  let _ := z.2.1.down
  exact ((LightCondensed.isoLocallyConstantOfIsColimit z.1 z.2.2.1).app z.2.2.2).toEquiv
noncomputable abbrev LightCondensedContinuityComparisonForward (x : LightCondensedContinuityComparisonSource) : LightCondensedContinuityComparisonTarget := LightCondensedContinuityComparisonEquiv x
noncomputable abbrev LightCondensedContinuityComparisonBackward (x : LightCondensedContinuityComparisonTarget) : LightCondensedContinuityComparisonSource := LightCondensedContinuityComparisonEquiv.symm x
abbrev CondensedContinuityComparisonBase : Type 2 := Σ F : CategoryTheory.Functor (Opposite Profinite.{0}) (Type 1), PLift (CategoryTheory.Limits.PreservesFiniteProducts F) × (∀ S : Profinite.{0}, CategoryTheory.Limits.IsColimit (F.mapCocone S.asLimitCone.op)) × Opposite Profinite.{0}

/-- a section of a finite-product preserving presheaf carrying canonical finite presentations to colimits -/
abbrev CondensedContinuityComparisonSource : Type _ := Σ z : CondensedContinuityComparisonBase, z.1.obj z.2.2.2
/-- a locally constant function into the value of the presheaf at a point -/
abbrev CondensedContinuityComparisonTarget : Type _ := Σ z : CondensedContinuityComparisonBase, (Condensed.locallyConstantPresheaf (z.1.obj (FintypeCat.toProfinite.op.obj (Opposite.op (FintypeCat.of PUnit.{1}))))).obj z.2.2.2
noncomputable abbrev CondensedContinuityComparisonEquiv : CondensedContinuityComparisonSource ≃ CondensedContinuityComparisonTarget := Equiv.sigmaCongrRight fun z => by
  let _ := z.2.1.down
  exact ((Condensed.isoLocallyConstantOfIsColimit z.1 z.2.2.1).app z.2.2.2).toEquiv
noncomputable abbrev CondensedContinuityComparisonForward (x : CondensedContinuityComparisonSource) : CondensedContinuityComparisonTarget := CondensedContinuityComparisonEquiv x
noncomputable abbrev CondensedContinuityComparisonBackward (x : CondensedContinuityComparisonTarget) : CondensedContinuityComparisonSource := CondensedContinuityComparisonEquiv.symm x
noncomputable abbrev DescentColimit.{u} {J : Type} [CategoryTheory.SmallCategory J] {F : CategoryTheory.Functor J (Type u)} (_c : CategoryTheory.Limits.Cocone F) := CategoryTheory.Limits.colimit F

abbrev LightCondensedFiniteDescentBase : Type 1 := Type 0 × LightProfinite.{0}

/-- a locally constant map on a space with its canonical inverse presentation -/
abbrev LightCondensedFiniteDescentSource : Type _ := Σ z : LightCondensedFiniteDescentBase, (LightCondensed.locallyConstantPresheaf z.1).obj (Opposite.op z.2)
/-- a point in the colimit of the sets of maps on finite stages -/
abbrev LightCondensedFiniteDescentTarget : Type _ := Σ z : LightCondensedFiniteDescentBase, DescentColimit ((LightCondensed.locallyConstantPresheaf z.1).mapCocone z.2.asLimitCone.op)
noncomputable abbrev LightCondensedFiniteDescentEquiv : LightCondensedFiniteDescentSource ≃ LightCondensedFiniteDescentTarget := Equiv.sigmaCongrRight fun z => ((LightCondensed.isColimitLocallyConstantPresheaf z.2.asLimitCone z.1 z.2.asLimit).coconePointUniqueUpToIso (CategoryTheory.Limits.colimit.isColimit _)).toEquiv
noncomputable abbrev LightCondensedFiniteDescentForward (x : LightCondensedFiniteDescentSource) : LightCondensedFiniteDescentTarget := LightCondensedFiniteDescentEquiv x
noncomputable abbrev LightCondensedFiniteDescentBackward (x : LightCondensedFiniteDescentTarget) : LightCondensedFiniteDescentSource := LightCondensedFiniteDescentEquiv.symm x
abbrev CondensedFiniteDescentBase : Type 2 := Type 1 × Profinite.{0}

/-- a locally constant map on a space with its canonical inverse presentation -/
abbrev CondensedFiniteDescentSource : Type _ := Σ z : CondensedFiniteDescentBase, (Condensed.locallyConstantPresheaf z.1).obj (Opposite.op z.2)
/-- a point in the colimit of the sets of maps on finite stages -/
abbrev CondensedFiniteDescentTarget : Type _ := Σ z : CondensedFiniteDescentBase, DescentColimit ((Condensed.locallyConstantPresheaf z.1).mapCocone z.2.asLimitCone.op)
noncomputable abbrev CondensedFiniteDescentEquiv : CondensedFiniteDescentSource ≃ CondensedFiniteDescentTarget := Equiv.sigmaCongrRight fun z => ((Condensed.isColimitLocallyConstantPresheaf z.2.asLimitCone z.1 z.2.asLimit).coconePointUniqueUpToIso (CategoryTheory.Limits.colimit.isColimit _)).toEquiv
noncomputable abbrev CondensedFiniteDescentForward (x : CondensedFiniteDescentSource) : CondensedFiniteDescentTarget := CondensedFiniteDescentEquiv x
noncomputable abbrev CondensedFiniteDescentBackward (x : CondensedFiniteDescentTarget) : CondensedFiniteDescentSource := CondensedFiniteDescentEquiv.symm x
/-- a point in an affine open of a scheme -/
abbrev AffineChartPoint : Type _ := Σ X : AlgebraicGeometry.Scheme.{0}, Σ U : X.Opens, PLift (AlgebraicGeometry.IsAffineOpen U) × ↥U
noncomputable abbrev AffineChartPointProperty (x : AffineChartPoint) : Prop := by
  rcases x with ⟨X, U, ⟨h⟩, p⟩
  exact h.fromSpec (h.primeIdealOf p) = p.1
/-- a scheme with an open neighborhood of a marked point -/
abbrev OpenStalkPoint : Type _ := Σ X : AlgebraicGeometry.Scheme.{0}, Σ U : X.Opens, ↥U
noncomputable abbrev OpenStalkPointProperty (x : OpenStalkPoint) : Prop := by
  rcases x with ⟨X, U, p, h⟩
  exact CategoryTheory.CategoryStruct.comp (U.fromSpecStalkOfMem p h) U.ι = X.fromSpecStalk p
/-- a dense open subset of a scheme -/
abbrev DenseSchemeOpen : Type _ := Σ X : AlgebraicGeometry.Scheme.{0}, Σ U : X.Opens, PLift (Dense (U : Set X))
noncomputable abbrev DenseSchemeOpenProperty (x : DenseSchemeOpen) : Prop := by
  rcases x with ⟨X, U, ⟨h⟩⟩
  exact (U.partialIsoOfDense h).target = U
abbrev LocalStalkTransferBase : Type 1 := Σ R : CommRingCat.{0}, PrimeSpectrum R

/-- an element in the stalk on the spectrum of a ring -/
abbrev LocalStalkTransferSource : Type _ := Σ z : LocalStalkTransferBase, ↥((AlgebraicGeometry.Spec z.1).presheaf.stalk z.2)
/-- an element of the localization at the chosen prime -/
abbrev LocalStalkTransferTarget : Type _ := Σ z : LocalStalkTransferBase, Localization.AtPrime z.2.asIdeal
noncomputable abbrev LocalStalkTransferEquiv : LocalStalkTransferSource ≃ LocalStalkTransferTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (AlgebraicGeometry.Spec.stalkIso z.1 z.2)).toEquiv
noncomputable abbrev LocalStalkTransferForward (x : LocalStalkTransferSource) : LocalStalkTransferTarget := LocalStalkTransferEquiv x
noncomputable abbrev LocalStalkTransferBackward (x : LocalStalkTransferTarget) : LocalStalkTransferSource := LocalStalkTransferEquiv.symm x
abbrev OpenStalkTransferBase : Type 1 := Σ X : AlgebraicGeometry.Scheme.{0}, Σ U : X.Opens, ↥U

/-- a germ on an open subscheme -/
abbrev OpenStalkTransferSource : Type _ := Σ z : OpenStalkTransferBase, ↥(z.2.1.toScheme.presheaf.stalk z.2.2)
/-- a germ at the same point on the ambient scheme -/
abbrev OpenStalkTransferTarget : Type _ := Σ z : OpenStalkTransferBase, ↥(z.1.presheaf.stalk z.2.2.1)
noncomputable abbrev OpenStalkTransferEquiv : OpenStalkTransferSource ≃ OpenStalkTransferTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (z.2.1.stalkIso z.2.2)).toEquiv
noncomputable abbrev OpenStalkTransferForward (x : OpenStalkTransferSource) : OpenStalkTransferTarget := OpenStalkTransferEquiv x
noncomputable abbrev OpenStalkTransferBackward (x : OpenStalkTransferTarget) : OpenStalkTransferSource := OpenStalkTransferEquiv.symm x
abbrev GluingEndTransferBase : Type 1 := AlgebraicGeometry.Scheme.GlueData.{0}

/-- a locally ringed space endomorphism after gluing the schemes -/
abbrev GluingEndTransferSource : Type _ := Σ z : GluingEndTransferBase, Quiver.Hom z.glued.toLocallyRingedSpace z.glued.toLocallyRingedSpace
/-- an endomorphism after gluing the underlying locally ringed spaces -/
abbrev GluingEndTransferTarget : Type _ := Σ z : GluingEndTransferBase, Quiver.Hom z.toLocallyRingedSpaceGlueData.toGlueData.glued z.toLocallyRingedSpaceGlueData.toGlueData.glued
noncomputable abbrev GluingEndTransferEquiv : GluingEndTransferSource ≃ GluingEndTransferTarget := Equiv.sigmaCongrRight fun z => z.isoLocallyRingedSpace.homCongr z.isoLocallyRingedSpace
noncomputable abbrev GluingEndTransferForward (x : GluingEndTransferSource) : GluingEndTransferTarget := GluingEndTransferEquiv x
noncomputable abbrev GluingEndTransferBackward (x : GluingEndTransferTarget) : GluingEndTransferSource := GluingEndTransferEquiv.symm x
/-- two elements of a commutative graded ring -/
abbrev GradedOpenPair : Type _ := Σ R : CommRingCat.{0}, Σ G : ℕ → AddSubgroup R, GradedRing G × R × R
noncomputable abbrev GradedOpenPairProperty (x : GradedOpenPair) : Prop := by
  rcases x with ⟨R, G, g, r, s⟩
  exact AlgebraicGeometry.Proj.basicOpen G (r * s) = AlgebraicGeometry.Proj.basicOpen G r ⊓ AlgebraicGeometry.Proj.basicOpen G s
/-- an element homogeneous of a specified positive degree -/
abbrev PositiveProjChart : Type _ := Σ R : CommRingCat.{0}, Σ G : ℕ → AddSubgroup R, GradedRing G × (Σ m : ℕ, {r : R // r ∈ G m ∧ 0 < m})
noncomputable abbrev PositiveProjChartProperty (x : PositiveProjChart) : Prop := by
  rcases x with ⟨R, G, g, m, r, hr, hm⟩
  exact CategoryTheory.CategoryStruct.comp (AlgebraicGeometry.ProjectiveSpectrum.Proj.toSpec G r) (AlgebraicGeometry.projIsoSpec G r hr hm).inv = CategoryTheory.CategoryStruct.id _
/-- a ring graded by natural numbers -/
abbrev ProjectiveSpaceComparison : Type _ := Σ R : CommRingCat.{0}, Σ G : ℕ → AddSubgroup R, GradedRing G
noncomputable abbrev ProjectiveSpaceComparisonProperty (x : ProjectiveSpaceComparison) : Prop := by
  rcases x with ⟨R, G, g⟩
  exact (AlgebraicGeometry.Proj G).toLocallyRingedSpace = AlgebraicGeometry.Proj.toLocallyRingedSpace G
/-- a graded ring homomorphism whose image of the irrelevant ideal generates an ideal containing the target irrelevant ideal and a point in the target ring spectrum -/
abbrev ProjComapPoint : Type _ := Σ R S : CommRingCat.{0}, Σ G : ℕ → AddSubgroup R, Σ H : ℕ → AddSubgroup S, Σ _ : GradedRing G, Σ _ : GradedRing H, Σ f : GradedRingHom G H, PLift (HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f) × ProjectiveSpectrum H
noncomputable abbrev ProjComapPointProperty (x : ProjComapPoint) : Prop := by
  rcases x with ⟨R, S, G, H, g, h, f, ⟨hf⟩, p⟩
  exact AlgebraicGeometry.ProjectiveSpectrum.comap f hf p = AlgebraicGeometry.ProjectiveSpectrum.comapFun f hf p
/-- a graded ring homomorphism whose image of the irrelevant ideal generates an ideal containing the target irrelevant ideal and a point of its projective scheme -/
abbrev ProjMapPoint : Type _ := Σ R S : CommRingCat.{0}, Σ G : ℕ → AddSubgroup R, Σ H : ℕ → AddSubgroup S, Σ _ : GradedRing G, Σ _ : GradedRing H, Σ f : GradedRingHom G H, PLift (HomogeneousIdeal.irrelevant H ≤ (HomogeneousIdeal.irrelevant G).map f) × ↥(AlgebraicGeometry.Proj H)
noncomputable abbrev ProjMapPointProperty (x : ProjMapPoint) : Prop := by
  rcases x with ⟨R, S, G, H, g, h, f, ⟨hf⟩, p⟩
  exact AlgebraicGeometry.Proj.map f hf p = AlgebraicGeometry.ProjectiveSpectrum.comap f hf p
/-- a nonempty open in an integral scheme -/
abbrev IntegralSchemeNeighborhood : Type _ := Σ X : AlgebraicGeometry.Scheme.{0}, Σ U : X.Opens, PLift (AlgebraicGeometry.IsIntegral X) × PLift (Nonempty ↥U.toScheme)
noncomputable abbrev IntegralSchemeNeighborhoodProperty (x : IntegralSchemeNeighborhood) : Prop := by
  rcases x with ⟨X, U, ⟨hi⟩, ⟨hu⟩⟩
  exact Function.Injective (X.germToFunctionField U)
/-- a scheme on which to evaluate the presheaf of continuous real functions -/
abbrev ContinuousAbelianTest : Type _ := Opposite AlgebraicGeometry.Scheme.{0}
noncomputable abbrev ContinuousAbelianTestProperty (x : ContinuousAbelianTest) : Prop := by
  rcases x with ⟨X⟩
  exact ↥((AlgebraicGeometry.continuousMapPresheafAb ℝ).obj (Opposite.op X)) = (AlgebraicGeometry.continuousMapPresheaf ℝ).obj (Opposite.op X)
/-- an open at one vertex of a scheme diagram and an arrow into that vertex -/
abbrev OpenDiagramVertex : Type _ := Σ J : Type, Σ _ : CategoryTheory.SmallCategory J, Σ F : CategoryTheory.Functor J AlgebraicGeometry.Scheme.{0}, Σ i : J, (F.obj i).Opens × CategoryTheory.Over i
noncomputable abbrev OpenDiagramVertexProperty (x : OpenDiagramVertex) : Prop := by
  rcases x with ⟨J, c, F, i, U, j⟩
  exact AlgebraicGeometry.IsOpenImmersion ((AlgebraicGeometry.opensDiagramι F i U).app j : Quiver.Hom ((AlgebraicGeometry.opensDiagram F i U).obj j) (F.obj j.left))
/-- a thin locally directed diagram of open immersions of schemes -/
abbrev LocallyDirectedSchemeSystem : Type _ := Σ J : Type, Σ _ : CategoryTheory.SmallCategory J, Σ F : CategoryTheory.Functor J AlgebraicGeometry.Scheme.{0}, PLift (Quiver.IsThin J) × PLift (∀ {i j : J} (f : Quiver.Hom i j), AlgebraicGeometry.IsOpenImmersion (F.map f)) × PLift (F.comp AlgebraicGeometry.Scheme.forget).IsLocallyDirected
noncomputable abbrev LocallyDirectedSchemeSystemProperty (x : LocallyDirectedSchemeSystem) : Prop := by
  rcases x with ⟨J, c, F, ⟨ht⟩, ⟨ho⟩, ⟨hl⟩⟩
  exact Nonempty (CategoryTheory.Limits.IsColimit (AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace.mapCocone (AlgebraicGeometry.Scheme.IsLocallyDirected.cocone F)))
abbrev LightCondSetTopTransferBase : Type 1 := LightCondSet.{0} × TopCat.{0}

/-- a continuous map out of the topological realization of a light condensed set -/
abbrev LightCondSetTopTransferSource : Type _ := Σ z : LightCondSetTopTransferBase, Quiver.Hom (lightCondSetToTopCat.obj z.1) z.2
/-- a light condensed map to the object represented by a topological space -/
abbrev LightCondSetTopTransferTarget : Type _ := Σ z : LightCondSetTopTransferBase, Quiver.Hom z.1 (topCatToLightCondSet.obj z.2)
noncomputable abbrev LightCondSetTopTransferEquiv : LightCondSetTopTransferSource ≃ LightCondSetTopTransferTarget := Equiv.sigmaCongrRight fun z => LightCondSet.topCatAdjunction.homEquiv z.1 z.2
noncomputable abbrev LightCondSetTopTransferForward (x : LightCondSetTopTransferSource) : LightCondSetTopTransferTarget := LightCondSetTopTransferEquiv x
noncomputable abbrev LightCondSetTopTransferBackward (x : LightCondSetTopTransferTarget) : LightCondSetTopTransferSource := LightCondSetTopTransferEquiv.symm x
abbrev LightCondSetPointCounitBase : Type 1 := TopCat.{0}

/-- a point in the reconstructed topological space -/
abbrev LightCondSetPointCounitSource : Type _ := Σ z : LightCondSetPointCounitBase, ↥z.toLightCondSet.toTopCat
/-- a point in the original space -/
abbrev LightCondSetPointCounitTarget : Type _ := Σ z : LightCondSetPointCounitBase, ↥z
noncomputable abbrev LightCondSetPointCounitEquiv : LightCondSetPointCounitSource ≃ LightCondSetPointCounitTarget := Equiv.sigmaCongrRight fun z => LightCondSet.topCatAdjunctionCounitEquiv z
noncomputable abbrev LightCondSetPointCounitForward (x : LightCondSetPointCounitSource) : LightCondSetPointCounitTarget := LightCondSetPointCounitEquiv x
noncomputable abbrev LightCondSetPointCounitBackward (x : LightCondSetPointCounitTarget) : LightCondSetPointCounitSource := LightCondSetPointCounitEquiv.symm x
abbrev CondensedSetTopTransferBase : Type 2 := CondensedSet.{0} × TopCat.{1}

/-- a continuous map out of the topological realization of a condensed set -/
abbrev CondensedSetTopTransferSource : Type _ := Σ z : CondensedSetTopTransferBase, Quiver.Hom (condensedSetToTopCat.obj z.1) z.2
/-- a condensed map to the object represented by a topological space -/
abbrev CondensedSetTopTransferTarget : Type _ := Σ z : CondensedSetTopTransferBase, Quiver.Hom z.1 (topCatToCondensedSet.obj z.2)
noncomputable abbrev CondensedSetTopTransferEquiv : CondensedSetTopTransferSource ≃ CondensedSetTopTransferTarget := Equiv.sigmaCongrRight fun z => CondensedSet.topCatAdjunction.homEquiv z.1 z.2
noncomputable abbrev CondensedSetTopTransferForward (x : CondensedSetTopTransferSource) : CondensedSetTopTransferTarget := CondensedSetTopTransferEquiv x
noncomputable abbrev CondensedSetTopTransferBackward (x : CondensedSetTopTransferTarget) : CondensedSetTopTransferSource := CondensedSetTopTransferEquiv.symm x
abbrev CondensedSetPointCounitBase : Type 2 := TopCat.{1}

/-- a point in the reconstructed topological space -/
abbrev CondensedSetPointCounitSource : Type _ := Σ z : CondensedSetPointCounitBase, ↥z.toCondensedSet.toTopCat
/-- a point in the original space -/
abbrev CondensedSetPointCounitTarget : Type _ := Σ z : CondensedSetPointCounitBase, ↥z
noncomputable abbrev CondensedSetPointCounitEquiv : CondensedSetPointCounitSource ≃ CondensedSetPointCounitTarget := Equiv.sigmaCongrRight fun z => CondensedSet.topCatAdjunctionCounitEquiv z
noncomputable abbrev CondensedSetPointCounitForward (x : CondensedSetPointCounitSource) : CondensedSetPointCounitTarget := CondensedSetPointCounitEquiv x
noncomputable abbrev CondensedSetPointCounitBackward (x : CondensedSetPointCounitTarget) : CondensedSetPointCounitSource := CondensedSetPointCounitEquiv.symm x
abbrev LightCondSetLCHomBase : Type 1 := Type 0 × LightCondSet.{0}

/-- a morphism from the locally constant light condensed object -/
abbrev LightCondSetLCHomSource : Type _ := Σ z : LightCondSetLCHomBase, Quiver.Hom (LightCondSet.LocallyConstant.functor.obj z.1) z.2
/-- a function to the underlying set of a light condensed object -/
abbrev LightCondSetLCHomTarget : Type _ := Σ z : LightCondSetLCHomBase, Quiver.Hom z.1 ((LightCondensed.underlying (Type 0)).obj z.2)
noncomputable abbrev LightCondSetLCHomEquiv : LightCondSetLCHomSource ≃ LightCondSetLCHomTarget := Equiv.sigmaCongrRight fun z => LightCondSet.LocallyConstant.adjunction.homEquiv z.1 z.2
noncomputable abbrev LightCondSetLCHomForward (x : LightCondSetLCHomSource) : LightCondSetLCHomTarget := LightCondSetLCHomEquiv x
noncomputable abbrev LightCondSetLCHomBackward (x : LightCondSetLCHomTarget) : LightCondSetLCHomSource := LightCondSetLCHomEquiv.symm x
abbrev LightCondSetDiscreteHomBase : Type 1 := Type 0 × LightCondSet.{0}

/-- a morphism from the discrete light condensed object -/
abbrev LightCondSetDiscreteHomSource : Type _ := Σ z : LightCondSetDiscreteHomBase, Quiver.Hom ((LightCondensed.discrete (Type 0)).obj z.1) z.2
/-- a function to the underlying set of a light condensed object -/
abbrev LightCondSetDiscreteHomTarget : Type _ := Σ z : LightCondSetDiscreteHomBase, Quiver.Hom z.1 ((LightCondensed.underlying (Type 0)).obj z.2)
noncomputable abbrev LightCondSetDiscreteHomEquiv : LightCondSetDiscreteHomSource ≃ LightCondSetDiscreteHomTarget := Equiv.sigmaCongrRight fun z => (LightCondensed.discreteUnderlyingAdj (Type 0)).homEquiv z.1 z.2
noncomputable abbrev LightCondSetDiscreteHomForward (x : LightCondSetDiscreteHomSource) : LightCondSetDiscreteHomTarget := LightCondSetDiscreteHomEquiv x
noncomputable abbrev LightCondSetDiscreteHomBackward (x : LightCondSetDiscreteHomTarget) : LightCondSetDiscreteHomSource := LightCondSetDiscreteHomEquiv.symm x
abbrev CondensedSetLCHomBase : Type 2 := Type 1 × CondensedSet.{0}

/-- a morphism from the locally constant condensed object -/
abbrev CondensedSetLCHomSource : Type _ := Σ z : CondensedSetLCHomBase, Quiver.Hom (CondensedSet.LocallyConstant.functor.obj z.1) z.2
/-- a function to the underlying set of a condensed object -/
abbrev CondensedSetLCHomTarget : Type _ := Σ z : CondensedSetLCHomBase, Quiver.Hom z.1 ((Condensed.underlying (Type 1)).obj z.2)
noncomputable abbrev CondensedSetLCHomEquiv : CondensedSetLCHomSource ≃ CondensedSetLCHomTarget := Equiv.sigmaCongrRight fun z => CondensedSet.LocallyConstant.adjunction.homEquiv z.1 z.2
noncomputable abbrev CondensedSetLCHomForward (x : CondensedSetLCHomSource) : CondensedSetLCHomTarget := CondensedSetLCHomEquiv x
noncomputable abbrev CondensedSetLCHomBackward (x : CondensedSetLCHomTarget) : CondensedSetLCHomSource := CondensedSetLCHomEquiv.symm x
abbrev CondensedSetDiscreteHomBase : Type 2 := Type 1 × CondensedSet.{0}

/-- a morphism from the discrete condensed object -/
abbrev CondensedSetDiscreteHomSource : Type _ := Σ z : CondensedSetDiscreteHomBase, Quiver.Hom ((Condensed.discrete (Type 1)).obj z.1) z.2
/-- a function to the underlying set of a condensed object -/
abbrev CondensedSetDiscreteHomTarget : Type _ := Σ z : CondensedSetDiscreteHomBase, Quiver.Hom z.1 ((Condensed.underlying (Type 1)).obj z.2)
noncomputable abbrev CondensedSetDiscreteHomEquiv : CondensedSetDiscreteHomSource ≃ CondensedSetDiscreteHomTarget := Equiv.sigmaCongrRight fun z => (Condensed.discreteUnderlyingAdj (Type 1)).homEquiv z.1 z.2
noncomputable abbrev CondensedSetDiscreteHomForward (x : CondensedSetDiscreteHomSource) : CondensedSetDiscreteHomTarget := CondensedSetDiscreteHomEquiv x
noncomputable abbrev CondensedSetDiscreteHomBackward (x : CondensedSetDiscreteHomTarget) : CondensedSetDiscreteHomSource := CondensedSetDiscreteHomEquiv.symm x
abbrev LightCondSetFreeHomBase : Type 1 := Σ R : RingCat.{0}, LightCondSet.{0} × LightCondMod.{0} R

/-- a linear map from a free light condensed module -/
abbrev LightCondSetFreeHomSource : Type _ := Σ z : LightCondSetFreeHomBase, Quiver.Hom ((LightCondensed.free z.1).obj z.2.1) z.2.2
/-- a map of light condensed sets on the generators -/
abbrev LightCondSetFreeHomTarget : Type _ := Σ z : LightCondSetFreeHomBase, Quiver.Hom z.2.1 ((LightCondensed.forget z.1).obj z.2.2)
noncomputable abbrev LightCondSetFreeHomEquiv : LightCondSetFreeHomSource ≃ LightCondSetFreeHomTarget := Equiv.sigmaCongrRight fun z => (LightCondensed.freeForgetAdjunction z.1).homEquiv z.2.1 z.2.2
noncomputable abbrev LightCondSetFreeHomForward (x : LightCondSetFreeHomSource) : LightCondSetFreeHomTarget := LightCondSetFreeHomEquiv x
noncomputable abbrev LightCondSetFreeHomBackward (x : LightCondSetFreeHomTarget) : LightCondSetFreeHomSource := LightCondSetFreeHomEquiv.symm x
abbrev CondensedSetFreeHomBase : Type 2 := Σ R : RingCat.{1}, CondensedSet.{0} × CondensedMod.{0} R

/-- a linear map from a free condensed module -/
abbrev CondensedSetFreeHomSource : Type _ := Σ z : CondensedSetFreeHomBase, Quiver.Hom ((Condensed.free z.1).obj z.2.1) z.2.2
/-- a map of condensed sets on the generators -/
abbrev CondensedSetFreeHomTarget : Type _ := Σ z : CondensedSetFreeHomBase, Quiver.Hom z.2.1 ((Condensed.forget z.1).obj z.2.2)
noncomputable abbrev CondensedSetFreeHomEquiv : CondensedSetFreeHomSource ≃ CondensedSetFreeHomTarget := Equiv.sigmaCongrRight fun z => (Condensed.freeForgetAdjunction z.1).homEquiv z.2.1 z.2.2
noncomputable abbrev CondensedSetFreeHomForward (x : CondensedSetFreeHomSource) : CondensedSetFreeHomTarget := CondensedSetFreeHomEquiv x
noncomputable abbrev CondensedSetFreeHomBackward (x : CondensedSetFreeHomTarget) : CondensedSetFreeHomSource := CondensedSetFreeHomEquiv.symm x
abbrev CondensedFreeAbelianHomBase : Type 2 := CondensedSet.{0} × CondensedAb.{0}

/-- a morphism from a free condensed abelian group -/
abbrev CondensedFreeAbelianHomSource : Type _ := Σ z : CondensedFreeAbelianHomBase, Quiver.Hom (Condensed.freeAb.obj z.1) z.2
/-- a map of condensed sets assigning values to the generators -/
abbrev CondensedFreeAbelianHomTarget : Type _ := Σ z : CondensedFreeAbelianHomBase, Quiver.Hom z.1 (Condensed.abForget.obj z.2)
noncomputable abbrev CondensedFreeAbelianHomEquiv : CondensedFreeAbelianHomSource ≃ CondensedFreeAbelianHomTarget := Equiv.sigmaCongrRight fun z => Condensed.setAbAdjunction.homEquiv z.1 z.2
noncomputable abbrev CondensedFreeAbelianHomForward (x : CondensedFreeAbelianHomSource) : CondensedFreeAbelianHomTarget := CondensedFreeAbelianHomEquiv x
noncomputable abbrev CondensedFreeAbelianHomBackward (x : CondensedFreeAbelianHomTarget) : CondensedFreeAbelianHomSource := CondensedFreeAbelianHomEquiv.symm x
abbrev ListVectorWord (α : Type) := Σ n : ℕ, List.Vector α n
abbrev ListVectorSucc (α : Type) := Σ n : ℕ, List.Vector α (n+1)
abbrev ListVectorCoordinates (α : Type) := Σ n : ℕ, Fin n → α
noncomputable abbrev WordCoordinates {α : Type} (x : ListVectorWord α) : ListVectorCoordinates α := ⟨x.1, x.2.get⟩
noncomputable abbrev WordFromCoordinates {α : Type} (x : ListVectorCoordinates α) : ListVectorWord α := ⟨x.1, List.Vector.ofFn x.2⟩
noncomputable abbrev WordTailVector {α : Type} (x : ListVectorSucc α) : ListVectorWord α := ⟨x.1, x.2.tail⟩
noncomputable abbrev WordFirstVector {α : Type} (x : ListVectorSucc α) : α := x.2.head
noncomputable abbrev WordFinalVector {α : Type} (x : ListVectorSucc α) : α := x.2.last
noncomputable abbrev WordReverseVector {α : Type} (x : ListVectorSucc α) : ListVectorSucc α := ⟨x.1, x.2.reverse⟩
noncomputable abbrev SingletonVector {α : Type} (a : α) : ListVectorSucc α := ⟨0, List.Vector.cons a List.Vector.nil⟩
noncomputable abbrev WordRebuiltVector {α : Type} (x : ListVectorSucc α) : ListVectorSucc α := ⟨x.1, List.Vector.cons x.2.head x.2.tail⟩
abbrev WordGapVector (α : Type) := Σ n : ℕ, List.Vector α n × Fin (n+1)
abbrev WordIndexVector (α : Type) := Σ n : ℕ, List.Vector α (n+1) × Fin (n+1)
noncomputable abbrev WordMarkInsert {α : Type} (a : α) (x : WordGapVector α) : WordIndexVector α := ⟨x.1, List.Vector.insertIdx a x.2.2 x.2.1, x.2.2⟩
noncomputable abbrev WordMarkDelete {α : Type} (x : WordIndexVector α) : WordGapVector α := ⟨x.1, List.Vector.eraseIdx x.2.2 x.2.1, x.2.2⟩
noncomputable abbrev WordMarkSet {α : Type} (a : α) (x : WordIndexVector α) : WordIndexVector α := ⟨x.1, x.2.1.set x.2.2 a, x.2.2⟩
noncomputable abbrev WordMarkRead {α : Type} (x : WordIndexVector α) : α := x.2.1.get x.2.2
abbrev ZipAtVector (α : Type) := Σ n : ℕ, List.Vector α n × List.Vector α n × (α → α → α) × Fin n
abbrev MapAtVector (α : Type) := Σ n : ℕ, List.Vector α n × (α → α) × Fin n
abbrev ConstantAtVector (α : Type) := Σ n : ℕ, α × Fin n
noncomputable abbrev ZipWordLetter {α : Type} (x : ZipAtVector α) : α := (List.Vector.map₂ x.2.2.2.1 x.2.1 x.2.2.1).get x.2.2.2.2
noncomputable abbrev ZipWordValue {α : Type} (x : ZipAtVector α) : α := x.2.2.2.1 (x.2.1.get x.2.2.2.2) (x.2.2.1.get x.2.2.2.2)
noncomputable abbrev MapWordLetter {α : Type} (x : MapAtVector α) : α := (x.2.1.map x.2.2.1).get x.2.2.2
noncomputable abbrev MapWordValue {α : Type} (x : MapAtVector α) : α := x.2.2.1 (x.2.1.get x.2.2.2)
noncomputable abbrev RepeatWordLetter {α : Type} (x : ConstantAtVector α) : α := (List.Vector.replicate x.1 x.2.1).get x.2.2
noncomputable abbrev RepeatWordValue {α : Type} (x : ConstantAtVector α) : α := x.2.1
abbrev MarkedFinGapBase : Type := Σ n : ℕ, Fin (n+1)

/-- a coordinate with a chosen position to remove -/
abbrev MarkedFinGapSource : Type _ := Σ z : MarkedFinGapBase, Fin (z.1+1)
/-- an optional coordinate of the shorter ordinal -/
abbrev MarkedFinGapTarget : Type _ := Σ z : MarkedFinGapBase, Option (Fin z.1)
noncomputable abbrev MarkedFinGapEquiv : MarkedFinGapSource ≃ MarkedFinGapTarget := Equiv.sigmaCongrRight fun z => finSuccEquiv' z.2
noncomputable abbrev MarkedFinGapForward (x : MarkedFinGapSource) : MarkedFinGapTarget := MarkedFinGapEquiv x
noncomputable abbrev MarkedFinGapBackward (x : MarkedFinGapTarget) : MarkedFinGapSource := MarkedFinGapEquiv.symm x
abbrev LastFinGapBase : Type := ℕ

/-- a coordinate in a finite successor ordinal -/
abbrev LastFinGapSource : Type _ := Σ z : LastFinGapBase, Fin (z+1)
/-- an optional coordinate after removing the last position -/
abbrev LastFinGapTarget : Type _ := Σ z : LastFinGapBase, Option (Fin z)
noncomputable abbrev LastFinGapEquiv : LastFinGapSource ≃ LastFinGapTarget := Equiv.sigmaCongrRight fun _ => finSuccEquivLast
noncomputable abbrev LastFinGapForward (x : LastFinGapSource) : LastFinGapTarget := LastFinGapEquiv x
noncomputable abbrev LastFinGapBackward (x : LastFinGapTarget) : LastFinGapSource := LastFinGapEquiv.symm x
abbrev PointOptionRestoreBase : Type 1 := Σ X : Type, X

/-- an optional element away from a distinguished point -/
abbrev PointOptionRestoreSource : Type _ := Σ z : PointOptionRestoreBase, Option {x : z.1 // x ≠ z.2}
/-- an element of a pointed set -/
abbrev PointOptionRestoreTarget : Type _ := Σ z : PointOptionRestoreBase, z.1
noncomputable abbrev PointOptionRestoreEquiv : PointOptionRestoreSource ≃ PointOptionRestoreTarget := Equiv.sigmaCongrRight fun z => by
  classical
  exact Equiv.optionSubtypeNe z.2
noncomputable abbrev PointOptionRestoreForward (x : PointOptionRestoreSource) : PointOptionRestoreTarget := PointOptionRestoreEquiv x
noncomputable abbrev PointOptionRestoreBackward (x : PointOptionRestoreTarget) : PointOptionRestoreSource := PointOptionRestoreEquiv.symm x
abbrev OptionPairSplitBase : Type 1 := Type × Type

/-- a pair with optional first component -/
abbrev OptionPairSplitSource : Type _ := Σ z : OptionPairSplitBase, Option z.1 × z.2
/-- a second coordinate alone or a full pair -/
abbrev OptionPairSplitTarget : Type _ := Σ z : OptionPairSplitBase, z.2 ⊕ (z.1 × z.2)
noncomputable abbrev OptionPairSplitEquiv : OptionPairSplitSource ≃ OptionPairSplitTarget := Equiv.sigmaCongrRight fun _ => optionProdEquiv
noncomputable abbrev OptionPairSplitForward (x : OptionPairSplitSource) : OptionPairSplitTarget := OptionPairSplitEquiv x
noncomputable abbrev OptionPairSplitBackward (x : OptionPairSplitTarget) : OptionPairSplitSource := OptionPairSplitEquiv.symm x
abbrev MultisetOccurrenceBase : Type 1 := Σ X : Type, DecidableEq X × Multiset X

/-- a value with an index below its multiplicity -/
abbrev MultisetOccurrenceSource : Type _ := Σ z : MultisetOccurrenceBase, let _ := z.2.1; Multiset.ToType z.2.2
/-- a value and its index in the enumerating finite set -/
abbrev MultisetOccurrenceTarget : Type _ := Σ z : MultisetOccurrenceBase, let _ := z.2.1; ↥z.2.2.toEnumFinset
noncomputable abbrev MultisetOccurrenceEquiv : MultisetOccurrenceSource ≃ MultisetOccurrenceTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1; Multiset.coeEquiv z.2.2
noncomputable abbrev MultisetOccurrenceForward (x : MultisetOccurrenceSource) : MultisetOccurrenceTarget := MultisetOccurrenceEquiv x
noncomputable abbrev MultisetOccurrenceBackward (x : MultisetOccurrenceTarget) : MultisetOccurrenceSource := MultisetOccurrenceEquiv.symm x
abbrev MultisetNewOccurrenceBase : Type 1 := Σ X : Type, DecidableEq X × X × Multiset X

/-- an occurrence after adjoining one more value -/
abbrev MultisetNewOccurrenceSource : Type _ := Σ z : MultisetNewOccurrenceBase, let _ := z.2.1; Multiset.ToType (Multiset.cons z.2.2.1 z.2.2.2)
/-- an old occurrence or the distinguished new occurrence -/
abbrev MultisetNewOccurrenceTarget : Type _ := Σ z : MultisetNewOccurrenceBase, let _ := z.2.1; Option (Multiset.ToType z.2.2.2)
noncomputable abbrev MultisetNewOccurrenceEquiv : MultisetNewOccurrenceSource ≃ MultisetNewOccurrenceTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1; Multiset.consEquiv
noncomputable abbrev MultisetNewOccurrenceForward (x : MultisetNewOccurrenceSource) : MultisetNewOccurrenceTarget := MultisetNewOccurrenceEquiv x
noncomputable abbrev MultisetNewOccurrenceBackward (x : MultisetNewOccurrenceTarget) : MultisetNewOccurrenceSource := MultisetNewOccurrenceEquiv.symm x
abbrev OptionalSymmetricStepBase : Type 1 := Σ X : Type, DecidableEq X × ℕ

/-- a nonempty multiset of optional entries of fixed size -/
abbrev OptionalSymmetricStepSource : Type _ := Σ z : OptionalSymmetricStepBase, Sym (Option z.1) (z.2.2+1)
/-- a shorter multiset after removing an absent value or a multiset of present values -/
abbrev OptionalSymmetricStepTarget : Type _ := Σ z : OptionalSymmetricStepBase, Sym (Option z.1) z.2.2 ⊕ Sym z.1 (z.2.2+1)
noncomputable abbrev OptionalSymmetricStepEquiv : OptionalSymmetricStepSource ≃ OptionalSymmetricStepTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1; symOptionSuccEquiv
noncomputable abbrev OptionalSymmetricStepForward (x : OptionalSymmetricStepSource) : OptionalSymmetricStepTarget := OptionalSymmetricStepEquiv x
noncomputable abbrev OptionalSymmetricStepBackward (x : OptionalSymmetricStepTarget) : OptionalSymmetricStepSource := OptionalSymmetricStepEquiv.symm x
abbrev PresentValueBase : Type 1 := Type

/-- an optional value known to be present -/
abbrev PresentValueSource : Type _ := Σ z : PresentValueBase, {x : Option z // x.isSome = true}
/-- an element of the underlying type -/
abbrev PresentValueTarget : Type _ := Σ z : PresentValueBase, z
noncomputable abbrev PresentValueEquiv : PresentValueSource ≃ PresentValueTarget := Equiv.sigmaCongrRight fun z => Equiv.optionIsSomeEquiv z
noncomputable abbrev PresentValueForward (x : PresentValueSource) : PresentValueTarget := PresentValueEquiv x
noncomputable abbrev PresentValueBackward (x : PresentValueTarget) : PresentValueSource := PresentValueEquiv.symm x
abbrev OptionSectionBase : Type 1 := Σ X : Type, Option X → Type

/-- a dependent function on an option type -/
abbrev OptionSectionSource : Type _ := Σ z : OptionSectionBase, ∀ x : Option z.1, z.2 x
/-- a value at the absent point and a section over present points -/
abbrev OptionSectionTarget : Type _ := Σ z : OptionSectionBase, z.2 none × ((x : z.1) → z.2 (some x))
noncomputable abbrev OptionSectionEquiv : OptionSectionSource ≃ OptionSectionTarget := Equiv.sigmaCongrRight fun _ => Equiv.piOptionEquivProd
noncomputable abbrev OptionSectionForward (x : OptionSectionSource) : OptionSectionTarget := OptionSectionEquiv x
noncomputable abbrev OptionSectionBackward (x : OptionSectionTarget) : OptionSectionSource := OptionSectionEquiv.symm x
abbrev OptionSigmaBase : Type 1 := Σ X : Type, Σ p : Option X → Type, PLift (p none → False)

/-- a point of a dependent sum with empty fiber over the absent point -/
abbrev OptionSigmaSource : Type _ := Σ z : OptionSigmaBase, Σ x : Option z.1, z.2.1 x
/-- a point of a fiber indexed by a present value -/
abbrev OptionSigmaTarget : Type _ := Σ z : OptionSigmaBase, Σ x : z.1, z.2.1 (some x)
noncomputable abbrev OptionSigmaEquiv : OptionSigmaSource ≃ OptionSigmaTarget := Equiv.sigmaCongrRight fun z => Equiv.sigmaOptionEquivOfSome z.2.1 z.2.2.down
noncomputable abbrev OptionSigmaForward (x : OptionSigmaSource) : OptionSigmaTarget := OptionSigmaEquiv x
noncomputable abbrev OptionSigmaBackward (x : OptionSigmaTarget) : OptionSigmaSource := OptionSigmaEquiv.symm x
abbrev OptionInjectionBase : Type 1 := Type × Type

/-- an embedding defined on an option type -/
abbrev OptionInjectionSource : Type _ := Σ z : OptionInjectionBase, Function.Embedding (Option z.1) z.2
/-- an embedding together with a point outside its range -/
abbrev OptionInjectionTarget : Type _ := Σ z : OptionInjectionBase, Σ f : Function.Embedding z.1 z.2, {x : z.2 // x ∉ Set.range f}
noncomputable abbrev OptionInjectionEquiv : OptionInjectionSource ≃ OptionInjectionTarget := Equiv.sigmaCongrRight fun z => Function.Embedding.optionEmbeddingEquiv z.1 z.2
noncomputable abbrev OptionInjectionForward (x : OptionInjectionSource) : OptionInjectionTarget := OptionInjectionEquiv x
noncomputable abbrev OptionInjectionBackward (x : OptionInjectionTarget) : OptionInjectionSource := OptionInjectionEquiv.symm x
abbrev LeadingTypeBase : Type 1 := Σ n : ℕ, Type × (Fin n → Type) × Type

/-- a curried function with a distinguished first argument type -/
abbrev LeadingTypeSource : Type _ := Σ z : LeadingTypeBase, Function.FromTypes (Matrix.vecCons z.2.1 z.2.2.1) z.2.2.2
/-- a function returning a heterogeneous function -/
abbrev LeadingTypeTarget : Type _ := Σ z : LeadingTypeBase, z.2.1 → Function.FromTypes z.2.2.1 z.2.2.2
noncomputable abbrev LeadingTypeEquiv : LeadingTypeSource ≃ LeadingTypeTarget := Equiv.sigmaCongrRight fun z => Function.fromTypes_cons_equiv z.2.1 z.2.2.1 z.2.2.2
noncomputable abbrev LeadingTypeForward (x : LeadingTypeSource) : LeadingTypeTarget := LeadingTypeEquiv x
noncomputable abbrev LeadingTypeBackward (x : LeadingTypeTarget) : LeadingTypeSource := LeadingTypeEquiv.symm x
abbrev SuccessorTypeBase : Type 1 := Σ n : ℕ, (Fin (n+1) → Type) × Type

/-- a heterogeneous function of positive arity -/
abbrev SuccessorTypeSource : Type _ := Σ z : SuccessorTypeBase, Function.FromTypes z.2.1 z.2.2
/-- a function of the head variable with the remaining arguments curried -/
abbrev SuccessorTypeTarget : Type _ := Σ z : SuccessorTypeBase, Matrix.vecHead z.2.1 → Function.FromTypes (Matrix.vecTail z.2.1) z.2.2
noncomputable abbrev SuccessorTypeEquiv : SuccessorTypeSource ≃ SuccessorTypeTarget := Equiv.sigmaCongrRight fun z => Function.fromTypes_succ_equiv z.2.1 z.2.2
noncomputable abbrev SuccessorTypeForward (x : SuccessorTypeSource) : SuccessorTypeTarget := SuccessorTypeEquiv x
noncomputable abbrev SuccessorTypeBackward (x : SuccessorTypeTarget) : SuccessorTypeSource := SuccessorTypeEquiv.symm x
abbrev UniformArityBase : Type 1 := ℕ × Type × Type

/-- a heterogeneous function with constant argument family -/
abbrev UniformAritySource : Type _ := Σ z : UniformArityBase, Function.FromTypes (fun _ : Fin z.1 => z.2.1) z.2.2
/-- a curried function of specified arity on one type -/
abbrev UniformArityTarget : Type _ := Σ z : UniformArityBase, Function.OfArity z.2.1 z.2.2 z.1
noncomputable abbrev UniformArityEquiv : UniformAritySource ≃ UniformArityTarget := Equiv.sigmaCongrRight fun z => Function.FromTypes.fromTypes_fin_const_equiv z.2.1 z.2.2 z.1
noncomputable abbrev UniformArityForward (x : UniformAritySource) : UniformArityTarget := UniformArityEquiv x
noncomputable abbrev UniformArityBackward (x : UniformArityTarget) : UniformAritySource := UniformArityEquiv.symm x
abbrev TypedPairBase : Type 1 := Type × Type

/-- a pair of possibly different types -/
abbrev TypedPairSource : Type _ := Σ z : TypedPairBase, z.1 × z.2
/-- a dependent function on the two-element ordinal -/
abbrev TypedPairTarget : Type _ := Σ z : TypedPairBase, ∀ i : Fin 2, ![z.1, z.2] i
noncomputable abbrev TypedPairEquiv : TypedPairSource ≃ TypedPairTarget := Equiv.sigmaCongrRight fun z => prodEquivPiFinTwo z.1 z.2
noncomputable abbrev TypedPairForward (x : TypedPairSource) : TypedPairTarget := TypedPairEquiv x
noncomputable abbrev TypedPairBackward (x : TypedPairTarget) : TypedPairSource := TypedPairEquiv.symm x
abbrev EmptyArgumentBase : Type 1 := Type

/-- a function on the empty argument tuple -/
abbrev EmptyArgumentSource : Type _ := Σ z : EmptyArgumentBase, Function.FromTypes Matrix.vecEmpty z
/-- the value of this function -/
abbrev EmptyArgumentTarget : Type _ := Σ z : EmptyArgumentBase, z
noncomputable abbrev EmptyArgumentEquiv : EmptyArgumentSource ≃ EmptyArgumentTarget := Equiv.sigmaCongrRight fun z => Function.fromTypes_nil_equiv z
noncomputable abbrev EmptyArgumentForward (x : EmptyArgumentSource) : EmptyArgumentTarget := EmptyArgumentEquiv x
noncomputable abbrev EmptyArgumentBackward (x : EmptyArgumentTarget) : EmptyArgumentSource := EmptyArgumentEquiv.symm x
abbrev EmptyFamilyArgumentBase : Type 1 := (Fin 0 → Type) × Type

/-- a heterogeneous function on a family indexed by the empty ordinal -/
abbrev EmptyFamilyArgumentSource : Type _ := Σ z : EmptyFamilyArgumentBase, Function.FromTypes z.1 z.2
/-- the result of a nullary function -/
abbrev EmptyFamilyArgumentTarget : Type _ := Σ z : EmptyFamilyArgumentBase, z.2
noncomputable abbrev EmptyFamilyArgumentEquiv : EmptyFamilyArgumentSource ≃ EmptyFamilyArgumentTarget := Equiv.sigmaCongrRight fun z => Function.fromTypes_zero_equiv z.1 z.2
noncomputable abbrev EmptyFamilyArgumentForward (x : EmptyFamilyArgumentSource) : EmptyFamilyArgumentTarget := EmptyFamilyArgumentEquiv x
noncomputable abbrev EmptyFamilyArgumentBackward (x : EmptyFamilyArgumentTarget) : EmptyFamilyArgumentSource := EmptyFamilyArgumentEquiv.symm x
abbrev UniqueTransferBase : Type 1 := Σ X Y : Type, X ≃ Y

/-- a chosen element equal to every element in the source of a bijection -/
abbrev UniqueTransferSource : Type _ := Σ z : UniqueTransferBase, Unique z.1
/-- a chosen element equal to every element in the target -/
abbrev UniqueTransferTarget : Type _ := Σ z : UniqueTransferBase, Unique z.2.1
noncomputable abbrev UniqueTransferEquiv : UniqueTransferSource ≃ UniqueTransferTarget := Equiv.sigmaCongrRight fun z => Equiv.uniqueCongr z.2.2
noncomputable abbrev UniqueTransferForward (x : UniqueTransferSource) : UniqueTransferTarget := UniqueTransferEquiv x
noncomputable abbrev UniqueTransferBackward (x : UniqueTransferTarget) : UniqueTransferSource := UniqueTransferEquiv.symm x
abbrev UniqueIterationBase : Type 1 := Type

/-- a witness of uniqueness of the uniqueness structure -/
abbrev UniqueIterationSource : Type _ := Σ z : UniqueIterationBase, Unique (Unique z)
/-- a witness that the carrier is a singleton -/
abbrev UniqueIterationTarget : Type _ := Σ z : UniqueIterationBase, Unique z
noncomputable abbrev UniqueIterationEquiv : UniqueIterationSource ≃ UniqueIterationTarget := Equiv.sigmaCongrRight fun _ => uniqueUniqueEquiv
noncomputable abbrev UniqueIterationForward (x : UniqueIterationSource) : UniqueIterationTarget := UniqueIterationEquiv x
noncomputable abbrev UniqueIterationBackward (x : UniqueIterationTarget) : UniqueIterationSource := UniqueIterationEquiv.symm x
abbrev QuotientTransportBase : Type 1 := Σ X Y : Type, Σ e : X ≃ Y, Σ r : X → X → Prop, Σ s : Y → Y → Prop, PLift (∀ x y, r x y ↔ s (e x) (e y))

/-- a quotient class for the original relation -/
abbrev QuotientTransportSource : Type _ := Σ z : QuotientTransportBase, Quot z.2.2.2.1
/-- a quotient class for the related target relation -/
abbrev QuotientTransportTarget : Type _ := Σ z : QuotientTransportBase, Quot z.2.2.2.2.1
noncomputable abbrev QuotientTransportEquiv : QuotientTransportSource ≃ QuotientTransportTarget := Equiv.sigmaCongrRight fun z => Quot.congr z.2.2.1 z.2.2.2.2.2.down
noncomputable abbrev QuotientTransportForward (x : QuotientTransportSource) : QuotientTransportTarget := QuotientTransportEquiv x
noncomputable abbrev QuotientTransportBackward (x : QuotientTransportTarget) : QuotientTransportSource := QuotientTransportEquiv.symm x
abbrev QuotientCarrierBase : Type 1 := Σ X Y : Type, (X ≃ Y) × (X → X → Prop)

/-- a class before a change of carrier -/
abbrev QuotientCarrierSource : Type _ := Σ z : QuotientCarrierBase, Quot z.2.2.2
/-- a class for the relation transported by a bijection -/
abbrev QuotientCarrierTarget : Type _ := Σ z : QuotientCarrierBase, Quot (fun x y => z.2.2.2 (z.2.2.1.symm x) (z.2.2.1.symm y))
noncomputable abbrev QuotientCarrierEquiv : QuotientCarrierSource ≃ QuotientCarrierTarget := Equiv.sigmaCongrRight fun z => Quot.congrLeft z.2.2.1
noncomputable abbrev QuotientCarrierForward (x : QuotientCarrierSource) : QuotientCarrierTarget := QuotientCarrierEquiv x
noncomputable abbrev QuotientCarrierBackward (x : QuotientCarrierTarget) : QuotientCarrierSource := QuotientCarrierEquiv.symm x
abbrev QuotientRelationBase : Type 1 := Σ X : Type, Σ r s : X → X → Prop, PLift (∀ x y, r x y ↔ s x y)

/-- a class before changing to a pointwise equivalent relation -/
abbrev QuotientRelationSource : Type _ := Σ z : QuotientRelationBase, Quot z.2.1
/-- a class for the second relation -/
abbrev QuotientRelationTarget : Type _ := Σ z : QuotientRelationBase, Quot z.2.2.1
noncomputable abbrev QuotientRelationEquiv : QuotientRelationSource ≃ QuotientRelationTarget := Equiv.sigmaCongrRight fun z => Quot.congrRight z.2.2.2.down
noncomputable abbrev QuotientRelationForward (x : QuotientRelationSource) : QuotientRelationTarget := QuotientRelationEquiv x
noncomputable abbrev QuotientRelationBackward (x : QuotientRelationTarget) : QuotientRelationSource := QuotientRelationEquiv.symm x
abbrev OptionBijectionRestrictionBase : Type 1 := Σ _X Y : Type, DecidableEq Y × Y

/-- a bijection mapping the absent value to a specified point -/
abbrev OptionBijectionRestrictionSource : Type _ := Σ z : OptionBijectionRestrictionBase, {e : Option z.1 ≃ z.2.1 // e none = z.2.2.2}
/-- a bijection onto the complement of the point -/
abbrev OptionBijectionRestrictionTarget : Type _ := Σ z : OptionBijectionRestrictionBase, z.1 ≃ {y : z.2.1 // y ≠ z.2.2.2}
noncomputable abbrev OptionBijectionRestrictionEquiv : OptionBijectionRestrictionSource ≃ OptionBijectionRestrictionTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.1; Equiv.optionSubtype z.2.2.2
noncomputable abbrev OptionBijectionRestrictionForward (x : OptionBijectionRestrictionSource) : OptionBijectionRestrictionTarget := OptionBijectionRestrictionEquiv x
noncomputable abbrev OptionBijectionRestrictionBackward (x : OptionBijectionRestrictionTarget) : OptionBijectionRestrictionSource := OptionBijectionRestrictionEquiv.symm x
abbrev BijectionCancelPointBase : Type 1 := Σ X Y : Type, Option X ≃ Option Y

/-- an element of the source after removing the absent point -/
abbrev BijectionCancelPointSource : Type _ := Σ z : BijectionCancelPointBase, z.1
/-- an element of the target after cancelling the two absent points -/
abbrev BijectionCancelPointTarget : Type _ := Σ z : BijectionCancelPointBase, z.2.1
noncomputable abbrev BijectionCancelPointEquiv : BijectionCancelPointSource ≃ BijectionCancelPointTarget := Equiv.sigmaCongrRight fun z => Equiv.removeNone z.2.2
noncomputable abbrev BijectionCancelPointForward (x : BijectionCancelPointSource) : BijectionCancelPointTarget := BijectionCancelPointEquiv x
noncomputable abbrev BijectionCancelPointBackward (x : BijectionCancelPointTarget) : BijectionCancelPointSource := BijectionCancelPointEquiv.symm x
abbrev SingletonTransportBase : Type 1 := Σ _X Y : Type, Unique Y

/-- a choice of unique element of the source -/
abbrev SingletonTransportSource : Type _ := Σ z : SingletonTransportBase, Unique z.1
/-- a bijection onto a specified singleton -/
abbrev SingletonTransportTarget : Type _ := Σ z : SingletonTransportBase, z.1 ≃ z.2.1
noncomputable abbrev SingletonTransportEquiv : SingletonTransportSource ≃ SingletonTransportTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2; uniqueEquivEquivUnique z.1 z.2.1
noncomputable abbrev SingletonTransportForward (x : SingletonTransportSource) : SingletonTransportTarget := SingletonTransportEquiv x
noncomputable abbrev SingletonTransportBackward (x : SingletonTransportTarget) : SingletonTransportSource := SingletonTransportEquiv.symm x
/-- an embedding and a point of its source -/
abbrev OptionMarkedEmbedding : Type _ := Σ X Y : Type, Function.Embedding X Y × X
noncomputable abbrev OptionMarkedEmbeddingProperty (x : OptionMarkedEmbedding) : Prop := by
  rcases x with ⟨X, Y, f, a⟩
  exact f.optionMap (Function.Embedding.some a) = some (f a)
/-- an embedding with an extra value outside its range -/
abbrev OptionEmbeddingExtra : Type _ := Σ X Y : Type, Σ f : Function.Embedding X Y, {y : Y // y ∉ Set.range f}
noncomputable abbrev OptionEmbeddingExtraProperty (x : OptionEmbeddingExtra) : Prop := by
  rcases x with ⟨X, Y, f, b, hb⟩
  exact f.optionElim b hb none = b
/-- a bijection of option types and a point -/
abbrev OptionalCancelEvaluation : Type _ := Σ X Y : Type, (Option X ≃ Option Y) × X
noncomputable abbrev OptionalCancelEvaluationProperty (x : OptionalCancelEvaluation) : Prop := by
  rcases x with ⟨X, Y, e, a⟩
  exact Equiv.removeNone e a = Equiv.removeNoneAux e a
/-- a list value with the encodings of its components -/
abbrev EncodeListInput : Type _ := Σ X : Type, Encodable X × List X
noncomputable abbrev EncodeListInputProperty (x : EncodeListInput) : Prop := by
  rcases x with ⟨X, e, x⟩
  exact (Encodable.decodeList (Encodable.encode x) : Option (List X)) = some x
/-- a multiset value with the encodings of its components -/
abbrev EncodeMultisetInput : Type _ := Σ X : Type, Encodable X × Multiset X
noncomputable abbrev EncodeMultisetInputProperty (x : EncodeMultisetInput) : Prop := by
  rcases x with ⟨X, e, x⟩
  exact (decodeMultiset (Encodable.encode x) : Option (Multiset X)) = some x
/-- a disjoint union value with the encodings of its components -/
abbrev EncodeSumInput : Type _ := Σ X Y : Type, Encodable X × Encodable Y × (X ⊕ Y)
noncomputable abbrev EncodeSumInputProperty (x : EncodeSumInput) : Prop := by
  rcases x with ⟨X, Y, e, f, x⟩
  exact (Encodable.decodeSum (Encodable.encode x) : Option (X ⊕ Y)) = some x
/-- a dependent pair value with the encodings of its components -/
abbrev EncodeSigmaInput : Type _ := Σ X : Type, Σ Y : X → Type, Encodable X × (∀ i, Encodable (Y i)) × Sigma Y
noncomputable abbrev EncodeSigmaInputProperty (x : EncodeSigmaInput) : Prop := by
  rcases x with ⟨X, Y, e, f, x⟩
  exact (Encodable.decodeSigma (Encodable.encode x) : Option (Sigma Y)) = some x
/-- a subtype value with the encodings of its components -/
abbrev EncodeSubtypeInput : Type _ := Σ X : Type, Σ P : X → Prop, Encodable X × DecidablePred P × Subtype P
noncomputable abbrev EncodeSubtypeInputProperty (x : EncodeSubtypeInput) : Prop := by
  rcases x with ⟨X, P, e, d, x⟩
  exact (Encodable.decodeSubtype (Encodable.encode x) : Option (Subtype P)) = some x
/-- a function, a nonempty fiber and a point of the fiber -/
abbrev FiberPointDatum : Type _ := Σ X Y : Type, Σ f : X → Y, Σ a : Function.Fiber f, ↥a.1
noncomputable abbrev FiberPointDatumProperty (x : FiberPointDatum) : Prop := by
  rcases x with ⟨X, Y, f, a, p⟩
  exact f p = Function.Fiber.image f a
/-- a function equalizing a pair of arrows and a point in its domain -/
abbrev CoequalizerPointDatum : Type _ := Σ X Y Z : Type, Σ f g : X → Y, Σ u : Y → Z, PLift (u ∘ f = u ∘ g) × Y
noncomputable abbrev CoequalizerPointDatumProperty (x : CoequalizerPointDatum) : Prop := by
  rcases x with ⟨X, Y, Z, f, g, u, ⟨h⟩, p⟩
  exact Function.Coequalizer.desc f g u h (Function.Coequalizer.mk f g p) = u p
/-- the input type, constant output and remaining arity of a curried function -/
abbrev ConstantArityDatum : Type _ := Σ _X Y : Type, Y × ℕ
noncomputable abbrev ConstantArityDatumProperty (x : ConstantArityDatum) : Prop := by
  rcases x with ⟨X, Y, y, n⟩
  exact Function.OfArity.const X y n.succ = fun _ => Function.OfArity.const X y n
abbrev EncodedSmallModelBase : Type 2 := Σ X : Type 1, Encodable X

/-- an element of an encodable type in the next universe -/
abbrev EncodedSmallModelSource : Type _ := Σ z : EncodedSmallModelBase, z.1
/-- an element of its small copy -/
abbrev EncodedSmallModelTarget : Type _ := Σ z : EncodedSmallModelBase, let _ := z.2; ULower z.1
noncomputable abbrev EncodedSmallModelEquiv : EncodedSmallModelSource ≃ EncodedSmallModelTarget := Equiv.sigmaCongrRight fun z => let _ := z.2; ULower.equiv z.1
noncomputable abbrev EncodedSmallModelForward (x : EncodedSmallModelSource) : EncodedSmallModelTarget := EncodedSmallModelEquiv x
noncomputable abbrev EncodedSmallModelBackward (x : EncodedSmallModelTarget) : EncodedSmallModelSource := EncodedSmallModelEquiv.symm x
/-- binary numeral input to the standard list encoding -/
abbrev StandardBinaryCode : Type _ := ℕ
noncomputable abbrev StandardBinaryCodeProperty (x : StandardBinaryCode) : Prop := by
  let n := x
  exact (Computability.encodingNatBool).decode ((Computability.encodingNatBool).encode n) = some n
/-- unary numeral input to the standard list encoding -/
abbrev StandardUnaryCode : Type _ := ℕ
noncomputable abbrev StandardUnaryCodeProperty (x : StandardUnaryCode) : Prop := by
  let n := x
  exact (Computability.unaryEncodingNat).decode ((Computability.unaryEncodingNat).encode n) = some n
/-- alphabet word input to the standard list encoding -/
abbrev StandardListCode : Type _ := Σ X : Type, List X
noncomputable abbrev StandardListCodeProperty (x : StandardListCode) : Prop := by
  rcases x with ⟨X, w⟩
  exact (Computability.encodingList X).decode ((Computability.encodingList X).encode w) = some w
/-- paired numeral input to the standard list encoding -/
abbrev StandardPairedCode : Type _ := ℕ × ℕ
noncomputable abbrev StandardPairedCodeProperty (x : StandardPairedCode) : Prop := by
  rcases x with ⟨n, m⟩
  exact (Computability.encodingProd Computability.encodingNatBool Computability.unaryEncodingNat).decode ((Computability.encodingProd Computability.encodingNatBool Computability.unaryEncodingNat).encode (n, m)) = some (n, m)
abbrev IsoEdgeBase : Type 1 := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H

/-- an edge in the source of a graph isomorphism -/
abbrev IsoEdgeSource : Type _ := Σ z : IsoEdgeBase, ↥z.2.2.1.edgeSet
/-- an edge of the target -/
abbrev IsoEdgeTarget : Type _ := Σ z : IsoEdgeBase, ↥z.2.2.2.1.edgeSet
noncomputable abbrev IsoEdgeEquiv : IsoEdgeSource ≃ IsoEdgeTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet z.2.2.2.2
noncomputable abbrev IsoEdgeForward (x : IsoEdgeSource) : IsoEdgeTarget := IsoEdgeEquiv x
noncomputable abbrev IsoEdgeBackward (x : IsoEdgeTarget) : IsoEdgeSource := IsoEdgeEquiv.symm x
abbrev IsoComponentBase : Type 1 := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H

/-- a connected component of the source -/
abbrev IsoComponentSource : Type _ := Σ z : IsoComponentBase, z.2.2.1.ConnectedComponent
/-- a connected component of the target -/
abbrev IsoComponentTarget : Type _ := Σ z : IsoComponentBase, z.2.2.2.1.ConnectedComponent
noncomputable abbrev IsoComponentEquiv : IsoComponentSource ≃ IsoComponentTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.connectedComponentEquiv z.2.2.2.2
noncomputable abbrev IsoComponentForward (x : IsoComponentSource) : IsoComponentTarget := IsoComponentEquiv x
noncomputable abbrev IsoComponentBackward (x : IsoComponentTarget) : IsoComponentSource := IsoComponentEquiv.symm x
abbrev IsoNeighborBase : Type 1 := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × X

/-- a neighbor of the distinguished source vertex -/
abbrev IsoNeighborSource : Type _ := Σ z : IsoNeighborBase, ↥(z.2.2.1.neighborSet z.2.2.2.2.2)
/-- a neighbor of its image -/
abbrev IsoNeighborTarget : Type _ := Σ z : IsoNeighborBase, ↥(z.2.2.2.1.neighborSet (z.2.2.2.2.1 z.2.2.2.2.2))
noncomputable abbrev IsoNeighborEquiv : IsoNeighborSource ≃ IsoNeighborTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapNeighborSet z.2.2.2.2.1 z.2.2.2.2.2
noncomputable abbrev IsoNeighborForward (x : IsoNeighborSource) : IsoNeighborTarget := IsoNeighborEquiv x
noncomputable abbrev IsoNeighborBackward (x : IsoNeighborTarget) : IsoNeighborSource := IsoNeighborEquiv.symm x
abbrev IsoLineBase : Type 1 := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H

/-- a vertex of the source line graph -/
abbrev IsoLineSource : Type _ := Σ z : IsoLineBase, ↥z.2.2.1.edgeSet
/-- a vertex of the target line graph -/
abbrev IsoLineTarget : Type _ := Σ z : IsoLineBase, ↥z.2.2.2.1.edgeSet
noncomputable abbrev IsoLineEquiv : IsoLineSource ≃ IsoLineTarget := Equiv.sigmaCongrRight fun z => (SimpleGraph.Iso.lineGraph z.2.2.2.2).toEquiv
noncomputable abbrev IsoLineForward (x : IsoLineSource) : IsoLineTarget := IsoLineEquiv x
noncomputable abbrev IsoLineBackward (x : IsoLineTarget) : IsoLineSource := IsoLineEquiv.symm x
abbrev IsoHomTransferBase : Type 1 := (Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H) × (Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H)

/-- a homomorphism between the two source graphs -/
abbrev IsoHomTransferSource : Type _ := Σ z : IsoHomTransferBase, z.1.2.2.1.Hom z.2.2.2.1
/-- a homomorphism between the target graphs -/
abbrev IsoHomTransferTarget : Type _ := Σ z : IsoHomTransferBase, z.1.2.2.2.1.Hom z.2.2.2.2.1
noncomputable abbrev IsoHomTransferEquiv : IsoHomTransferSource ≃ IsoHomTransferTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.homCongr z.1.2.2.2.2 z.2.2.2.2.2
noncomputable abbrev IsoHomTransferForward (x : IsoHomTransferSource) : IsoHomTransferTarget := IsoHomTransferEquiv x
noncomputable abbrev IsoHomTransferBackward (x : IsoHomTransferTarget) : IsoHomTransferSource := IsoHomTransferEquiv.symm x
abbrev IsoSumTransferBase : Type 1 := (Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H) × (Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H)

/-- an edge of the source disjoint sum -/
abbrev IsoSumTransferSource : Type _ := Σ z : IsoSumTransferBase, ↥((z.1.2.2.1.sum z.2.2.2.1).edgeSet)
/-- an edge of the target disjoint sum -/
abbrev IsoSumTransferTarget : Type _ := Σ z : IsoSumTransferBase, ↥((z.1.2.2.2.1.sum z.2.2.2.2.1).edgeSet)
noncomputable abbrev IsoSumTransferEquiv : IsoSumTransferSource ≃ IsoSumTransferTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet (SimpleGraph.Iso.sumCongr z.1.2.2.2.2 z.2.2.2.2.2)
noncomputable abbrev IsoSumTransferForward (x : IsoSumTransferSource) : IsoSumTransferTarget := IsoSumTransferEquiv x
noncomputable abbrev IsoSumTransferBackward (x : IsoSumTransferTarget) : IsoSumTransferSource := IsoSumTransferEquiv.symm x
abbrev IsoSumSwapBase : Type 1 := Σ X Y : Type, SimpleGraph X × SimpleGraph Y

/-- an edge of an ordered disjoint sum -/
abbrev IsoSumSwapSource : Type _ := Σ z : IsoSumSwapBase, ↥((z.2.2.1.sum z.2.2.2).edgeSet)
/-- an edge with the summands interchanged -/
abbrev IsoSumSwapTarget : Type _ := Σ z : IsoSumSwapBase, ↥((z.2.2.2.sum z.2.2.1).edgeSet)
noncomputable abbrev IsoSumSwapEquiv : IsoSumSwapSource ≃ IsoSumSwapTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet (SimpleGraph.Iso.sumComm (G := z.2.2.1) (H := z.2.2.2))
noncomputable abbrev IsoSumSwapForward (x : IsoSumSwapSource) : IsoSumSwapTarget := IsoSumSwapEquiv x
noncomputable abbrev IsoSumSwapBackward (x : IsoSumSwapTarget) : IsoSumSwapSource := IsoSumSwapEquiv.symm x
abbrev IsoSumAssocBase : Type 1 := Σ X Y Z : Type, SimpleGraph X × SimpleGraph Y × SimpleGraph Z

/-- an edge of a left-associated disjoint sum -/
abbrev IsoSumAssocSource : Type _ := Σ z : IsoSumAssocBase, ↥(((z.2.2.2.1.sum z.2.2.2.2.1).sum z.2.2.2.2.2).edgeSet)
/-- an edge of the right-associated sum -/
abbrev IsoSumAssocTarget : Type _ := Σ z : IsoSumAssocBase, ↥((z.2.2.2.1.sum (z.2.2.2.2.1.sum z.2.2.2.2.2)).edgeSet)
noncomputable abbrev IsoSumAssocEquiv : IsoSumAssocSource ≃ IsoSumAssocTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet (SimpleGraph.Iso.sumAssoc (G := z.2.2.2.1) (H := z.2.2.2.2.1) (I := z.2.2.2.2.2))
noncomputable abbrev IsoSumAssocForward (x : IsoSumAssocSource) : IsoSumAssocTarget := IsoSumAssocEquiv x
noncomputable abbrev IsoSumAssocBackward (x : IsoSumAssocTarget) : IsoSumAssocSource := IsoSumAssocEquiv.symm x
/-- a graph isomorphism and a marked vertex -/
abbrev MappedIsoVertex : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × X
noncomputable abbrev MappedIsoVertexProperty (x : MappedIsoVertex) : Prop := by
  rcases x with ⟨X, Y, G, H, f, x⟩
  exact SimpleGraph.Copy.toEmbedding (SimpleGraph.Iso.toCopy f) x = SimpleGraph.Iso.toHom f x
/-- a graph isomorphism and a marked edge -/
abbrev MappedIsoEdge : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × ↥G.edgeSet
noncomputable abbrev MappedIsoEdgeProperty (x : MappedIsoEdge) : Prop := by
  rcases x with ⟨X, Y, G, H, f, e⟩
  exact SimpleGraph.Embedding.mapEdgeSet (SimpleGraph.Iso.toEmbedding f) e = SimpleGraph.Hom.mapEdgeSet (SimpleGraph.Iso.toHom f) e
/-- a graph isomorphism and a marked edge -/
abbrev MappedCopyEdge : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × ↥G.edgeSet
noncomputable abbrev MappedCopyEdgeProperty (x : MappedCopyEdge) : Prop := by
  rcases x with ⟨X, Y, G, H, f, e⟩
  exact SimpleGraph.Copy.mapEdgeSet (SimpleGraph.Embedding.toCopy (SimpleGraph.Iso.toEmbedding f)) e = SimpleGraph.Iso.mapEdgeSet f e
/-- a graph isomorphism and a marked vertex with a chosen neighbor -/
abbrev MappedCopyNeighbor : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × Σ x : X, ↥(G.neighborSet x)
noncomputable abbrev MappedCopyNeighborProperty (x : MappedCopyNeighbor) : Prop := by
  rcases x with ⟨X, Y, G, H, f, ⟨x, y⟩⟩
  exact (SimpleGraph.Copy.mapNeighborSet (SimpleGraph.Iso.toCopy f) x y).1 = (SimpleGraph.Hom.mapNeighborSet (SimpleGraph.Iso.toHom f) x y).1
/-- a graph copy with a marked edge in its domain -/
abbrev CopyLineEdge : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, SimpleGraph.Copy G H × ↥G.edgeSet
noncomputable abbrev CopyLineEdgeProperty (x : CopyLineEdge) : Prop := by
  rcases x with ⟨X, Y, G, H, f, e⟩
  exact f.lineGraph e = f.toLineGraphEmbedding e
/-- a graph copy with a distinguished edge -/
abbrev IdentityCopyEdge : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, SimpleGraph.Copy G H × ↥G.edgeSet
noncomputable abbrev IdentityCopyEdgeProperty (x : IdentityCopyEdge) : Prop := by
  rcases x with ⟨X, Y, G, H, f, e⟩
  exact (f.comp (SimpleGraph.Copy.id G)).mapEdgeSet e = f.mapEdgeSet e
/-- an inclusion of graphs on one vertex set and a marked vertex -/
abbrev CopyInclusionVertex : Type _ := Σ X : Type, Σ G H : SimpleGraph X, PLift (G ≤ H) × X
noncomputable abbrev CopyInclusionVertexProperty (x : CopyInclusionVertex) : Prop := by
  rcases x with ⟨X, G, H, ⟨h⟩, x⟩
  exact SimpleGraph.Copy.ofLE G H h x = SimpleGraph.Hom.ofLE h x
/-- two graphs and a vertex of the left summand -/
abbrev LeftSummandVertex : Type _ := Σ X Y : Type, SimpleGraph X × SimpleGraph Y × X
noncomputable abbrev LeftSummandVertexProperty (x : LeftSummandVertex) : Prop := by
  rcases x with ⟨X, Y, G, H, x⟩
  exact SimpleGraph.Embedding.sumInl (G := G) (H := H) x = Sum.inl x
/-- two graphs and a vertex of the right summand -/
abbrev RightSummandVertex : Type _ := Σ X Y : Type, SimpleGraph X × SimpleGraph Y × Y
noncomputable abbrev RightSummandVertexProperty (x : RightSummandVertex) : Prop := by
  rcases x with ⟨X, Y, G, H, y⟩
  exact SimpleGraph.Embedding.sumInr (G := G) (H := H) y = Sum.inr y
/-- a graph isomorphism and a vertex of the disjoint sum of two source copies -/
abbrev SumIsoVertex : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × (X ⊕ X)
noncomputable abbrev SumIsoVertexProperty (x : SumIsoVertex) : Prop := by
  rcases x with ⟨X, Y, G, H, f, x⟩
  exact SimpleGraph.Embedding.sum f.toEmbedding f.toEmbedding x = SimpleGraph.Hom.sum f.toHom f.toHom x
/-- an injection, a graph on its source and a vertex -/
abbrev GraphMapAtPoint : Type _ := Σ X Y : Type, Function.Embedding X Y × SimpleGraph X × X
noncomputable abbrev GraphMapAtPointProperty (x : GraphMapAtPoint) : Prop := by
  rcases x with ⟨X, Y, f, G, x⟩
  exact SimpleGraph.Embedding.map f G x = SimpleGraph.Hom.map f G (fun h => f.injective.ne h.ne) x
/-- an injection, a graph on its target and a source vertex -/
abbrev GraphPullAtPoint : Type _ := Σ X Y : Type, Function.Embedding X Y × SimpleGraph Y × X
noncomputable abbrev GraphPullAtPointProperty (x : GraphPullAtPoint) : Prop := by
  rcases x with ⟨X, Y, f, G, x⟩
  exact SimpleGraph.Embedding.comap f G x = SimpleGraph.Hom.comap f G x
/-- a graph isomorphism with a marked source vertex -/
abbrev GraphComposeAtPoint : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × X
noncomputable abbrev GraphComposeAtPointProperty (x : GraphComposeAtPoint) : Prop := by
  rcases x with ⟨X, Y, G, H, f, x⟩
  exact SimpleGraph.Iso.comp f SimpleGraph.Iso.refl x = SimpleGraph.Embedding.comp f.toEmbedding SimpleGraph.Embedding.refl x
/-- an isomorphism regarded as an injective homomorphism and a source vertex -/
abbrev GraphHomCopyAtPoint : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × X
noncomputable abbrev GraphHomCopyAtPointProperty (x : GraphHomCopyAtPoint) : Prop := by
  rcases x with ⟨X, Y, G, H, f, x⟩
  exact SimpleGraph.Hom.toCopy f.toHom f.injective x = f x
/-- a walk with a position in its vertex sequence -/
abbrev WalkGraphIndex : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, Σ w : G.Walk a b, Fin (w.length+1)
noncomputable abbrev WalkGraphIndexProperty (x : WalkGraphIndex) : Prop := by
  rcases x with ⟨X, G, a, b, w, i⟩
  exact w.pathGraphHom i = (w.pathGraphHomToSubgraph i).1
/-- a simple path and a position in its vertex sequence -/
abbrev PathGraphIndex : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, Σ w : G.Walk a b, DecidableEq X × PLift w.IsPath × Fin (w.length+1)
noncomputable abbrev PathGraphIndexProperty (x : PathGraphIndex) : Prop := by
  rcases x with ⟨X, G, a, b, w, d, ⟨h⟩, i⟩
  exact h.pathGraphCopy i = w.toSubgraph.coeCopy (h.pathGraphIsoToSubgraph i)
abbrev TopSubgraphVertexBase : Type 1 := Σ X : Type, SimpleGraph X

/-- a vertex of the full subgraph -/
abbrev TopSubgraphVertexSource : Type _ := Σ z : TopSubgraphVertexBase, ↥(⊤ : z.2.Subgraph).verts
/-- a vertex of the original graph -/
abbrev TopSubgraphVertexTarget : Type _ := Σ z : TopSubgraphVertexBase, z.1
noncomputable abbrev TopSubgraphVertexEquiv : TopSubgraphVertexSource ≃ TopSubgraphVertexTarget := Equiv.sigmaCongrRight fun z => (SimpleGraph.Subgraph.topIso (G := z.2)).toEquiv
noncomputable abbrev TopSubgraphVertexForward (x : TopSubgraphVertexSource) : TopSubgraphVertexTarget := TopSubgraphVertexEquiv x
noncomputable abbrev TopSubgraphVertexBackward (x : TopSubgraphVertexTarget) : TopSubgraphVertexSource := TopSubgraphVertexEquiv.symm x
abbrev DeleteSubgraphVertexBase : Type 1 := Σ X : Type, Σ G : SimpleGraph X, Σ _H : G.Subgraph, Set X

/-- a vertex after deleting a specified set -/
abbrev DeleteSubgraphVertexSource : Type _ := Σ z : DeleteSubgraphVertexBase, ↥(z.2.2.1.deleteVerts z.2.2.2).verts
/-- an original vertex outside that set -/
abbrev DeleteSubgraphVertexTarget : Type _ := Σ z : DeleteSubgraphVertexBase, {v : z.2.2.1.verts // v.1 ∉ z.2.2.2}
noncomputable abbrev DeleteSubgraphVertexEquiv : DeleteSubgraphVertexSource ≃ DeleteSubgraphVertexTarget := Equiv.sigmaCongrRight fun z => (z.2.2.1.coeDeleteVertsIso z.2.2.2).toEquiv
noncomputable abbrev DeleteSubgraphVertexForward (x : DeleteSubgraphVertexSource) : DeleteSubgraphVertexTarget := DeleteSubgraphVertexEquiv x
noncomputable abbrev DeleteSubgraphVertexBackward (x : DeleteSubgraphVertexTarget) : DeleteSubgraphVertexSource := DeleteSubgraphVertexEquiv.symm x
abbrev CopySubgraphVertexBase : Type 1 := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, SimpleGraph.Copy G H

/-- a vertex in the source of a copy -/
abbrev CopySubgraphVertexSource : Type _ := Σ z : CopySubgraphVertexBase, z.1
/-- a vertex of the corresponding image subgraph -/
abbrev CopySubgraphVertexTarget : Type _ := Σ z : CopySubgraphVertexBase, ↥z.2.2.2.2.toSubgraph.verts
noncomputable abbrev CopySubgraphVertexEquiv : CopySubgraphVertexSource ≃ CopySubgraphVertexTarget := Equiv.sigmaCongrRight fun z => z.2.2.2.2.isoToSubgraph.toEquiv
noncomputable abbrev CopySubgraphVertexForward (x : CopySubgraphVertexSource) : CopySubgraphVertexTarget := CopySubgraphVertexEquiv x
noncomputable abbrev CopySubgraphVertexBackward (x : CopySubgraphVertexTarget) : CopySubgraphVertexSource := CopySubgraphVertexEquiv.symm x
abbrev RangeGraphVertexBase : Type 1 := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Embedding H

/-- a vertex of the source of a graph embedding -/
abbrev RangeGraphVertexSource : Type _ := Σ z : RangeGraphVertexBase, z.1
/-- a vertex of the induced graph on its range -/
abbrev RangeGraphVertexTarget : Type _ := Σ z : RangeGraphVertexBase, ↥(Set.range z.2.2.2.2)
noncomputable abbrev RangeGraphVertexEquiv : RangeGraphVertexSource ≃ RangeGraphVertexTarget := Equiv.sigmaCongrRight fun z => z.2.2.2.2.isoInduceRange.toEquiv
noncomputable abbrev RangeGraphVertexForward (x : RangeGraphVertexSource) : RangeGraphVertexTarget := RangeGraphVertexEquiv x
noncomputable abbrev RangeGraphVertexBackward (x : RangeGraphVertexTarget) : RangeGraphVertexSource := RangeGraphVertexEquiv.symm x
/-- a walk with decidable equality of vertices -/
abbrev WalkShorteningInput : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, DecidableEq X × G.Walk a b
noncomputable abbrev WalkShorteningInputProperty (x : WalkShorteningInput) : Prop := by
  rcases x with ⟨X, G, a, b, d, w⟩
  exact w.toPath.1.length ≤ w.length
/-- a circuit with decidable equality of vertices -/
abbrev CircuitShorteningInput : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a : X, Σ w : G.Walk a a, DecidableEq X × PLift w.IsCircuit
noncomputable abbrev CircuitShorteningInputProperty (x : CircuitShorteningInput) : Prop := by
  rcases x with ⟨X, G, a, w, d, ⟨h⟩⟩
  exact w.cycleBypass.IsCycle
/-- a walk and an edge certified to be a chord -/
abbrev GraphChordTest : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, Σ w : G.Walk a b, Σ e : Sym2 X, PLift (w.IsChord e)
noncomputable abbrev GraphChordTestProperty (x : GraphChordTest) : Prop := by
  rcases x with ⟨X, G, a, b, w, e, ⟨h⟩⟩
  exact e ∉ w.edges
abbrev CartesianGraphCommutationBase : Type 1 := Σ X Y : Type, SimpleGraph X × SimpleGraph Y

/-- an edge of the Cartesian product of two graphs -/
abbrev CartesianGraphCommutationSource : Type _ := Σ z : CartesianGraphCommutationBase, ↥((z.2.2.1.boxProd z.2.2.2).edgeSet)
/-- an edge of the product with the two factors swapped -/
abbrev CartesianGraphCommutationTarget : Type _ := Σ z : CartesianGraphCommutationBase, ↥((z.2.2.2.boxProd z.2.2.1).edgeSet)
noncomputable abbrev CartesianGraphCommutationEquiv : CartesianGraphCommutationSource ≃ CartesianGraphCommutationTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet (SimpleGraph.boxProdComm z.2.2.1 z.2.2.2)
noncomputable abbrev CartesianGraphCommutationForward (x : CartesianGraphCommutationSource) : CartesianGraphCommutationTarget := CartesianGraphCommutationEquiv x
noncomputable abbrev CartesianGraphCommutationBackward (x : CartesianGraphCommutationTarget) : CartesianGraphCommutationSource := CartesianGraphCommutationEquiv.symm x
abbrev CartesianGraphAssociationBase : Type 1 := Σ X Y Z : Type, SimpleGraph X × SimpleGraph Y × SimpleGraph Z

/-- an edge of the left-associated Cartesian product -/
abbrev CartesianGraphAssociationSource : Type _ := Σ z : CartesianGraphAssociationBase, ↥(((z.2.2.2.1.boxProd z.2.2.2.2.1).boxProd z.2.2.2.2.2).edgeSet)
/-- an edge of the right-associated Cartesian product -/
abbrev CartesianGraphAssociationTarget : Type _ := Σ z : CartesianGraphAssociationBase, ↥((z.2.2.2.1.boxProd (z.2.2.2.2.1.boxProd z.2.2.2.2.2)).edgeSet)
noncomputable abbrev CartesianGraphAssociationEquiv : CartesianGraphAssociationSource ≃ CartesianGraphAssociationTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet (SimpleGraph.boxProdAssoc z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)
noncomputable abbrev CartesianGraphAssociationForward (x : CartesianGraphAssociationSource) : CartesianGraphAssociationTarget := CartesianGraphAssociationEquiv x
noncomputable abbrev CartesianGraphAssociationBackward (x : CartesianGraphAssociationTarget) : CartesianGraphAssociationSource := CartesianGraphAssociationEquiv.symm x
abbrev BipartiteTransportBase : Type 1 := Σ X Y V W : Type, (X ≃ V) × (Y ≃ W)

/-- an edge with both parts equipped with bijections -/
abbrev BipartiteTransportSource : Type _ := Σ z : BipartiteTransportBase, ↥(completeBipartiteGraph z.1 z.2.1).edgeSet
/-- an edge of the complete bipartite graph on the new parts -/
abbrev BipartiteTransportTarget : Type _ := Σ z : BipartiteTransportBase, ↥(completeBipartiteGraph z.2.2.1 z.2.2.2.1).edgeSet
noncomputable abbrev BipartiteTransportEquiv : BipartiteTransportSource ≃ BipartiteTransportTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet (SimpleGraph.completeBipartiteGraphCongr z.2.2.2.2.1 z.2.2.2.2.2)
noncomputable abbrev BipartiteTransportForward (x : BipartiteTransportSource) : BipartiteTransportTarget := BipartiteTransportEquiv x
noncomputable abbrev BipartiteTransportBackward (x : BipartiteTransportTarget) : BipartiteTransportSource := BipartiteTransportEquiv.symm x
/-- a graph walk and a fixed vertex for the other coordinate -/
abbrev WalkLeftProduct : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, DecidableEq X × DecidableRel G.Adj × G.Walk a b × X
noncomputable abbrev WalkLeftProductProperty (x : WalkLeftProduct) : Prop := by
  rcases x with ⟨X, G, a, b, d, e, w, x⟩
  exact (w.boxProdLeft G x).ofBoxProdLeft = w
/-- a graph walk and a fixed vertex for the other coordinate -/
abbrev WalkRightProduct : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, DecidableEq X × DecidableRel G.Adj × G.Walk a b × X
noncomputable abbrev WalkRightProductProperty (x : WalkRightProduct) : Prop := by
  rcases x with ⟨X, G, a, b, d, e, w, x⟩
  exact (w.boxProdRight G x).ofBoxProdRight = w
/-- a pair of graphs with chosen vertices -/
abbrev GraphPairCoordinate : Type _ := Σ X Y : Type, SimpleGraph X × SimpleGraph Y × X × Y
noncomputable abbrev GraphPairCoordinateProperty (x : GraphPairCoordinate) : Prop := by
  rcases x with ⟨X, Y, G, H, x, y⟩
  exact G.boxProdLeft H y x = G.boxProdRight H x y
/-- a walk on a locally finite graph with decidable equality of vertices -/
abbrev ExactWalkEnumeration : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, DecidableEq X × SimpleGraph.LocallyFinite G × G.Walk a b
noncomputable abbrev ExactWalkEnumerationProperty (x : ExactWalkEnumeration) : Prop := by
  rcases x with ⟨X, G, a, b, d, f, w⟩
  exact w ∈ G.finsetWalkLength w.length a b
/-- a walk and a strict length bound on a locally finite graph -/
abbrev StrictWalkEnumeration : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ a b : X, DecidableEq X × SimpleGraph.LocallyFinite G × G.Walk a b × ℕ
noncomputable abbrev StrictWalkEnumerationProperty (x : StrictWalkEnumeration) : Prop := by
  rcases x with ⟨X, G, a, b, d, f, w, n⟩
  exact w ∈ G.finsetWalkLengthLT n a b ↔ w.length < n
abbrev TwoEdgeWalkBase : Type 1 := Σ X : Type, SimpleGraph X × X × X

/-- a walk of length two between fixed endpoints -/
abbrev TwoEdgeWalkSource : Type _ := Σ z : TwoEdgeWalkBase, {w : z.2.1.Walk z.2.2.1 z.2.2.2 // w.length = 2}
/-- a common neighbor of the endpoints -/
abbrev TwoEdgeWalkTarget : Type _ := Σ z : TwoEdgeWalkBase, ↥(z.2.1.commonNeighbors z.2.2.1 z.2.2.2)
noncomputable abbrev TwoEdgeWalkEquiv : TwoEdgeWalkSource ≃ TwoEdgeWalkTarget := Equiv.sigmaCongrRight fun z => z.2.1.walkLengthTwoEquivCommonNeighbors z.2.2.1 z.2.2.2
noncomputable abbrev TwoEdgeWalkForward (x : TwoEdgeWalkSource) : TwoEdgeWalkTarget := TwoEdgeWalkEquiv x
noncomputable abbrev TwoEdgeWalkBackward (x : TwoEdgeWalkTarget) : TwoEdgeWalkSource := TwoEdgeWalkEquiv.symm x
abbrev FullInducedGraphEdgeBase : Type 1 := Σ X : Type, SimpleGraph X

/-- an edge of the graph induced on all vertices -/
abbrev FullInducedGraphEdgeSource : Type _ := Σ z : FullInducedGraphEdgeBase, ↥((z.2.induce Set.univ).edgeSet)
/-- an edge of the original graph -/
abbrev FullInducedGraphEdgeTarget : Type _ := Σ z : FullInducedGraphEdgeBase, ↥z.2.edgeSet
noncomputable abbrev FullInducedGraphEdgeEquiv : FullInducedGraphEdgeSource ≃ FullInducedGraphEdgeTarget := Equiv.sigmaCongrRight fun z => SimpleGraph.Iso.mapEdgeSet (SimpleGraph.induceUnivIso z.2)
noncomputable abbrev FullInducedGraphEdgeForward (x : FullInducedGraphEdgeSource) : FullInducedGraphEdgeTarget := FullInducedGraphEdgeEquiv x
noncomputable abbrev FullInducedGraphEdgeBackward (x : FullInducedGraphEdgeTarget) : FullInducedGraphEdgeSource := FullInducedGraphEdgeEquiv.symm x
abbrev ComplementEmbeddingBase : Type 1 := Σ X Y : Type, SimpleGraph X × SimpleGraph Y

/-- an embedding between two graphs -/
abbrev ComplementEmbeddingSource : Type _ := Σ z : ComplementEmbeddingBase, z.2.2.1.Embedding z.2.2.2
/-- an embedding between their complements -/
abbrev ComplementEmbeddingTarget : Type _ := Σ z : ComplementEmbeddingBase, SimpleGraph.Embedding z.2.2.1ᶜ z.2.2.2ᶜ
noncomputable abbrev ComplementEmbeddingEquiv : ComplementEmbeddingSource ≃ ComplementEmbeddingTarget := Equiv.sigmaCongrRight fun _ => SimpleGraph.Embedding.complEquiv
noncomputable abbrev ComplementEmbeddingForward (x : ComplementEmbeddingSource) : ComplementEmbeddingTarget := ComplementEmbeddingEquiv x
noncomputable abbrev ComplementEmbeddingBackward (x : ComplementEmbeddingTarget) : ComplementEmbeddingSource := ComplementEmbeddingEquiv.symm x
abbrev HasseDualEdgeBase : Type 1 := Σ X : Type, Preorder X

/-- an edge of the Hasse graph of the dual preorder -/
abbrev HasseDualEdgeSource : Type _ := Σ z : HasseDualEdgeBase, let _ := z.2; ↥(SimpleGraph.hasse (OrderDual z.1)).edgeSet
/-- an edge of the original Hasse graph -/
abbrev HasseDualEdgeTarget : Type _ := Σ z : HasseDualEdgeBase, let _ := z.2; ↥(SimpleGraph.hasse z.1).edgeSet
noncomputable abbrev HasseDualEdgeEquiv : HasseDualEdgeSource ≃ HasseDualEdgeTarget := Equiv.sigmaCongrRight fun z => let _ := z.2; SimpleGraph.Iso.mapEdgeSet (SimpleGraph.hasseDualIso (α := z.1))
noncomputable abbrev HasseDualEdgeForward (x : HasseDualEdgeSource) : HasseDualEdgeTarget := HasseDualEdgeEquiv x
noncomputable abbrev HasseDualEdgeBackward (x : HasseDualEdgeTarget) : HasseDualEdgeSource := HasseDualEdgeEquiv.symm x
abbrev FiniteGraphLabelsBase : Type 1 := Σ X : Type, SimpleGraph X × Fintype X

/-- an edge of a graph on a finite type -/
abbrev FiniteGraphLabelsSource : Type _ := Σ z : FiniteGraphLabelsBase, ↥z.2.1.edgeSet
/-- an edge on the corresponding finite ordinal -/
abbrev FiniteGraphLabelsTarget : Type _ := Σ z : FiniteGraphLabelsBase, let _ := z.2.2; ↥(z.2.1.overFin (n := Fintype.card z.1) rfl).edgeSet
noncomputable abbrev FiniteGraphLabelsEquiv : FiniteGraphLabelsSource ≃ FiniteGraphLabelsTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2; SimpleGraph.Iso.mapEdgeSet (z.2.1.overFinIso rfl)
noncomputable abbrev FiniteGraphLabelsForward (x : FiniteGraphLabelsSource) : FiniteGraphLabelsTarget := FiniteGraphLabelsEquiv x
noncomputable abbrev FiniteGraphLabelsBackward (x : FiniteGraphLabelsTarget) : FiniteGraphLabelsSource := FiniteGraphLabelsEquiv.symm x
/-- a graph and an ordered pair of adjacent vertices -/
abbrev GraphDartPoint : Type _ := Σ X : Type, Σ G : SimpleGraph X, G.Dart
/-- an unordered pair of vertices -/
abbrev GraphDartEdge : Type _ := Σ X : Type, Sym2 X
/-- a homomorphism and an oriented edge of its source -/
abbrev GraphDartMap : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Hom H × G.Dart
/-- a graph vertex and one of its neighbors -/
abbrev GraphNeighborDart : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ x : X, ↥(G.neighborSet x)
noncomputable abbrev ReverseGraphDart (d : GraphDartPoint) : GraphDartPoint := ⟨d.1, d.2.1, d.2.2.symm⟩
noncomputable abbrev UnderlyingDartEdge (d : GraphDartPoint) : GraphDartEdge := ⟨d.1, d.2.2.edge⟩
noncomputable abbrev TransportGraphDart (d : GraphDartMap) : GraphDartPoint := ⟨d.2.1, d.2.2.2.1, d.2.2.2.2.1.mapDart d.2.2.2.2.2⟩
noncomputable abbrev ReverseMappedDart (d : GraphDartMap) : GraphDartMap := ⟨d.1, d.2.1, d.2.2.1, d.2.2.2.1, d.2.2.2.2.1, d.2.2.2.2.2.symm⟩
noncomputable abbrev NeighborGraphDart (d : GraphNeighborDart) : GraphDartPoint := ⟨d.1, d.2.1, d.2.1.dartOfNeighborSet d.2.2.1 d.2.2.2⟩
abbrev LocallyRingedGlueMapBase : Type 1 := Σ J : Type, Σ _ : CategoryTheory.SmallCategory J, Σ F : CategoryTheory.Functor J AlgebraicGeometry.Scheme.{0}, PLift (Quiver.IsThin J) × PLift (∀ {i j : J} (f : Quiver.Hom i j), AlgebraicGeometry.IsOpenImmersion (F.map f)) × PLift (F.comp AlgebraicGeometry.Scheme.forget).IsLocallyDirected × AlgebraicGeometry.LocallyRingedSpace.{0}

/-- a map of locally ringed spaces from the gluing of a thin locally directed diagram of open immersions -/
abbrev LocallyRingedGlueMapSource : Type _ := Σ z : LocallyRingedGlueMapBase, let _ := z.2.1; let F := z.2.2.1; let _ := z.2.2.2.1.down; let _ : ∀ {i j : z.1} (f : Quiver.Hom i j), AlgebraicGeometry.IsOpenImmersion (F.map f) := z.2.2.2.2.1.down; let _ := z.2.2.2.2.2.1.down; Quiver.Hom (AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace.obj (AlgebraicGeometry.Scheme.IsLocallyDirected.cocone F).pt) z.2.2.2.2.2.2
/-- a compatible family of maps from the pieces to the same locally ringed space -/
abbrev LocallyRingedGlueMapTarget : Type _ := Σ z : LocallyRingedGlueMapBase, let _ := z.2.1; let F := z.2.2.1; let _ := z.2.2.2.1.down; let _ : ∀ {i j : z.1} (f : Quiver.Hom i j), AlgebraicGeometry.IsOpenImmersion (F.map f) := z.2.2.2.2.1.down; let _ := z.2.2.2.2.2.1.down; Quiver.Hom (F.comp AlgebraicGeometry.Scheme.forgetToLocallyRingedSpace) ((CategoryTheory.Functor.const z.1).obj z.2.2.2.2.2.2)
noncomputable abbrev LocallyRingedGlueMapEquiv : LocallyRingedGlueMapSource ≃ LocallyRingedGlueMapTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.1; let F := z.2.2.1; let _ := z.2.2.2.1.down; let _ : ∀ {i j : z.1} (f : Quiver.Hom i j), AlgebraicGeometry.IsOpenImmersion (F.map f) := z.2.2.2.2.1.down; let _ := z.2.2.2.2.2.1.down; (AlgebraicGeometry.Scheme.IsLocallyDirected.isColimitForgetToLocallyRingedSpace F).homEquiv
noncomputable abbrev LocallyRingedGlueMapForward (x : LocallyRingedGlueMapSource) : LocallyRingedGlueMapTarget := LocallyRingedGlueMapEquiv x
noncomputable abbrev LocallyRingedGlueMapBackward (x : LocallyRingedGlueMapTarget) : LocallyRingedGlueMapSource := LocallyRingedGlueMapEquiv.symm x
/-- a graph component with a chosen vertex -/
abbrev ComponentInclusionTest : Type _ := Σ X : Type, Σ G : SimpleGraph X, Σ C : G.ConnectedComponent, ↥C.supp
noncomputable abbrev ComponentInclusionTestProperty (x : ComponentInclusionTest) : Prop := by
  rcases x with ⟨X, G, C, x⟩
  exact C.toSimpleGraph_hom x = x.1
/-- a graph with a chosen vertex -/
abbrev ComponentGlueTest : Type _ := Σ X : Type, Σ _G : SimpleGraph X, X
noncomputable abbrev ComponentGlueTestProperty (x : ComponentGlueTest) : Prop := by
  rcases x with ⟨X, G, x⟩
  exact SimpleGraph.homOfConnectedComponents G (fun C => (C.toSimpleGraph_hom : C.toSimpleGraph.Hom G)) x = x
/-- a graph isomorphism with a chosen source vertex -/
abbrev ComponentTransportTest : Type _ := Σ X Y : Type, Σ G : SimpleGraph X, Σ H : SimpleGraph Y, G.Iso H × X
noncomputable abbrev ComponentTransportTestProperty (x : ComponentTransportTest) : Prop := by
  rcases x with ⟨X, Y, G, H, f, x⟩
  exact SimpleGraph.ConnectedComponent.map f.toHom (G.connectedComponentMk x) = H.connectedComponentMk (f x)
abbrev InducedRepArrowBase : Type 1 := Σ R : CommRingCat.{0}, Σ G H : GrpCat.{0}, (G →* H) × Rep.{0} R G × Rep.{0} R H

/-- an intertwiner from the induced representation -/
abbrev InducedRepArrowSource : Type _ := Σ z : InducedRepArrowBase, Quiver.Hom (Rep.ind z.2.2.2.1 z.2.2.2.2.1) z.2.2.2.2.2
/-- an intertwiner to the restricted representation -/
abbrev InducedRepArrowTarget : Type _ := Σ z : InducedRepArrowBase, Quiver.Hom z.2.2.2.2.1 ((Rep.resFunctor z.2.2.2.1).obj z.2.2.2.2.2)
noncomputable abbrev InducedRepArrowEquiv : InducedRepArrowSource ≃ InducedRepArrowTarget := Equiv.sigmaCongrRight fun z => (Rep.indResAdjunction z.1 z.2.2.2.1).homEquiv z.2.2.2.2.1 z.2.2.2.2.2
noncomputable abbrev InducedRepArrowForward (x : InducedRepArrowSource) : InducedRepArrowTarget := InducedRepArrowEquiv x
noncomputable abbrev InducedRepArrowBackward (x : InducedRepArrowTarget) : InducedRepArrowSource := InducedRepArrowEquiv.symm x
abbrev CoinducedRepArrowBase : Type 1 := Σ R : CommRingCat.{0}, Σ G H : GrpCat.{0}, (G →* H) × Rep.{0} R G × Rep.{0} R H

/-- an intertwiner from the restricted representation -/
abbrev CoinducedRepArrowSource : Type _ := Σ z : CoinducedRepArrowBase, Quiver.Hom ((Rep.resFunctor z.2.2.2.1).obj z.2.2.2.2.2) z.2.2.2.2.1
/-- an intertwiner to the coinduced representation -/
abbrev CoinducedRepArrowTarget : Type _ := Σ z : CoinducedRepArrowBase, Quiver.Hom z.2.2.2.2.2 (Rep.coind z.2.2.2.1 z.2.2.2.2.1)
noncomputable abbrev CoinducedRepArrowEquiv : CoinducedRepArrowSource ≃ CoinducedRepArrowTarget := Equiv.sigmaCongrRight fun z => (Rep.resCoindAdjunction z.1 z.2.2.2.1).homEquiv z.2.2.2.2.2 z.2.2.2.2.1
noncomputable abbrev CoinducedRepArrowForward (x : CoinducedRepArrowSource) : CoinducedRepArrowTarget := CoinducedRepArrowEquiv x
noncomputable abbrev CoinducedRepArrowBackward (x : CoinducedRepArrowTarget) : CoinducedRepArrowSource := CoinducedRepArrowEquiv.symm x
abbrev InvariantsHomBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × ModuleCat.{0} R

/-- an intertwiner from a trivial representation -/
abbrev InvariantsHomSource : Type _ := Σ z : InvariantsHomBase, Quiver.Hom ((Rep.trivialFunctor z.1 z.2.1).obj z.2.2.2) z.2.2.1
/-- a linear map into the invariant submodule -/
abbrev InvariantsHomTarget : Type _ := Σ z : InvariantsHomBase, Quiver.Hom z.2.2.2 ((Rep.invariantsFunctor z.1 z.2.1).obj z.2.2.1)
noncomputable abbrev InvariantsHomEquiv : InvariantsHomSource ≃ InvariantsHomTarget := Equiv.sigmaCongrRight fun z => (Rep.invariantsAdjunction z.1 z.2.1).homEquiv z.2.2.2 z.2.2.1
noncomputable abbrev InvariantsHomForward (x : InvariantsHomSource) : InvariantsHomTarget := InvariantsHomEquiv x
noncomputable abbrev InvariantsHomBackward (x : InvariantsHomTarget) : InvariantsHomSource := InvariantsHomEquiv.symm x
abbrev CoinvariantsHomBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × ModuleCat.{0} R

/-- a map from the module of coinvariants -/
abbrev CoinvariantsHomSource : Type _ := Σ z : CoinvariantsHomBase, Quiver.Hom ((Rep.coinvariantsFunctor z.1 z.2.1).obj z.2.2.1) z.2.2.2
/-- an intertwiner into a trivial representation -/
abbrev CoinvariantsHomTarget : Type _ := Σ z : CoinvariantsHomBase, Quiver.Hom z.2.2.1 ((Rep.trivialFunctor z.1 z.2.1).obj z.2.2.2)
noncomputable abbrev CoinvariantsHomEquiv : CoinvariantsHomSource ≃ CoinvariantsHomTarget := Equiv.sigmaCongrRight fun z => (Rep.coinvariantsAdjunction z.1 z.2.1).homEquiv z.2.2.1 z.2.2.2
noncomputable abbrev CoinvariantsHomForward (x : CoinvariantsHomSource) : CoinvariantsHomTarget := CoinvariantsHomEquiv x
noncomputable abbrev CoinvariantsHomBackward (x : CoinvariantsHomTarget) : CoinvariantsHomSource := CoinvariantsHomEquiv.symm x
abbrev FiniteIndexInductionBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ S : Subgroup G, PLift S.FiniteIndex × Rep.{0} R S

/-- a vector in the representation induced from a finite index subgroup -/
abbrev FiniteIndexInductionSource : Type _ := Σ z : FiniteIndexInductionBase, ↥(Rep.ind z.2.2.1.subtype z.2.2.2.2)
/-- a vector in the corresponding coinduced representation -/
abbrev FiniteIndexInductionTarget : Type _ := Σ z : FiniteIndexInductionBase, ↥(Rep.coind z.2.2.1.subtype z.2.2.2.2)
noncomputable abbrev FiniteIndexInductionEquiv : FiniteIndexInductionSource ≃ FiniteIndexInductionTarget := Equiv.sigmaCongrRight fun z => by
  classical
  let _ := z.2.2.2.1.down
  exact ((CategoryTheory.forget _).mapIso (Rep.indCoindIso (S := z.2.2.1) z.2.2.2.2)).toEquiv
noncomputable abbrev FiniteIndexInductionForward (x : FiniteIndexInductionSource) : FiniteIndexInductionTarget := FiniteIndexInductionEquiv x
noncomputable abbrev FiniteIndexInductionBackward (x : FiniteIndexInductionTarget) : FiniteIndexInductionSource := FiniteIndexInductionEquiv.symm x
abbrev RepActionTransferBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × Rep.{0} R G

/-- a morphism of representations -/
abbrev RepActionTransferSource : Type _ := Σ z : RepActionTransferBase, Quiver.Hom z.2.2.1 z.2.2.2
/-- a morphism of the corresponding actions on modules -/
abbrev RepActionTransferTarget : Type _ := Σ z : RepActionTransferBase, Quiver.Hom ((Rep.RepToAction z.1 z.2.1).obj z.2.2.1) ((Rep.RepToAction z.1 z.2.1).obj z.2.2.2)
noncomputable abbrev RepActionTransferEquiv : RepActionTransferSource ≃ RepActionTransferTarget := Equiv.sigmaCongrRight fun z => (Rep.repIsoAction z.1 z.2.1).fullyFaithfulFunctor.homEquiv
noncomputable abbrev RepActionTransferForward (x : RepActionTransferSource) : RepActionTransferTarget := RepActionTransferEquiv x
noncomputable abbrev RepActionTransferBackward (x : RepActionTransferTarget) : RepActionTransferSource := RepActionTransferEquiv.symm x
abbrev ActionRepReturnBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Action (ModuleCat.{0} R) G

/-- an endomorphism of an action reconstructed via representations -/
abbrev ActionRepReturnSource : Type _ := Σ z : ActionRepReturnBase, Quiver.Hom ((Rep.RepToAction z.1 z.2.1).obj ((Rep.ActionToRep z.1 z.2.1).obj z.2.2)) ((Rep.RepToAction z.1 z.2.1).obj ((Rep.ActionToRep z.1 z.2.1).obj z.2.2))
/-- an endomorphism of the original action -/
abbrev ActionRepReturnTarget : Type _ := Σ z : ActionRepReturnBase, Quiver.Hom z.2.2 z.2.2
noncomputable abbrev ActionRepReturnEquiv : ActionRepReturnSource ≃ ActionRepReturnTarget := Equiv.sigmaCongrRight fun z => (Rep.RepToAction_ActionToRep z.1 z.2.1 z.2.2).homCongr (Rep.RepToAction_ActionToRep z.1 z.2.1 z.2.2)
noncomputable abbrev ActionRepReturnForward (x : ActionRepReturnSource) : ActionRepReturnTarget := ActionRepReturnEquiv x
noncomputable abbrev ActionRepReturnBackward (x : ActionRepReturnTarget) : ActionRepReturnSource := ActionRepReturnEquiv.symm x
abbrev ActionUnderlyingBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G

/-- a vector in a representation -/
abbrev ActionUnderlyingSource : Type _ := Σ z : ActionUnderlyingBase, ↥z.2.2
/-- a vector in the associated module with action -/
abbrev ActionUnderlyingTarget : Type _ := Σ z : ActionUnderlyingBase, ↥((Rep.RepToAction z.1 z.2.1).obj z.2.2).V
noncomputable abbrev ActionUnderlyingEquiv : ActionUnderlyingSource ≃ ActionUnderlyingTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso ((Rep.forgetNatIsoActionForget z.1 z.2.1).app z.2.2)).toEquiv
noncomputable abbrev ActionUnderlyingForward (x : ActionUnderlyingSource) : ActionUnderlyingTarget := ActionUnderlyingEquiv x
noncomputable abbrev ActionUnderlyingBackward (x : ActionUnderlyingTarget) : ActionUnderlyingSource := ActionUnderlyingEquiv.symm x
abbrev FreeRepresentationTransferBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Type × Rep.{0} R G

/-- a map from the free representation -/
abbrev FreeRepresentationTransferSource : Type _ := Σ z : FreeRepresentationTransferBase, Quiver.Hom (Rep.free z.1 z.2.1 z.2.2.1) z.2.2.2
/-- a choice of vector for every generator -/
abbrev FreeRepresentationTransferTarget : Type _ := Σ z : FreeRepresentationTransferBase, z.2.2.1 → ↥z.2.2.2
noncomputable abbrev FreeRepresentationTransferEquiv : FreeRepresentationTransferSource ≃ FreeRepresentationTransferTarget := Equiv.sigmaCongrRight fun z => (Rep.freeLiftLEquiv z.1 z.2.1 z.2.2.1 z.2.2.2).toEquiv
noncomputable abbrev FreeRepresentationTransferForward (x : FreeRepresentationTransferSource) : FreeRepresentationTransferTarget := FreeRepresentationTransferEquiv x
noncomputable abbrev FreeRepresentationTransferBackward (x : FreeRepresentationTransferTarget) : FreeRepresentationTransferSource := FreeRepresentationTransferEquiv.symm x
abbrev LinearizationTransferBase : Type 1 := CommRingCat.{0} × GrpCat.{0} × Type

/-- a vector in the linearization of a trivial action -/
abbrev LinearizationTransferSource : Type _ := Σ z : LinearizationTransferBase, ↥((Rep.linearization z.1 z.2.1).obj (Action.trivial z.2.1 z.2.2))
/-- a finitely supported family of coefficients -/
abbrev LinearizationTransferTarget : Type _ := Σ z : LinearizationTransferBase, MonoidAlgebra z.1 z.2.2
noncomputable abbrev LinearizationTransferEquiv : LinearizationTransferSource ≃ LinearizationTransferTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (Rep.linearizationTrivialIso z.1 z.2.1 z.2.2)).toEquiv
noncomputable abbrev LinearizationTransferForward (x : LinearizationTransferSource) : LinearizationTransferTarget := LinearizationTransferEquiv x
noncomputable abbrev LinearizationTransferBackward (x : LinearizationTransferTarget) : LinearizationTransferSource := LinearizationTransferEquiv.symm x
abbrev MonoidAlgebraTransferBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × Rep.{0} R G

/-- an intertwiner of group representations -/
abbrev MonoidAlgebraTransferSource : Type _ := Σ z : MonoidAlgebraTransferBase, Quiver.Hom z.2.2.1 z.2.2.2
/-- a linear map over the group algebra -/
abbrev MonoidAlgebraTransferTarget : Type _ := Σ z : MonoidAlgebraTransferBase, Quiver.Hom (Rep.toModuleMonoidAlgebra.obj z.2.2.1) (Rep.toModuleMonoidAlgebra.obj z.2.2.2)
noncomputable abbrev MonoidAlgebraTransferEquiv : MonoidAlgebraTransferSource ≃ MonoidAlgebraTransferTarget := Equiv.sigmaCongrRight fun z => (Rep.equivalenceModuleMonoidAlgebra (k := z.1) (G := z.2.1)).fullyFaithfulFunctor.homEquiv
noncomputable abbrev MonoidAlgebraTransferForward (x : MonoidAlgebraTransferSource) : MonoidAlgebraTransferTarget := MonoidAlgebraTransferEquiv x
noncomputable abbrev MonoidAlgebraTransferBackward (x : MonoidAlgebraTransferTarget) : MonoidAlgebraTransferSource := MonoidAlgebraTransferEquiv.symm x
abbrev MonoidAlgebraReturnBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, ModuleCat.{0} (MonoidAlgebra R G)

/-- a vector after converting a group algebra module to a representation and back -/
abbrev MonoidAlgebraReturnSource : Type _ := Σ z : MonoidAlgebraReturnBase, ↥(Rep.toModuleMonoidAlgebra.obj (Rep.ofModuleMonoidAlgebra.obj z.2.2))
/-- a vector in the original group algebra module -/
abbrev MonoidAlgebraReturnTarget : Type _ := Σ z : MonoidAlgebraReturnBase, ↥z.2.2
noncomputable abbrev MonoidAlgebraReturnEquiv : MonoidAlgebraReturnSource ≃ MonoidAlgebraReturnTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (Rep.counitIso z.2.2)).toEquiv
noncomputable abbrev MonoidAlgebraReturnForward (x : MonoidAlgebraReturnSource) : MonoidAlgebraReturnTarget := MonoidAlgebraReturnEquiv x
noncomputable abbrev MonoidAlgebraReturnBackward (x : MonoidAlgebraReturnTarget) : MonoidAlgebraReturnSource := MonoidAlgebraReturnEquiv.symm x
/-- a generator set and group element over a commutative ring -/
abbrev FreeRepAt : Type _ := Σ _R : CommRingCat.{0}, Σ G : GrpCat.{0}, Type × G
noncomputable abbrev FreeRepAtProperty (x : FreeRepAt) : Prop := by
  rcases x with ⟨R, G, X, g⟩
  exact (Rep.free R G X).ρ g = Representation.free R G X g
/-- a representation, an indexing type and a group element -/
abbrev PointwiseRepAt : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × Type × G
noncomputable abbrev PointwiseRepAtProperty (x : PointwiseRepAt) : Prop := by
  rcases x with ⟨R, G, V, X, g⟩
  exact (Rep.finsupp X V).ρ g = Representation.finsupp V.ρ X g
/-- an intertwiner with a marked vector -/
abbrev IntertwinerAt : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ V W : Rep.{0} R G, Quiver.Hom V W × ↥V
noncomputable abbrev IntertwinerAtProperty (x : IntertwinerAt) : Prop := by
  rcases x with ⟨R, G, V, W, f, x⟩
  exact Rep.Hom.toModuleCatHom f x = f.hom x
abbrev InducedCoinvariantBase : Type 1 := Σ R : CommRingCat.{0}, Σ G H : GrpCat.{0}, (G →* H) × Rep.{0} R G × Rep.{0} R H

/-- a coinvariant for a tensor product whose first factor is induced -/
abbrev InducedCoinvariantSource : Type _ := Σ z : InducedCoinvariantBase, ↥(((Rep.coinvariantsTensor z.1 z.2.2.1).obj (Rep.ind z.2.2.2.1 z.2.2.2.2.1)).obj z.2.2.2.2.2)
/-- a coinvariant for the tensor product with restricted second factor -/
abbrev InducedCoinvariantTarget : Type _ := Σ z : InducedCoinvariantBase, ↥(((Rep.coinvariantsTensor z.1 z.2.1).obj z.2.2.2.2.1).obj (Rep.res z.2.2.2.1 z.2.2.2.2.2))
noncomputable abbrev InducedCoinvariantEquiv : InducedCoinvariantSource ≃ InducedCoinvariantTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso (Rep.coinvariantsTensorIndIso z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2)).toEquiv
noncomputable abbrev InducedCoinvariantForward (x : InducedCoinvariantSource) : InducedCoinvariantTarget := InducedCoinvariantEquiv x
noncomputable abbrev InducedCoinvariantBackward (x : InducedCoinvariantTarget) : InducedCoinvariantSource := InducedCoinvariantEquiv.symm x
abbrev FreeCoinvariantBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × Type

/-- a tensor coinvariant with a free second factor -/
abbrev FreeCoinvariantSource : Type _ := Σ z : FreeCoinvariantBase, ↥(((Rep.coinvariantsTensor z.1 z.2.1).obj z.2.2.1).obj (Rep.free z.1 z.2.1 z.2.2.2))
/-- a finitely supported family of vectors -/
abbrev FreeCoinvariantTarget : Type _ := Σ z : FreeCoinvariantBase, Finsupp z.2.2.2 z.2.2.1
noncomputable abbrev FreeCoinvariantEquiv : FreeCoinvariantSource ≃ FreeCoinvariantTarget := Equiv.sigmaCongrRight fun z => by
  classical
  exact (Rep.coinvariantsTensorFreeLEquiv z.2.2.1 z.2.2.2).toEquiv
noncomputable abbrev FreeCoinvariantForward (x : FreeCoinvariantSource) : FreeCoinvariantTarget := FreeCoinvariantEquiv x
noncomputable abbrev FreeCoinvariantBackward (x : FreeCoinvariantTarget) : FreeCoinvariantSource := FreeCoinvariantEquiv.symm x
/-- a representation morphism and the two projections to coinvariants -/
abbrev CoinvariantNaturalityInput : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ V W : Rep.{0} R G, Quiver.Hom V W
noncomputable abbrev CoinvariantNaturalityInputProperty (x : CoinvariantNaturalityInput) : Prop := by
  rcases x with ⟨R, G, V, W, f⟩
  exact CategoryTheory.CategoryStruct.comp (Rep.Hom.toModuleCatHom f) ((Rep.coinvariantsMk R G).app W) = CategoryTheory.CategoryStruct.comp ((Rep.coinvariantsMk R G).app V) ((Rep.coinvariantsFunctor R G).map f)
/-- a group homomorphism, a representation of its source and a morphism of representations of its target -/
abbrev InducedTensorSquare : Type _ := Σ R : CommRingCat.{0}, Σ G H : GrpCat.{0}, Σ B C : Rep.{0} R H, (G →* H) × Rep.{0} R G × Quiver.Hom B C
noncomputable abbrev InducedTensorSquareProperty (x : InducedTensorSquare) : Prop := by
  rcases x with ⟨R, G, H, B, C, φ, V, f⟩
  exact let i := Rep.coinvariantsTensorIndNatIso φ V; CategoryTheory.CategoryStruct.comp (((Rep.coinvariantsTensor R H).obj (Rep.ind φ V)).map f) (i.hom.app C) = CategoryTheory.CategoryStruct.comp (i.hom.app B) (((Rep.coinvariantsTensor R G).obj V).map ((Rep.resFunctor φ).map f))
/-- a finitely supported group chain of degree one with coefficients in an additive group with a distributive action -/
abbrev GroupChainOne : Type _ := Σ G : GrpCat.{0}, Σ A : AddCommGrpCat.{0}, DistribMulAction G A × Finsupp G A
noncomputable abbrev GroupChainOneCycle (x : GroupChainOne) : Prop := by
  rcases x with ⟨G, A, a, x⟩
  exact groupHomology.IsCycle₁ x
noncomputable abbrev GroupChainOneBoundary (x : GroupChainOne) : Prop := by
  rcases x with ⟨G, A, a, x⟩
  exact groupHomology.IsBoundary₁ x
/-- a finitely supported group chain of degree two with coefficients in an additive group with a distributive action -/
abbrev GroupChainTwo : Type _ := Σ G : GrpCat.{0}, Σ A : AddCommGrpCat.{0}, DistribMulAction G A × Finsupp (G × G) A
noncomputable abbrev GroupChainTwoCycle (x : GroupChainTwo) : Prop := by
  rcases x with ⟨G, A, a, x⟩
  exact groupHomology.IsCycle₂ x
noncomputable abbrev GroupChainTwoBoundary (x : GroupChainTwo) : Prop := by
  rcases x with ⟨G, A, a, x⟩
  exact groupHomology.IsBoundary₂ x
abbrev TrivialOneCycleBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ V : Rep.{0} R G, PLift V.IsTrivial

/-- a one-cycle for a representation with trivial action -/
abbrev TrivialOneCycleSource : Type _ := Σ z : TrivialOneCycleBase, ↥(groupHomology.cycles₁ z.2.2.1)
/-- a finitely supported one-chain -/
abbrev TrivialOneCycleTarget : Type _ := Σ z : TrivialOneCycleBase, Finsupp z.2.1 z.2.2.1
noncomputable abbrev TrivialOneCycleEquiv : TrivialOneCycleSource ≃ TrivialOneCycleTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.down; ((CategoryTheory.forget _).mapIso (groupHomology.cycles₁IsoOfIsTrivial z.2.2.1)).toEquiv
noncomputable abbrev TrivialOneCycleForward (x : TrivialOneCycleSource) : TrivialOneCycleTarget := TrivialOneCycleEquiv x
noncomputable abbrev TrivialOneCycleBackward (x : TrivialOneCycleTarget) : TrivialOneCycleSource := TrivialOneCycleEquiv.symm x
abbrev TrivialOneCocycleBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ V : Rep.{0} R G, PLift V.IsTrivial

/-- a one-cocycle for trivial coefficients -/
abbrev TrivialOneCocycleSource : Type _ := Σ z : TrivialOneCocycleBase, ↥(groupCohomology.cocycles₁ z.2.2.1)
/-- an additive homomorphism from the group written additively -/
abbrev TrivialOneCocycleTarget : Type _ := Σ z : TrivialOneCocycleBase, AddMonoidHom (Additive z.2.1) z.2.2.1
noncomputable abbrev TrivialOneCocycleEquiv : TrivialOneCocycleSource ≃ TrivialOneCocycleTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.down; ((CategoryTheory.forget _).mapIso (groupCohomology.cocycles₁IsoOfIsTrivial z.2.2.1)).toEquiv
noncomputable abbrev TrivialOneCocycleForward (x : TrivialOneCocycleSource) : TrivialOneCocycleTarget := TrivialOneCocycleEquiv x
noncomputable abbrev TrivialOneCocycleBackward (x : TrivialOneCocycleTarget) : TrivialOneCocycleSource := TrivialOneCocycleEquiv.symm x
abbrev TrivialFirstCohomologyBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ V : Rep.{0} R G, PLift V.IsTrivial

/-- a first cohomology class with trivial action -/
abbrev TrivialFirstCohomologySource : Type _ := Σ z : TrivialFirstCohomologyBase, ↥(groupCohomology.H1 z.2.2.1)
/-- a homomorphism to the additive coefficient group -/
abbrev TrivialFirstCohomologyTarget : Type _ := Σ z : TrivialFirstCohomologyBase, AddMonoidHom (Additive z.2.1) z.2.2.1
noncomputable abbrev TrivialFirstCohomologyEquiv : TrivialFirstCohomologySource ≃ TrivialFirstCohomologyTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.down; ((CategoryTheory.forget _).mapIso (groupCohomology.H1IsoOfIsTrivial z.2.2.1)).toEquiv
noncomputable abbrev TrivialFirstCohomologyForward (x : TrivialFirstCohomologySource) : TrivialFirstCohomologyTarget := TrivialFirstCohomologyEquiv x
noncomputable abbrev TrivialFirstCohomologyBackward (x : TrivialFirstCohomologyTarget) : TrivialFirstCohomologySource := TrivialFirstCohomologyEquiv.symm x
/-- a zero-boundary for a distributive group action -/
abbrev ZeroBoundaryInput : Type _ := Σ G : GrpCat.{0}, Σ A : AddCommGrpCat.{0}, Σ _ : DistribMulAction G A, Σ x : A, PLift (groupHomology.IsBoundary₀ G x)
noncomputable abbrev ZeroBoundaryInputProperty (x : ZeroBoundaryInput) : Prop := by
  rcases x with ⟨G, A, a, x, ⟨h⟩⟩
  exact (groupHomology.coinvariantsKerOfIsBoundary₀ (G := G) (k := ℤ) x h).1 = x
/-- a boundary for a distributive group action -/
abbrev HigherBoundaryInputOne : Type _ := Σ G : GrpCat.{0}, Σ A : AddCommGrpCat.{0}, Σ _ : DistribMulAction G A, Σ x : Finsupp G A, PLift (groupHomology.IsBoundary₁ x)
noncomputable abbrev HigherBoundaryInputOneProperty (x : HigherBoundaryInputOne) : Prop := by
  rcases x with ⟨G, A, a, x, ⟨h⟩⟩
  exact (groupHomology.boundariesOfIsBoundary₁ (k := ℤ) x h).1 = x
/-- a boundary for a distributive group action -/
abbrev HigherBoundaryInputTwo : Type _ := Σ G : GrpCat.{0}, Σ A : AddCommGrpCat.{0}, Σ _ : DistribMulAction G A, Σ x : Finsupp (G × G) A, PLift (groupHomology.IsBoundary₂ x)
noncomputable abbrev HigherBoundaryInputTwoProperty (x : HigherBoundaryInputTwo) : Prop := by
  rcases x with ⟨G, A, a, x, ⟨h⟩⟩
  exact (groupHomology.boundariesOfIsBoundary₂ (k := ℤ) x h).1 = x
abbrev BarChainGroupBase : Type 1 := CommRingCat.{0} × GrpCat.{0} × ℕ

/-- a vector in a specified degree of the bar resolution -/
abbrev BarChainGroupSource : Type _ := Σ z : BarChainGroupBase, ↥((Rep.barComplex z.1 z.2.1).X z.2.2)
/-- a vector of the same degree in the standard resolution -/
abbrev BarChainGroupTarget : Type _ := Σ z : BarChainGroupBase, ↥((Rep.standardComplex z.1 z.2.1).X z.2.2)
noncomputable abbrev BarChainGroupEquiv : BarChainGroupSource ≃ BarChainGroupTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso ((HomologicalComplex.eval _ _ z.2.2).mapIso (Rep.barComplex.isoStandardComplex z.1 z.2.1))).toEquiv
noncomputable abbrev BarChainGroupForward (x : BarChainGroupSource) : BarChainGroupTarget := BarChainGroupEquiv x
noncomputable abbrev BarChainGroupBackward (x : BarChainGroupTarget) : BarChainGroupSource := BarChainGroupEquiv.symm x
abbrev InhomogeneousChainGroupBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × ℕ

/-- a chain in the inhomogeneous group complex -/
abbrev InhomogeneousChainGroupSource : Type _ := Σ z : InhomogeneousChainGroupBase, ↥((groupHomology.inhomogeneousChains z.2.2.1).X z.2.2.2)
/-- a chain in the complex obtained by tensoring the bar resolution and taking coinvariants -/
abbrev InhomogeneousChainGroupTarget : Type _ := Σ z : InhomogeneousChainGroupBase, ↥(((Rep.barComplex z.1 z.2.1).coinvariantsTensorObj z.2.2.1).X z.2.2.2)
noncomputable abbrev InhomogeneousChainGroupEquiv : InhomogeneousChainGroupSource ≃ InhomogeneousChainGroupTarget := Equiv.sigmaCongrRight fun z => by
  classical
  exact ((CategoryTheory.forget _).mapIso ((HomologicalComplex.eval _ _ z.2.2.2).mapIso (groupHomology.inhomogeneousChainsIso z.2.2.1))).toEquiv
noncomputable abbrev InhomogeneousChainGroupForward (x : InhomogeneousChainGroupSource) : InhomogeneousChainGroupTarget := InhomogeneousChainGroupEquiv x
noncomputable abbrev InhomogeneousChainGroupBackward (x : InhomogeneousChainGroupTarget) : InhomogeneousChainGroupSource := InhomogeneousChainGroupEquiv.symm x
/-- the canonical projections to homology and cohomology for a representation over a commutative ring -/
abbrev GroupCoefficientModule : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G
noncomputable abbrev HomologyProjection0Test (x : GroupCoefficientModule) : Prop := Function.Surjective (groupHomology.H0π x.2.2)
noncomputable abbrev HomologyProjection1Test (x : GroupCoefficientModule) : Prop := Function.Surjective (groupHomology.H1π x.2.2)
noncomputable abbrev HomologyProjection2Test (x : GroupCoefficientModule) : Prop := Function.Surjective (groupHomology.H2π x.2.2)
noncomputable abbrev CohomologyProjection1Test (x : GroupCoefficientModule) : Prop := Function.Surjective (groupCohomology.H1π x.2.2)
noncomputable abbrev CohomologyProjection2Test (x : GroupCoefficientModule) : Prop := Function.Surjective (groupCohomology.H2π x.2.2)
abbrev BarCohomologyComparisonBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × ℕ

/-- a cohomology class computed with the standard resolution -/
abbrev BarCohomologyComparisonSource : Type _ := Σ z : BarCohomologyComparisonBase, ↥(((Rep.standardComplex z.1 z.2.1).linearYonedaObj z.1 z.2.2.1).homology z.2.2.2)
/-- the corresponding class computed with the bar resolution -/
abbrev BarCohomologyComparisonTarget : Type _ := Σ z : BarCohomologyComparisonBase, ↥(((Rep.barComplex z.1 z.2.1).linearYonedaObj z.1 z.2.2.1).homology z.2.2.2)
noncomputable abbrev BarCohomologyComparisonEquiv : BarCohomologyComparisonSource ≃ BarCohomologyComparisonTarget := Equiv.sigmaCongrRight fun z => ((CategoryTheory.forget _).mapIso ((Rep.standardResolution.extIso z.1 z.2.1 z.2.2.1 z.2.2.2).symm.trans (Rep.barResolution.extIso z.1 z.2.1 z.2.2.1 z.2.2.2))).toEquiv
noncomputable abbrev BarCohomologyComparisonForward (x : BarCohomologyComparisonSource) : BarCohomologyComparisonTarget := BarCohomologyComparisonEquiv x
noncomputable abbrev BarCohomologyComparisonBackward (x : BarCohomologyComparisonTarget) : BarCohomologyComparisonSource := BarCohomologyComparisonEquiv.symm x
abbrev GroupTorComparisonBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × ℕ

/-- a group homology class in a specified degree -/
abbrev GroupTorComparisonSource : Type _ := Σ z : GroupTorComparisonBase, ↥(groupHomology z.2.2.1 z.2.2.2)
/-- a Tor class with the trivial coefficient ring in the second argument -/
abbrev GroupTorComparisonTarget : Type _ := Σ z : GroupTorComparisonBase, ↥(((Rep.Tor z.1 z.2.1 z.2.2.2).obj z.2.2.1).obj (Rep.trivial z.1 z.2.1 z.1))
noncomputable abbrev GroupTorComparisonEquiv : GroupTorComparisonSource ≃ GroupTorComparisonTarget := Equiv.sigmaCongrRight fun z => by
  classical
  exact ((CategoryTheory.forget _).mapIso (groupHomologyIsoTor z.2.2.1 z.2.2.2)).toEquiv
noncomputable abbrev GroupTorComparisonForward (x : GroupTorComparisonSource) : GroupTorComparisonTarget := GroupTorComparisonEquiv x
noncomputable abbrev GroupTorComparisonBackward (x : GroupTorComparisonTarget) : GroupTorComparisonSource := GroupTorComparisonEquiv.symm x
/-- a group representation with its identity intertwiner -/
abbrev groupHomologyIdentity : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G
noncomputable abbrev groupHomologyIdentityProperty (x : groupHomologyIdentity) : Prop := by
  rcases x with ⟨R, G, V⟩
  exact groupHomology.chainsMap (MonoidHom.id G) (CategoryTheory.CategoryStruct.id V) = CategoryTheory.CategoryStruct.id (groupHomology.chainsFunctor R G |>.obj V)
/-- a group representation with its identity intertwiner -/
abbrev groupCohomologyIdentity : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G
noncomputable abbrev groupCohomologyIdentityProperty (x : groupCohomologyIdentity) : Prop := by
  rcases x with ⟨R, G, V⟩
  exact groupCohomology.cochainsMap (MonoidHom.id G) (CategoryTheory.CategoryStruct.id V) = CategoryTheory.CategoryStruct.id (groupCohomology.cochainsFunctor R G |>.obj V)
/-- a group homomorphism, compatible coefficient map and degree -/
abbrev groupHomologyNaturality : Type _ := Σ R : CommRingCat.{0}, Σ G H : GrpCat.{0}, Σ f : G →* H, Σ A : Rep.{0} R G, Σ B : Rep.{0} R H, Quiver.Hom A (Rep.res f B) × ℕ
noncomputable abbrev groupHomologyNaturalityProperty (x : groupHomologyNaturality) : Prop := by
  rcases x with ⟨R, G, H, f, A, B, φ, n⟩
  exact CategoryTheory.CategoryStruct.comp (groupHomology.π A n) (groupHomology.map f φ n) = CategoryTheory.CategoryStruct.comp (groupHomology.cyclesMap f φ n) (groupHomology.π B n)
/-- a group homomorphism, compatible coefficient map and degree -/
abbrev groupCohomologyNaturality : Type _ := Σ R : CommRingCat.{0}, Σ G H : GrpCat.{0}, Σ f : G →* H, Σ A : Rep.{0} R H, Σ B : Rep.{0} R G, Quiver.Hom (Rep.res f A) B × ℕ
noncomputable abbrev groupCohomologyNaturalityProperty (x : groupCohomologyNaturality) : Prop := by
  rcases x with ⟨R, G, H, f, A, B, φ, n⟩
  exact CategoryTheory.CategoryStruct.comp (groupCohomology.π A n) (groupCohomology.map f φ n) = CategoryTheory.CategoryStruct.comp (groupCohomology.cocyclesMap f φ n) (groupCohomology.π B n)
abbrev groupHomologyCyclicEvenBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (NeZero i) × PLift (Even i))

/-- a homology class of positive even degree for a finite cyclic group with a chosen generator -/
abbrev groupHomologyCyclicEvenSource : Type _ := Σ z : groupHomologyCyclicEvenBase, ↥(groupHomology z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1)
/-- a class in the corresponding two-periodic complex -/
abbrev groupHomologyCyclicEvenTarget : Type _ := Σ z : groupHomologyCyclicEvenBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; let _ := z.2.2.2.2.2.2.2.2.1.down; ↥((Rep.FiniteCyclicGroup.subCompNormHom z.2.2.2.2.2.2.1 z.2.2.1).homology)
noncomputable abbrev groupHomologyCyclicEvenEquiv : groupHomologyCyclicEvenSource ≃ groupHomologyCyclicEvenTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; let _ := z.2.2.2.2.2.2.2.2.1.down; ((CategoryTheory.forget _).mapIso (Rep.FiniteCyclicGroup.groupHomologyIsoEven z.2.2.2.2.2.2.1 z.2.2.1 z.2.2.2.2.2.1.down z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.2.down)).toEquiv
noncomputable abbrev groupHomologyCyclicEvenForward (x : groupHomologyCyclicEvenSource) : groupHomologyCyclicEvenTarget := groupHomologyCyclicEvenEquiv x
noncomputable abbrev groupHomologyCyclicEvenBackward (x : groupHomologyCyclicEvenTarget) : groupHomologyCyclicEvenSource := groupHomologyCyclicEvenEquiv.symm x
abbrev groupHomologyCyclicOddBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (Odd i))

/-- a homology class of odd degree for a finite cyclic group with a chosen generator -/
abbrev groupHomologyCyclicOddSource : Type _ := Σ z : groupHomologyCyclicOddBase, ↥(groupHomology z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1)
/-- a class in the corresponding two-periodic complex -/
abbrev groupHomologyCyclicOddTarget : Type _ := Σ z : groupHomologyCyclicOddBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ↥((Rep.FiniteCyclicGroup.normHomCompSub z.2.2.2.2.2.2.1 z.2.2.1).homology)
noncomputable abbrev groupHomologyCyclicOddEquiv : groupHomologyCyclicOddSource ≃ groupHomologyCyclicOddTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ((CategoryTheory.forget _).mapIso (Rep.FiniteCyclicGroup.groupHomologyIsoOdd z.2.2.2.2.2.2.1 z.2.2.1 z.2.2.2.2.2.1.down z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.down)).toEquiv
noncomputable abbrev groupHomologyCyclicOddForward (x : groupHomologyCyclicOddSource) : groupHomologyCyclicOddTarget := groupHomologyCyclicOddEquiv x
noncomputable abbrev groupHomologyCyclicOddBackward (x : groupHomologyCyclicOddTarget) : groupHomologyCyclicOddSource := groupHomologyCyclicOddEquiv.symm x
abbrev groupCohomologyCyclicEvenBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (NeZero i) × PLift (Even i))

/-- a cohomology class of positive even degree for a finite cyclic group with a chosen generator -/
abbrev groupCohomologyCyclicEvenSource : Type _ := Σ z : groupCohomologyCyclicEvenBase, ↥(groupCohomology z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1)
/-- a class in the corresponding two-periodic complex -/
abbrev groupCohomologyCyclicEvenTarget : Type _ := Σ z : groupCohomologyCyclicEvenBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; let _ := z.2.2.2.2.2.2.2.2.1.down; ↥((Rep.FiniteCyclicGroup.normHomCompSub z.2.2.2.2.2.2.1 z.2.2.1).homology)
noncomputable abbrev groupCohomologyCyclicEvenEquiv : groupCohomologyCyclicEvenSource ≃ groupCohomologyCyclicEvenTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; let _ := z.2.2.2.2.2.2.2.2.1.down; ((CategoryTheory.forget _).mapIso (Rep.FiniteCyclicGroup.groupCohomologyIsoEven z.2.2.2.2.2.2.1 z.2.2.1 z.2.2.2.2.2.1.down z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.2.down)).toEquiv
noncomputable abbrev groupCohomologyCyclicEvenForward (x : groupCohomologyCyclicEvenSource) : groupCohomologyCyclicEvenTarget := groupCohomologyCyclicEvenEquiv x
noncomputable abbrev groupCohomologyCyclicEvenBackward (x : groupCohomologyCyclicEvenTarget) : groupCohomologyCyclicEvenSource := groupCohomologyCyclicEvenEquiv.symm x
abbrev groupCohomologyCyclicOddBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (Odd i))

/-- a cohomology class of odd degree for a finite cyclic group with a chosen generator -/
abbrev groupCohomologyCyclicOddSource : Type _ := Σ z : groupCohomologyCyclicOddBase, ↥(groupCohomology z.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.1)
/-- a class in the corresponding two-periodic complex -/
abbrev groupCohomologyCyclicOddTarget : Type _ := Σ z : groupCohomologyCyclicOddBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ↥((Rep.FiniteCyclicGroup.subCompNormHom z.2.2.2.2.2.2.1 z.2.2.1).homology)
noncomputable abbrev groupCohomologyCyclicOddEquiv : groupCohomologyCyclicOddSource ≃ groupCohomologyCyclicOddTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ((CategoryTheory.forget _).mapIso (Rep.FiniteCyclicGroup.groupCohomologyIsoOdd z.2.2.2.2.2.2.1 z.2.2.1 z.2.2.2.2.2.1.down z.2.2.2.2.2.2.2.1 z.2.2.2.2.2.2.2.2.down)).toEquiv
noncomputable abbrev groupCohomologyCyclicOddForward (x : groupCohomologyCyclicOddSource) : groupCohomologyCyclicOddTarget := groupCohomologyCyclicOddEquiv x
noncomputable abbrev groupCohomologyCyclicOddBackward (x : groupCohomologyCyclicOddTarget) : groupCohomologyCyclicOddSource := groupCohomologyCyclicOddEquiv.symm x
/-- a projection from the appropriate kernel for a finite cyclic group with chosen generator -/
abbrev groupHomologyCyclicProjectionEven : Type _ := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (NeZero i) × PLift (Even i))
noncomputable abbrev groupHomologyCyclicProjectionEvenProperty (x : groupHomologyCyclicProjectionEven) : Prop := by
  rcases x with ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hne⟩, ⟨hi⟩⟩
  exact ∀ v, Rep.FiniteCyclicGroup.groupHomologyπEven V g hg i hi v = 0 ↔ v.1 ∈ LinearMap.range (Rep.applyAsHom V g - CategoryTheory.CategoryStruct.id V).hom.toLinearMap
/-- a projection from the appropriate kernel for a finite cyclic group with chosen generator -/
abbrev groupHomologyCyclicProjectionOdd : Type _ := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (Odd i))
noncomputable abbrev groupHomologyCyclicProjectionOddProperty (x : groupHomologyCyclicProjectionOdd) : Prop := by
  rcases x with ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hi⟩⟩
  exact ∀ v, Rep.FiniteCyclicGroup.groupHomologyπOdd V g hg i hi v = 0 ↔ v.1 ∈ LinearMap.range V.ρ.norm
/-- a projection from the appropriate kernel for a finite cyclic group with chosen generator -/
abbrev groupCohomologyCyclicProjectionEven : Type _ := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (NeZero i) × PLift (Even i))
noncomputable abbrev groupCohomologyCyclicProjectionEvenProperty (x : groupCohomologyCyclicProjectionEven) : Prop := by
  rcases x with ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hne⟩, ⟨hi⟩⟩
  exact ∀ v, Rep.FiniteCyclicGroup.groupCohomologyπEven V g hg i hi v = 0 ↔ v.1 ∈ LinearMap.range V.norm.hom.toLinearMap
/-- a projection from the appropriate kernel for a finite cyclic group with chosen generator -/
abbrev groupCohomologyCyclicProjectionOdd : Type _ := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × (Σ i : ℕ, PLift (Odd i))
noncomputable abbrev groupCohomologyCyclicProjectionOddProperty (x : groupCohomologyCyclicProjectionOdd) : Prop := by
  rcases x with ⟨R, G, g, t, d, ⟨hg⟩, V, i, ⟨hi⟩⟩
  exact ∀ v, Rep.FiniteCyclicGroup.groupCohomologyπOdd V g hg i hi v = 0 ↔ v.1 ∈ LinearMap.range (Rep.applyAsHom V g - CategoryTheory.CategoryStruct.id V).hom.toLinearMap
abbrev groupHomologyCyclicZeroBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G

/-- a degree zero homology class for a finite cyclic group with chosen generator -/
abbrev groupHomologyCyclicZeroSource : Type _ := Σ z : groupHomologyCyclicZeroBase, ↥(groupHomology z.2.2.2.2.2 0)
/-- a class modulo the image of the generator minus the identity -/
abbrev groupHomologyCyclicZeroTarget : Type _ := Σ z : groupHomologyCyclicZeroBase, (↥z.2.2.2.2.2) ⧸ (LinearMap.range (Rep.applyAsHom z.2.2.2.2.2 z.2.2.1 - CategoryTheory.CategoryStruct.id z.2.2.2.2.2).hom.toLinearMap)
noncomputable abbrev groupHomologyCyclicZeroEquiv : groupHomologyCyclicZeroSource ≃ groupHomologyCyclicZeroTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; ((CategoryTheory.forget _).mapIso (Rep.FiniteCyclicGroup.groupHomologyIso₀ z.2.2.2.2.2 z.2.2.1 z.2.2.2.2.1.down)).toEquiv
noncomputable abbrev groupHomologyCyclicZeroForward (x : groupHomologyCyclicZeroSource) : groupHomologyCyclicZeroTarget := groupHomologyCyclicZeroEquiv x
noncomputable abbrev groupHomologyCyclicZeroBackward (x : groupHomologyCyclicZeroTarget) : groupHomologyCyclicZeroSource := groupHomologyCyclicZeroEquiv.symm x
abbrev groupCohomologyCyclicZeroBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G

/-- a degree zero cohomology class for a finite cyclic group with chosen generator -/
abbrev groupCohomologyCyclicZeroSource : Type _ := Σ z : groupCohomologyCyclicZeroBase, ↥(groupCohomology z.2.2.2.2.2 0)
/-- a vector fixed by the generator -/
abbrev groupCohomologyCyclicZeroTarget : Type _ := Σ z : groupCohomologyCyclicZeroBase, ↥(LinearMap.ker (Rep.applyAsHom z.2.2.2.2.2 z.2.2.1 - CategoryTheory.CategoryStruct.id z.2.2.2.2.2).hom.toLinearMap)
noncomputable abbrev groupCohomologyCyclicZeroEquiv : groupCohomologyCyclicZeroSource ≃ groupCohomologyCyclicZeroTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; ((CategoryTheory.forget _).mapIso (Rep.FiniteCyclicGroup.groupCohomologyIso₀ z.2.2.2.2.2 z.2.2.1 z.2.2.2.2.1.down)).toEquiv
noncomputable abbrev groupCohomologyCyclicZeroForward (x : groupCohomologyCyclicZeroSource) : groupCohomologyCyclicZeroTarget := groupCohomologyCyclicZeroEquiv x
noncomputable abbrev groupCohomologyCyclicZeroBackward (x : groupCohomologyCyclicZeroTarget) : groupCohomologyCyclicZeroSource := groupCohomologyCyclicZeroEquiv.symm x
abbrev ChainPeriodicResolutionBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × ℕ

/-- a chain computed using the cyclic resolution -/
abbrev ChainPeriodicResolutionSource : Type _ := Σ z : ChainPeriodicResolutionBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ↥(((Rep.FiniteCyclicGroup.resolution z.1 z.2.2.1⁻¹ ((@Subgroup.zpowers_inv z.2.1 ..).symm ▸ z.2.2.2.2.2.1.down)).complex.coinvariantsTensorObj z.2.2.2.2.2.2.1).X z.2.2.2.2.2.2.2)
/-- a chain of the periodic module complex -/
abbrev ChainPeriodicResolutionTarget : Type _ := Σ z : ChainPeriodicResolutionBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ↥((Rep.FiniteCyclicGroup.moduleCatChainComplex z.2.2.2.2.2.2.1 z.2.2.1).X z.2.2.2.2.2.2.2)
noncomputable abbrev ChainPeriodicResolutionEquiv : ChainPeriodicResolutionSource ≃ ChainPeriodicResolutionTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ((CategoryTheory.forget _).mapIso ((HomologicalComplex.eval _ _ z.2.2.2.2.2.2.2).mapIso (Rep.FiniteCyclicGroup.coinvariantsTensorResolutionIso z.2.2.2.2.2.2.1 z.2.2.1 z.2.2.2.2.2.1.down))).toEquiv
noncomputable abbrev ChainPeriodicResolutionForward (x : ChainPeriodicResolutionSource) : ChainPeriodicResolutionTarget := ChainPeriodicResolutionEquiv x
noncomputable abbrev ChainPeriodicResolutionBackward (x : ChainPeriodicResolutionTarget) : ChainPeriodicResolutionSource := ChainPeriodicResolutionEquiv.symm x
abbrev CochainPeriodicResolutionBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Σ g : G, Fintype G × DecidableEq G × PLift (∀ x, x ∈ Subgroup.zpowers g) × Rep.{0} R G × ℕ

/-- a cochain computed using the cyclic resolution -/
abbrev CochainPeriodicResolutionSource : Type _ := Σ z : CochainPeriodicResolutionBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ↥(((Rep.FiniteCyclicGroup.resolution z.1 z.2.2.1 z.2.2.2.2.2.1.down).complex.linearYonedaObj z.1 z.2.2.2.2.2.2.1).X z.2.2.2.2.2.2.2)
/-- a cochain of the periodic module complex -/
abbrev CochainPeriodicResolutionTarget : Type _ := Σ z : CochainPeriodicResolutionBase, let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ↥((Rep.FiniteCyclicGroup.moduleCatCochainComplex z.2.2.2.2.2.2.1 z.2.2.1).X z.2.2.2.2.2.2.2)
noncomputable abbrev CochainPeriodicResolutionEquiv : CochainPeriodicResolutionSource ≃ CochainPeriodicResolutionTarget := Equiv.sigmaCongrRight fun z => let _ := z.2.2.2.1; let _ := z.2.2.2.2.1; ((CategoryTheory.forget _).mapIso ((HomologicalComplex.eval _ _ z.2.2.2.2.2.2.2).mapIso (Rep.FiniteCyclicGroup.homResolutionIso z.2.2.2.2.2.2.1 z.2.2.1 z.2.2.2.2.2.1.down))).toEquiv
noncomputable abbrev CochainPeriodicResolutionForward (x : CochainPeriodicResolutionSource) : CochainPeriodicResolutionTarget := CochainPeriodicResolutionEquiv x
noncomputable abbrev CochainPeriodicResolutionBackward (x : CochainPeriodicResolutionTarget) : CochainPeriodicResolutionSource := CochainPeriodicResolutionEquiv.symm x
/-- a finite commutative group with a chosen element and coefficient ring -/
abbrev CyclicAugmentationData : Type _ := Σ _R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Fintype G × G
noncomputable abbrev CyclicAugmentationDataProperty (x : CyclicAugmentationData) : Prop := by
  rcases x with ⟨R, G, t, g⟩
  exact CategoryTheory.CategoryStruct.comp ((Rep.FiniteCyclicGroup.chainComplexFunctor R g).obj (Rep.leftRegular R G) |>.d 1 0) ((Rep.FiniteCyclicGroup.resolution.π R g).f 0) = 0
/-- a representation of a finite commutative group and a chosen element -/
abbrev PeriodicComplexTest : Type _ := Σ R : CommRingCat.{0}, Σ G : CommGrpCat.{0}, Fintype G × G × Rep.{0} R G
noncomputable abbrev PeriodicComplexTestProperty (x : PeriodicComplexTest) : Prop := by
  rcases x with ⟨R, G, t, g, V⟩
  exact let C := (Rep.FiniteCyclicGroup.chainComplexFunctor R g).obj V; CategoryTheory.CategoryStruct.comp (C.d 2 1) (C.d 1 0) = 0
abbrev RepTensorAssociationBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G × Rep.{0} R G × Rep.{0} R G

/-- a vector in the left-associated tensor product of three representations -/
abbrev RepTensorAssociationSource : Type _ := Σ z : RepTensorAssociationBase, (TensorProduct z.1 (TensorProduct z.1 z.2.2.1 z.2.2.2.1) z.2.2.2.2)
/-- a vector in the right-associated product -/
abbrev RepTensorAssociationTarget : Type _ := Σ z : RepTensorAssociationBase, (TensorProduct z.1 z.2.2.1 (TensorProduct z.1 z.2.2.2.1 z.2.2.2.2))
noncomputable abbrev RepTensorAssociationEquiv : RepTensorAssociationSource ≃ RepTensorAssociationTarget := Equiv.sigmaCongrRight fun z => (Representation.TensorProduct.assoc z.2.2.1.ρ z.2.2.2.1.ρ z.2.2.2.2.ρ).toLinearEquiv.toEquiv
noncomputable abbrev RepTensorAssociationForward (x : RepTensorAssociationSource) : RepTensorAssociationTarget := RepTensorAssociationEquiv x
noncomputable abbrev RepTensorAssociationBackward (x : RepTensorAssociationTarget) : RepTensorAssociationSource := RepTensorAssociationEquiv.symm x
abbrev TensorRepleftBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G

/-- a tensor with the trivial rank-one representation on the left -/
abbrev TensorRepleftSource : Type _ := Σ z : TensorRepleftBase, (TensorProduct z.1 z.1 z.2.2)
/-- a vector in the remaining representation -/
abbrev TensorRepleftTarget : Type _ := Σ z : TensorRepleftBase, ↥z.2.2
noncomputable abbrev TensorRepleftEquiv : TensorRepleftSource ≃ TensorRepleftTarget := Equiv.sigmaCongrRight fun z => (Representation.TensorProduct.lid z.1 z.2.2.ρ).toLinearEquiv.toEquiv
noncomputable abbrev TensorRepleftForward (x : TensorRepleftSource) : TensorRepleftTarget := TensorRepleftEquiv x
noncomputable abbrev TensorRepleftBackward (x : TensorRepleftTarget) : TensorRepleftSource := TensorRepleftEquiv.symm x
abbrev TensorReprightBase : Type 1 := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Rep.{0} R G

/-- a tensor with the trivial rank-one representation on the right -/
abbrev TensorReprightSource : Type _ := Σ z : TensorReprightBase, (TensorProduct z.1 z.2.2 z.1)
/-- a vector in the remaining representation -/
abbrev TensorReprightTarget : Type _ := Σ z : TensorReprightBase, ↥z.2.2
noncomputable abbrev TensorReprightEquiv : TensorReprightSource ≃ TensorReprightTarget := Equiv.sigmaCongrRight fun z => (Representation.TensorProduct.rid z.1 z.2.2.ρ).toLinearEquiv.toEquiv
noncomputable abbrev TensorReprightForward (x : TensorReprightSource) : TensorReprightTarget := TensorReprightEquiv x
noncomputable abbrev TensorReprightBackward (x : TensorReprightTarget) : TensorReprightSource := TensorReprightEquiv.symm x
/-- tensoring an intertwiner with the identity of a fixed representation -/
abbrev JBIntertwinerlTensor : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ _U : Rep.{0} R G, Σ V : Rep.{0} R G, Σ W : Rep.{0} R G, Representation.IntertwiningMap V.ρ W.ρ
noncomputable abbrev JBIntertwinerlTensorProperty (x : JBIntertwinerlTensor) : Prop := by
  rcases x with ⟨R, G, U, V, W, f⟩
  exact ∀ (u : U) (v : V), f.lTensor U.ρ (TensorProduct.tmul R u v) = TensorProduct.tmul R u (f v)
/-- tensoring an intertwiner with the identity of a fixed representation -/
abbrev JBIntertwinerrTensor : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ _U : Rep.{0} R G, Σ V : Rep.{0} R G, Σ W : Rep.{0} R G, Representation.IntertwiningMap V.ρ W.ρ
noncomputable abbrev JBIntertwinerrTensorProperty (x : JBIntertwinerrTensor) : Prop := by
  rcases x with ⟨R, G, U, V, W, f⟩
  exact ∀ (u : U) (v : V), f.rTensor U.ρ (TensorProduct.tmul R v u) = TensorProduct.tmul R (f v) u
def JBExtraFaceSplits {C : Type _} [CategoryTheory.Category C] {X : CategoryTheory.SimplicialObject.Augmented C} (s : CategoryTheory.SimplicialObject.Augmented.ExtraDegeneracy X) (n : ℕ) : Prop := CategoryTheory.CategoryStruct.comp (s.s n) (X.left.δ 0) = CategoryTheory.CategoryStruct.id _
/-- the extra degeneracy of the indicated augmented object in a given degree -/
abbrev JBExtraFace0 : Type _ := GrpCat.{0} × ℕ
noncomputable abbrev JBExtraFace0Property (x : JBExtraFace0) : Prop := by
  rcases x with ⟨G, n⟩
  exact JBExtraFaceSplits (classifyingSpaceUniversalCover.extraDegeneracyAugmentedCechNerve G) n
/-- the extra degeneracy of the indicated augmented object in a given degree -/
abbrev JBExtraFace1 : Type _ := GrpCat.{0} × ℕ
noncomputable abbrev JBExtraFace1Property (x : JBExtraFace1) : Prop := by
  rcases x with ⟨G, n⟩
  exact JBExtraFaceSplits (classifyingSpaceUniversalCover.extraDegeneracyCompForgetAugmented G) n
/-- the extra degeneracy of the indicated augmented object in a given degree -/
abbrev JBExtraFace2 : Type _ := CommRingCat.{0} × GrpCat.{0} × ℕ
noncomputable abbrev JBExtraFace2Property (x : JBExtraFace2) : Prop := by
  rcases x with ⟨R, G, n⟩
  exact JBExtraFaceSplits (classifyingSpaceUniversalCover.extraDegeneracyCompForgetAugmentedToModule R G) n
/-- two successive arrows in the continuous coinduced resolution -/
abbrev JBContinuousDifferentials : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ _t : TopologicalSpace R, Σ _t : TopologicalSpace G, Σ _ : PLift (IsTopologicalGroup G), TopRep.{0} R G × ℕ
noncomputable abbrev JBContinuousDifferentialsProperty (x : JBContinuousDifferentials) : Prop := by
  rcases x with ⟨R, G, t, s, ⟨h⟩, X, n⟩
  exact CategoryTheory.CategoryStruct.comp (TopRep.d X n : Quiver.Hom (TopRep.resolutionX X n) (TopRep.resolutionX X (n+1))) (TopRep.d X (n+1)) = 0
/-- successive homogeneous continuous cochain differentials -/
abbrev JBContinuousCochains : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ _t : TopologicalSpace R, Σ _t : TopologicalSpace G, Σ _ : PLift (IsTopologicalGroup G), TopRep.{0} R G × ℕ
noncomputable abbrev JBContinuousCochainsProperty (x : JBContinuousCochains) : Prop := by
  rcases x with ⟨R, G, t, s, ⟨h⟩, X, n⟩
  exact let C := TopRep.homogeneousCochains X; CategoryTheory.CategoryStruct.comp (C.d n (n+1)) (C.d (n+1) (n+2)) = 0
/-- the first cohomology sequence of a normal subgroup -/
abbrev JBInfResOne : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ S : Subgroup G, PLift S.Normal × Rep.{0} R G
noncomputable abbrev JBInfResOneProperty (x : JBInfResOne) : Prop := by
  rcases x with ⟨R, G, S, ⟨h⟩, V⟩
  exact (groupCohomology.H1InfRes V S).Exact
/-- inflation and restriction in degree n+1 -/
abbrev JBInfResHigher : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ S : Subgroup G, PLift S.Normal × Rep.{0} R G × ℕ
noncomputable abbrev JBInfResHigherProperty (x : JBInfResHigher) : Prop := by
  rcases x with ⟨R, G, S, ⟨h⟩, V, n⟩
  exact let C := groupCohomology.HInfRes V S (n+1); CategoryTheory.CategoryStruct.comp C.f C.g = 0
open CategoryTheory in
def JBGroupSquareCommutes {C D : Type _} [Category C] [Category D] {F H : C ⥤ D} (α : F ⟶ H) {X Y : C} (φ : X ⟶ Y) : Prop := F.map φ ≫ α.app Y = α.app X ≫ H.map φ
/-- the square induced by a coefficient morphism and a change of groups in a given degree -/
abbrev JBChangeGroups0 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ H : GrpCat.{0}, (G →* H) × ℕ × (Σ X : Rep.{0} R H, Σ Y : Rep.{0} R H, Quiver.Hom X Y)
noncomputable abbrev JBChangeGroups0Property (x : JBChangeGroups0) : Prop := by
  rcases x with ⟨R, G, H, f, n, X, Y, φ⟩
  exact JBGroupSquareCommutes (groupCohomology.resNatTrans R f n) φ
/-- the square induced by a coefficient morphism and a change of groups in a given degree -/
abbrev JBChangeGroups1 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ H : GrpCat.{0}, (G →* H) × ℕ × (Σ X : Rep.{0} R H, Σ Y : Rep.{0} R H, Quiver.Hom X Y)
noncomputable abbrev JBChangeGroups1Property (x : JBChangeGroups1) : Prop := by
  rcases x with ⟨R, G, H, f, n, X, Y, φ⟩
  exact JBGroupSquareCommutes (groupHomology.coresNatTrans R f n) φ
/-- the square induced by a coefficient morphism and a change of groups in a given degree -/
abbrev JBChangeGroups2 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ S : Subgroup G, PLift S.Normal × ℕ × (Σ X : Rep.{0} R G, Σ Y : Rep.{0} R G, Quiver.Hom X Y)
noncomputable abbrev JBChangeGroups2Property (x : JBChangeGroups2) : Prop := by
  rcases x with ⟨R, G, S, ⟨h⟩, n, X, Y, φ⟩
  exact JBGroupSquareCommutes (groupCohomology.infNatTrans R S n) φ
/-- the square induced by a coefficient morphism and a change of groups in a given degree -/
abbrev JBChangeGroups3 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ S : Subgroup G, PLift S.Normal × ℕ × (Σ X : Rep.{0} R G, Σ Y : Rep.{0} R G, Quiver.Hom X Y)
noncomputable abbrev JBChangeGroups3Property (x : JBChangeGroups3) : Prop := by
  rcases x with ⟨R, G, S, ⟨h⟩, n, X, Y, φ⟩
  exact JBGroupSquareCommutes (groupHomology.coinfNatTrans R S n) φ
/-- two successive morphisms in the long exact sequence for a short exact sequence of representations, with the connecting map first -/
abbrev JBConnecting00 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ X : CategoryTheory.ShortComplex (Rep.{0} R G), PLift X.ShortExact × ℕ
noncomputable abbrev JBConnecting00Property (x : JBConnecting00) : Prop := by
  rcases x with ⟨R, G, X, ⟨h⟩, n⟩
  exact let C := groupHomology.mapShortComplex₁ h (i := n+1) (j := n) rfl; CategoryTheory.CategoryStruct.comp (groupHomology.δ h (n+1) n rfl) C.g = 0
/-- two successive morphisms in the long exact sequence for a short exact sequence of representations, with the connecting map last -/
abbrev JBConnecting01 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ X : CategoryTheory.ShortComplex (Rep.{0} R G), PLift X.ShortExact × ℕ
noncomputable abbrev JBConnecting01Property (x : JBConnecting01) : Prop := by
  rcases x with ⟨R, G, X, ⟨h⟩, n⟩
  exact let C := groupHomology.mapShortComplex₃ h (i := n+1) (j := n) rfl; CategoryTheory.CategoryStruct.comp C.f (groupHomology.δ h (n+1) n rfl) = 0
/-- two successive morphisms in the long exact sequence for a short exact sequence of representations, with the connecting map first -/
abbrev JBConnecting10 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ X : CategoryTheory.ShortComplex (Rep.{0} R G), PLift X.ShortExact × ℕ
noncomputable abbrev JBConnecting10Property (x : JBConnecting10) : Prop := by
  rcases x with ⟨R, G, X, ⟨h⟩, n⟩
  exact let C := groupCohomology.mapShortComplex₁ h (i := n) (j := n+1) rfl; CategoryTheory.CategoryStruct.comp (groupCohomology.δ h n (n+1) rfl) C.g = 0
/-- two successive morphisms in the long exact sequence for a short exact sequence of representations, with the connecting map last -/
abbrev JBConnecting11 : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ X : CategoryTheory.ShortComplex (Rep.{0} R G), PLift X.ShortExact × ℕ
noncomputable abbrev JBConnecting11Property (x : JBConnecting11) : Prop := by
  rcases x with ⟨R, G, X, ⟨h⟩, n⟩
  exact let C := groupCohomology.mapShortComplex₃ h (i := n) (j := n+1) rfl; CategoryTheory.CategoryStruct.comp C.f (groupCohomology.δ h n (n+1) rfl) = 0
/-- the middle arrow of the Tate complex of a finite group representation -/
abbrev JBTateBridge : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Fintype G × Rep.{0} R G
noncomputable abbrev JBTateBridgeProperty (x : JBTateBridge) : Prop := by
  rcases x with ⟨R, G, t, M⟩
  exact (tateComplex M).d (-1) 0 = M.tateNorm
/-- the chain map induced by a coefficient morphism -/
abbrev JBTateMap : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Fintype G × (Σ X : Rep.{0} R G, Σ Y : Rep.{0} R G, Quiver.Hom X Y)
noncomputable abbrev JBTateMapProperty (x : JBTateMap) : Prop := by
  rcases x with ⟨R, G, t, X, Y, φ⟩
  exact (tateComplexFunctor R G).map φ = tateComplex.map φ
/-- the morphism on Tate cohomology induced by the quotient followed by the connecting morphism -/
abbrev JBTateCoboundary : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Fintype G × (Σ S : CategoryTheory.ShortComplex (Rep.{0} R G), PLift S.ShortExact × ℤ)
noncomputable abbrev JBTateCoboundaryProperty (x : JBTateCoboundary) : Prop := by
  rcases x with ⟨R, G, t, S, ⟨h⟩, n⟩
  exact CategoryTheory.CategoryStruct.comp ((tateCohomologyFunctor n).map S.g) (TateCohomology.δ h n) = 0
/-- the forward-inverse composite after forgetting the group action -/
abbrev JBStdContraction0 : Type _ := CommRingCat.{0} × GrpCat.{0}
noncomputable abbrev JBStdContraction0Property (x : JBStdContraction0) : Prop := by
  rcases x with ⟨R, G⟩
  exact let E := Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv R G; Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp E.hom E.inv) (CategoryTheory.CategoryStruct.id _))
/-- the inverse-forward composite after forgetting the group action -/
abbrev JBStdContraction1 : Type _ := CommRingCat.{0} × GrpCat.{0}
noncomputable abbrev JBStdContraction1Property (x : JBStdContraction1) : Prop := by
  rcases x with ⟨R, G⟩
  exact let E := Rep.standardComplex.forget₂ToModuleCatHomotopyEquiv R G; Nonempty (Homotopy (CategoryTheory.CategoryStruct.comp E.inv E.hom) (CategoryTheory.CategoryStruct.id _))
abbrev SymmetricPowerPoint (α : Type) := Σ n : ℕ, Sym α n
noncomputable abbrev SymmetricPowerContents {α : Type} (x : SymmetricPowerPoint α) : Multiset α := Sym.toMultiset x.2
noncomputable abbrev SymmetricForgetWitnesses {α : Type} (x : SymmetricPowerPoint α) : SymmetricPowerPoint α := ⟨x.1, Sym.map Subtype.val (Sym.attach x.2)⟩
noncomputable abbrev SymmetricDouble {α : Type} (x : SymmetricPowerPoint α) : SymmetricPowerPoint α := ⟨x.1+x.1, Sym.append x.2 x.2⟩
noncomputable abbrev SymmetricPowerDegree {α : Type} (x : SymmetricPowerPoint α) : ℝ := x.1
/-- a nonnegative rational in lowest terms with a natural exponent -/
abbrev JBPowerFraction0 : Type _ := NNRat × ℕ
noncomputable abbrev JBPowerFraction0Property (x : JBPowerFraction0) : Prop := by
  rcases x with ⟨q, n⟩
  exact NNRat.num (q ^ n) = (NNRat.num q) ^ n
/-- a nonnegative rational in lowest terms with a natural exponent -/
abbrev JBPowerFraction1 : Type _ := NNRat × ℕ
noncomputable abbrev JBPowerFraction1Property (x : JBPowerFraction1) : Prop := by
  rcases x with ⟨q, n⟩
  exact NNRat.den (q ^ n) = (NNRat.den q) ^ n
/-- a partial deterministic step function and two states -/
abbrev JBTransitionPair : Type _ := Σ X : Type, (X → Option X) × X × X
noncomputable abbrev JBTransitionPairProperty (x : JBTransitionPair) : Prop := by
  rcases x with ⟨X, f, a, b⟩
  exact StateTransition.Reaches f a b → StateTransition.Reaches₀ f a b
/-- a transition system and two states -/
abbrev JBStrictPair : Type _ := Σ X : Type, (X → Option X) × X × X
noncomputable abbrev JBStrictPairProperty (x : JBStrictPair) : Prop := by
  rcases x with ⟨X, f, a, b⟩
  exact StateTransition.Reaches₁ f a b → StateTransition.Reaches f a b
/-- two transition systems and a function on states -/
abbrev JBStepSimulation : Type _ := Σ X : Type, Σ Y : Type, (X → Option X) × (Y → Option Y) × (X → Y)
noncomputable abbrev JBStepSimulationProperty (x : JBStepSimulation) : Prop := by
  rcases x with ⟨X, Y, f, g, t⟩
  exact StateTransition.Respects f g (fun x y => t x = y) ↔ ∀ ⦃x⦄, StateTransition.FRespects g t (t x) (f x)
/-- a stream in a multiplicative semigroup -/
abbrev JBHindmanFP : Type _ := Σ M : Type, Σ _s : Semigroup M, Stream' M
noncomputable abbrev JBHindmanFPProperty (x : JBHindmanFP) : Prop := by
  rcases x with ⟨M, s, a⟩
  exact ∀ m, Hindman.FP a m → ∃ n, ∀ b, Hindman.FP (a.drop n) b → Hindman.FP a (m * b)
/-- a stream in an additive semigroup -/
abbrev JBHindmanFS : Type _ := Σ M : Type, Σ _s : AddSemigroup M, Stream' M
noncomputable abbrev JBHindmanFSProperty (x : JBHindmanFS) : Prop := by
  rcases x with ⟨M, s, a⟩
  exact ∀ m, Hindman.FS a m → ∃ n, ∀ b, Hindman.FS (a.drop n) b → Hindman.FS a (m + b)
/-- the fixed arity and encoded definitions for a function on natural number tuples -/
abbrev JBTuplePrimrecScalar : Type _ := Σ n : ℕ, List.Vector ℕ n → ℕ
noncomputable abbrev JBTuplePrimrecScalarProperty (x : JBTuplePrimrecScalar) : Prop := by
  rcases x with ⟨n, f⟩
  exact Nat.Primrec' f ↔ Primrec f
/-- the fixed arity and encoded definitions for a function on natural number tuples -/
abbrev JBTuplePrimrecVector : Type _ := Σ n : ℕ, Σ m : ℕ, List.Vector ℕ n → List.Vector ℕ m
noncomputable abbrev JBTuplePrimrecVectorProperty (x : JBTuplePrimrecVector) : Prop := by
  rcases x with ⟨n, m, f⟩
  exact Nat.Primrec'.Vec f ↔ Primrec f
/-- the fixed arity and encoded definitions for a function on natural number tuples -/
abbrev JBTuplePartrecScalar : Type _ := Σ n : ℕ, List.Vector ℕ n → Part ℕ
noncomputable abbrev JBTuplePartrecScalarProperty (x : JBTuplePartrecScalar) : Prop := by
  rcases x with ⟨n, f⟩
  exact Nat.Partrec' f ↔ Partrec f
/-- the fixed arity and encoded definitions for a function on natural number tuples -/
abbrev JBTuplePartrecVector : Type _ := Σ n : ℕ, Σ m : ℕ, List.Vector ℕ n → List.Vector ℕ m
noncomputable abbrev JBTuplePartrecVectorProperty (x : JBTuplePartrecVector) : Prop := by
  rcases x with ⟨n, m, f⟩
  exact Nat.Partrec'.Vec f ↔ Computable f
/-- a multidimensional array over a commutative ring with its dimension list -/
abbrev JBArrayBound : Type _ := Σ R : CommRingCat.{0}, Σ d : List ℕ, Holor R d
noncomputable abbrev JBArrayBoundProperty (x : JBArrayBound) : Prop := by
  rcases x with ⟨R, d, x⟩
  exact Holor.cprank x ≤ d.prod
/-- an array and the test for an elementary tensor -/
abbrev JBArrayPure : Type _ := Σ R : CommRingCat.{0}, Σ d : List ℕ, Holor R d
noncomputable abbrev JBArrayPureProperty (x : JBArrayPure) : Prop := by
  rcases x with ⟨R, d, x⟩
  exact Holor.CPRankMax1 x → Holor.CPRankMax 1 x
/-- slice of the product with the corresponding coordinate unit vector -/
abbrev JBArrayUnit : Type _ := Σ R : CommRingCat.{0}, Σ d : List ℕ, Σ n : ℕ, Fin n × Holor R d
noncomputable abbrev JBArrayUnitProperty (x : JBArrayUnit) : Prop := by
  rcases x with ⟨R, d, n, i, x⟩
  exact Holor.slice (Holor.mul (Holor.unitVec n i.val) x) i.val i.isLt = x
/-- a coinduced function, a translating element and an evaluation point -/
abbrev JBCoindShift : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ H : GrpCat.{0}, Σ f : G →* H, Σ V : Rep.{0} R G, H × H × ↥(Representation.coindV f V.ρ)
noncomputable abbrev JBCoindShiftProperty (x : JBCoindShift) : Prop := by
  rcases x with ⟨R, G, H, f, V, h, k, v⟩
  exact (Representation.coind f V.ρ h v).val k = v.val (k * h)
/-- transport between tensor coinvariants for induction and restriction -/
abbrev JBIndTransport : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ H : GrpCat.{0}, (G →* H) × Rep.{0} R G × Rep.{0} R H
noncomputable abbrev JBIndTransportProperty (x : JBIndTransport) : Prop := by
  rcases x with ⟨R, G, H, f, V, W⟩
  exact CategoryTheory.CategoryStruct.comp (Rep.coinvariantsTensorIndHom f V W) (Rep.coinvariantsTensorIndInv f V W) = CategoryTheory.CategoryStruct.id _
/-- the first homology sequence associated with a normal subgroup -/
abbrev JBCoinfExact : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ S : Subgroup G, PLift S.Normal × Rep.{0} R G
noncomputable abbrev JBCoinfExactProperty (x : JBCoinfExact) : Prop := by
  rcases x with ⟨R, G, S, ⟨h⟩, V⟩
  exact (groupHomology.H1CoresCoinf V S).Exact
/-- the augmentation to the trivial representation concentrated in degree zero -/
abbrev JBStdQuasi : Type _ := CommRingCat.{0} × GrpCat.{0}
noncomputable abbrev JBStdQuasiProperty (x : JBStdQuasi) : Prop := by
  rcases x with ⟨R, G⟩
  exact QuasiIso (Rep.standardComplex.εToSingle₀ R G)
/-- the comparison of alternating faces with the underlying complex of modules -/
abbrev JBStdCompare : Type _ := CommRingCat.{0} × GrpCat.{0}
noncomputable abbrev JBStdCompareProperty (x : JBStdCompare) : Prop := by
  rcases x with ⟨R, G⟩
  exact let E := Rep.standardComplex.compForgetAugmentedIso R G; CategoryTheory.CategoryStruct.comp E.hom E.inv = CategoryTheory.CategoryStruct.id _
/-- a group element, linear endomorphism and vector in the regular module -/
abbrev JBConjugateRegular : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, G × (MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G) × MonoidAlgebra R G
noncomputable abbrev JBConjugateRegularProperty (x : JBConjugateRegular) : Prop := by
  rcases x with ⟨R, G, g, f, x⟩
  exact LinearMap.conjugate f g x = MonoidAlgebra.single g⁻¹ (1 : R) • f (MonoidAlgebra.single g (1 : R) • x)
/-- the term indexed by n for the radicand a squared minus one, where a exceeds one -/
abbrev JBPellSequence : Type _ := Σ a : ℕ, PLift (1 < a) × ℕ
noncomputable abbrev JBPellSequenceProperty (x : JBPellSequence) : Prop := by
  rcases x with ⟨a, ⟨h⟩, n⟩
  exact Pell.IsPell (Pell.pellZd h n)
/-- the product of the formal square root with a quadratic integer over a natural radicand -/
abbrev JBOrderRoot : Type _ := Σ d : ℕ, Zsqrtd (d : ℤ)
noncomputable abbrev JBOrderRootProperty (x : JBOrderRoot) : Prop := by
  rcases x with ⟨d, a⟩
  exact Zsqrtd.Nonneg a → Zsqrtd.Nonneg (Zsqrtd.sqrtd * a)
/-- evaluation at the positive real square root of a nonsquare positive integer -/
abbrev JBRealQuadratic : Type _ := Σ d : ℤ, PLift (0 ≤ d) × PLift (∀ n : ℤ, d ≠ n * n)
noncomputable abbrev JBRealQuadraticProperty (x : JBRealQuadratic) : Prop := by
  rcases x with ⟨d, ⟨h⟩, ⟨hs⟩⟩
  exact Function.Injective (Zsqrtd.toReal h)
/-- two quadratic integers over one radicand -/
abbrev JBQuadraticNorm : Type _ := Σ d : ℤ, Zsqrtd d × Zsqrtd d
noncomputable abbrev JBQuadraticNormProperty (x : JBQuadraticNorm) : Prop := by
  rcases x with ⟨d, a, b⟩
  exact Zsqrtd.normMonoidHom (a*b) = Zsqrtd.normMonoidHom a * Zsqrtd.normMonoidHom b
/-- an unordered tuple with a distinguished value to delete -/
abbrev JBSymFilter : Type _ := Σ X : Type, Σ n : ℕ, DecidableEq X × X × Sym X n
noncomputable abbrev JBSymFilterProperty (x : JBSymFilter) : Prop := by
  rcases x with ⟨X, n, d, a, s⟩
  exact Sym.fill a (Sym.filterNe a s).1 (Sym.filterNe a s).2 = s
/-- insertion of one marked value in an unordered tuple -/
abbrev JBSymErase : Type _ := Σ X : Type, Σ n : ℕ, DecidableEq X × X × Sym X n
noncomputable abbrev JBSymEraseProperty (x : JBSymErase) : Prop := by
  rcases x with ⟨X, n, d, a, s⟩
  exact Sym.erase (Sym.cons a s) a (Sym.mem_cons_self a s) = s
/-- insertion into the vector quotient presentation -/
abbrev JBSymQuot : Type _ := Σ X : Type, Σ n : ℕ, X × Sym X n
noncomputable abbrev JBSymQuotProperty (x : JBSymQuot) : Prop := by
  rcases x with ⟨X, n, a, s⟩
  exact Sym.cons' a (Sym.symEquivSym' s) = Sym.symEquivSym' (Sym.cons a s)
/-- the tuple with zero copies of a specified value -/
abbrev JBSymReplicate : Type _ := Σ X : Type, X
noncomputable abbrev JBSymReplicateProperty (x : JBSymReplicate) : Prop := by
  rcases x with ⟨X, a⟩
  exact Sym.replicate 0 a = Sym.nil
abbrev JBTensorPolyBase : Type 1 := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Algebra R A

/-- a polynomial with coefficients in a commutative algebra -/
abbrev JBTensorPolySource : Type _ := Σ z : JBTensorPolyBase, Polynomial z.2.1
/-- a tensor with the polynomial ring over the base -/
abbrev JBTensorPolyTarget : Type _ := Σ z : JBTensorPolyBase, let _ := z.2.2; TensorProduct z.1 z.2.1 (Polynomial z.1)
noncomputable abbrev JBTensorPolyEquiv : JBTensorPolySource ≃ JBTensorPolyTarget := Equiv.sigmaCongrRight fun z => by let _ := z.2.2; exact (polyEquivTensor z.1 z.2.1).toEquiv
noncomputable abbrev JBTensorPolyForward (x : JBTensorPolySource) : JBTensorPolyTarget := JBTensorPolyEquiv x
noncomputable abbrev JBTensorPolyBackward (x : JBTensorPolyTarget) : JBTensorPolySource := JBTensorPolyEquiv.symm x
abbrev JBTensorMatrixBase : Type 1 := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Algebra R A × ℕ

/-- a tensor of coefficients and square matrices -/
abbrev JBTensorMatrixSource : Type _ := Σ z : JBTensorMatrixBase, let _ := z.2.2.1; TensorProduct z.1 z.2.1 (Matrix (Fin z.2.2.2) (Fin z.2.2.2) z.1)
/-- a square matrix over the extended coefficient ring -/
abbrev JBTensorMatrixTarget : Type _ := Σ z : JBTensorMatrixBase, Matrix (Fin z.2.2.2) (Fin z.2.2.2) z.2.1
noncomputable abbrev JBTensorMatrixEquiv : JBTensorMatrixSource ≃ JBTensorMatrixTarget := Equiv.sigmaCongrRight fun z => by let _ := z.2.2.1; exact MatrixEquivTensor.equiv (Fin z.2.2.2) z.1 z.2.1
noncomputable abbrev JBTensorMatrixForward (x : JBTensorMatrixSource) : JBTensorMatrixTarget := JBTensorMatrixEquiv x
noncomputable abbrev JBTensorMatrixBackward (x : JBTensorMatrixTarget) : JBTensorMatrixSource := JBTensorMatrixEquiv.symm x
abbrev JBMatPolyBase : Type 1 := CommRingCat.{0} × ℕ

/-- a square matrix of polynomials -/
abbrev JBMatPolySource : Type _ := Σ z : JBMatPolyBase, Matrix (Fin z.2) (Fin z.2) (Polynomial z.1)
/-- a polynomial with square matrix coefficients -/
abbrev JBMatPolyTarget : Type _ := Σ z : JBMatPolyBase, Polynomial (Matrix (Fin z.2) (Fin z.2) z.1)
noncomputable abbrev JBMatPolyEquiv : JBMatPolySource ≃ JBMatPolyTarget := Equiv.sigmaCongrRight fun _z => matPolyEquiv.toEquiv
noncomputable abbrev JBMatPolyForward (x : JBMatPolySource) : JBMatPolyTarget := JBMatPolyEquiv x
noncomputable abbrev JBMatPolyBackward (x : JBMatPolyTarget) : JBMatPolySource := JBMatPolyEquiv.symm x
abbrev JBMvTensorBase : Type 1 := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Algebra R A × Type

/-- a tensor with a multivariate polynomial ring -/
abbrev JBMvTensorSource : Type _ := Σ z : JBMvTensorBase, let _ := z.2.2.1; TensorProduct z.1 z.2.1 (MvPolynomial z.2.2.2 z.1)
/-- a polynomial with coefficients in the algebra -/
abbrev JBMvTensorTarget : Type _ := Σ z : JBMvTensorBase, MvPolynomial z.2.2.2 z.2.1
noncomputable abbrev JBMvTensorEquiv : JBMvTensorSource ≃ JBMvTensorTarget := Equiv.sigmaCongrRight fun z => by let _ := z.2.2.1; exact (MvPolynomial.algebraTensorAlgEquiv z.1 z.2.1).toEquiv
noncomputable abbrev JBMvTensorForward (x : JBMvTensorSource) : JBMvTensorTarget := JBMvTensorEquiv x
noncomputable abbrev JBMvTensorBackward (x : JBMvTensorTarget) : JBMvTensorSource := JBMvTensorEquiv.symm x
abbrev JBDisjointTensorBase : Type 1 := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Algebra R A × Type × Type

/-- a tensor of two polynomial rings with separate variable sets -/
abbrev JBDisjointTensorSource : Type _ := Σ z : JBDisjointTensorBase, let _ := z.2.2.1; TensorProduct z.1 (MvPolynomial z.2.2.2.1 z.2.1) (MvPolynomial z.2.2.2.2 z.1)
/-- a polynomial in the disjoint union of the variable sets -/
abbrev JBDisjointTensorTarget : Type _ := Σ z : JBDisjointTensorBase, MvPolynomial (z.2.2.2.1 ⊕ z.2.2.2.2) z.2.1
noncomputable abbrev JBDisjointTensorEquiv : JBDisjointTensorSource ≃ JBDisjointTensorTarget := Equiv.sigmaCongrRight fun z => by let _ := z.2.2.1; exact (MvPolynomial.tensorEquivSum z.1 z.2.2.2.1 z.2.2.2.2 z.2.1).toEquiv
noncomputable abbrev JBDisjointTensorForward (x : JBDisjointTensorSource) : JBDisjointTensorTarget := JBDisjointTensorEquiv x
noncomputable abbrev JBDisjointTensorBackward (x : JBDisjointTensorTarget) : JBDisjointTensorSource := JBDisjointTensorEquiv.symm x
abbrev JBSquareKronBase : Type 1 := CommRingCat.{0} × ℕ × ℕ

/-- a tensor of two square matrix algebras -/
abbrev JBSquareKronSource : Type _ := Σ z : JBSquareKronBase, TensorProduct z.1 (Matrix (Fin z.2.1) (Fin z.2.1) z.1) (Matrix (Fin z.2.2) (Fin z.2.2) z.1)
/-- a square matrix indexed by pairs -/
abbrev JBSquareKronTarget : Type _ := Σ z : JBSquareKronBase, Matrix ((Fin z.2.1) × (Fin z.2.2)) ((Fin z.2.1) × (Fin z.2.2)) z.1
noncomputable abbrev JBSquareKronEquiv : JBSquareKronSource ≃ JBSquareKronTarget := Equiv.sigmaCongrRight fun z => (Matrix.kroneckerAlgEquiv (Fin z.2.1) (Fin z.2.2) z.1).toEquiv
noncomputable abbrev JBSquareKronForward (x : JBSquareKronSource) : JBSquareKronTarget := JBSquareKronEquiv x
noncomputable abbrev JBSquareKronBackward (x : JBSquareKronTarget) : JBSquareKronSource := JBSquareKronEquiv.symm x
abbrev JBRectKronBase : Type 1 := CommRingCat.{0} × ℕ × ℕ × ℕ × ℕ

/-- a tensor of rectangular matrices -/
abbrev JBRectKronSource : Type _ := Σ z : JBRectKronBase, TensorProduct z.1 (Matrix (Fin z.2.1) (Fin z.2.2.1) z.1) (Matrix (Fin z.2.2.2.1) (Fin z.2.2.2.2) z.1)
/-- a rectangular matrix indexed by row pairs and column pairs -/
abbrev JBRectKronTarget : Type _ := Σ z : JBRectKronBase, Matrix (Fin z.2.1 × Fin z.2.2.2.1) (Fin z.2.2.1 × Fin z.2.2.2.2) z.1
noncomputable abbrev JBRectKronEquiv : JBRectKronSource ≃ JBRectKronTarget := Equiv.sigmaCongrRight fun z => (kroneckerLinearEquiv (Fin z.2.1) (Fin z.2.2.1) (Fin z.2.2.2.1) (Fin z.2.2.2.2) z.1).toEquiv
noncomputable abbrev JBRectKronForward (x : JBRectKronSource) : JBRectKronTarget := JBRectKronEquiv x
noncomputable abbrev JBRectKronBackward (x : JBRectKronTarget) : JBRectKronSource := JBRectKronEquiv.symm x
abbrev JBTensorKronBase : Type 1 := CommRingCat.{0} × ℕ × ℕ

/-- a tensor of matrices before multiplying their entries -/
abbrev JBTensorKronSource : Type _ := Σ z : JBTensorKronBase, TensorProduct z.1 (Matrix (Fin z.2.1) (Fin z.2.1) z.1) (Matrix (Fin z.2.2) (Fin z.2.2) z.1)
/-- a matrix of tensor products of entries -/
abbrev JBTensorKronTarget : Type _ := Σ z : JBTensorKronBase, Matrix ((Fin z.2.1) × (Fin z.2.2)) ((Fin z.2.1) × (Fin z.2.2)) (TensorProduct z.1 z.1 z.1)
noncomputable abbrev JBTensorKronEquiv : JBTensorKronSource ≃ JBTensorKronTarget := Equiv.sigmaCongrRight fun z => (kroneckerTMulLinearEquiv (Fin z.2.1) (Fin z.2.1) (Fin z.2.2) (Fin z.2.2) z.1 z.1 z.1 z.1).toEquiv
noncomputable abbrev JBTensorKronForward (x : JBTensorKronSource) : JBTensorKronTarget := JBTensorKronEquiv x
noncomputable abbrev JBTensorKronBackward (x : JBTensorKronTarget) : JBTensorKronSource := JBTensorKronEquiv.symm x
abbrev JBSpectralClopenBase : Type 1 := CommRingCat.{0}

/-- an idempotent in a commutative ring -/
abbrev JBSpectralClopenSource : Type _ := Σ z : JBSpectralClopenBase, {e : z // IsIdempotentElem e}
/-- its clopen subset of the prime spectrum -/
abbrev JBSpectralClopenTarget : Type _ := Σ z : JBSpectralClopenBase, TopologicalSpace.Clopens (PrimeSpectrum z)
noncomputable abbrev JBSpectralClopenEquiv : JBSpectralClopenSource ≃ JBSpectralClopenTarget := Equiv.sigmaCongrRight fun _z => PrimeSpectrum.isIdempotentElemEquivClopens.toEquiv
noncomputable abbrev JBSpectralClopenForward (x : JBSpectralClopenSource) : JBSpectralClopenTarget := JBSpectralClopenEquiv x
noncomputable abbrev JBSpectralClopenBackward (x : JBSpectralClopenTarget) : JBSpectralClopenSource := JBSpectralClopenEquiv.symm x
abbrev JBProductSpectraBase : Type 1 := Σ I : Type, PLift (Finite I) × (I → CommRingCat.{0})

/-- a factor of a finite ring product together with a prime of that factor -/
abbrev JBProductSpectraSource : Type _ := Σ z : JBProductSpectraBase, Σ i : z.1, PrimeSpectrum (z.2.2 i)
/-- a prime of the product ring -/
abbrev JBProductSpectraTarget : Type _ := Σ z : JBProductSpectraBase, PrimeSpectrum (∀ i : z.1, ↥(z.2.2 i))
noncomputable abbrev JBProductSpectraEquiv : JBProductSpectraSource ≃ JBProductSpectraTarget := Equiv.sigmaCongrRight fun z => by let _ := z.2.1.down; exact Equiv.ofBijective _ (PrimeSpectrum.sigmaToPi_bijective (fun i => ↥(z.2.2 i)))
noncomputable abbrev JBProductSpectraForward (x : JBProductSpectraSource) : JBProductSpectraTarget := JBProductSpectraEquiv x
noncomputable abbrev JBProductSpectraBackward (x : JBProductSpectraTarget) : JBProductSpectraSource := JBProductSpectraEquiv.symm x
abbrev JBMaximalAwayBase : Type 1 := Σ R : CommRingCat.{0}, PLift (IsJacobsonRing R) × R

/-- a maximal ideal of the localization of a Jacobson ring away from one element -/
abbrev JBMaximalAwaySource : Type _ := Σ z : JBMaximalAwayBase, {p : Ideal (Localization.Away z.2.2) // p.IsMaximal}
/-- a maximal ideal of the ring avoiding the element -/
abbrev JBMaximalAwayTarget : Type _ := Σ z : JBMaximalAwayBase, {p : Ideal z.1 // p.IsMaximal ∧ z.2.2 ∉ p}
noncomputable abbrev JBMaximalAwayEquiv : JBMaximalAwaySource ≃ JBMaximalAwayTarget := Equiv.sigmaCongrRight fun z => by let _ := z.2.1.down; exact (IsLocalization.orderIsoOfMaximal (S := Localization.Away z.2.2) z.2.2).toEquiv
noncomputable abbrev JBMaximalAwayForward (x : JBMaximalAwaySource) : JBMaximalAwayTarget := JBMaximalAwayEquiv x
noncomputable abbrev JBMaximalAwayBackward (x : JBMaximalAwayTarget) : JBMaximalAwaySource := JBMaximalAwayEquiv.symm x
abbrev JBInvertedDenominatorBase : Type 1 := Σ R : CommRingCat.{0}, Submonoid R

/-- a member of the image of the denominator submonoid in its localization -/
abbrev JBInvertedDenominatorSource : Type _ := Σ z : JBInvertedDenominatorBase, ↥(z.2.map (algebraMap z.1 (Localization z.2)))
/-- a member of the inverse submonoid -/
abbrev JBInvertedDenominatorTarget : Type _ := Σ z : JBInvertedDenominatorBase, ↥(IsLocalization.invSubmonoid z.2 (Localization z.2))
noncomputable abbrev JBInvertedDenominatorEquiv : JBInvertedDenominatorSource ≃ JBInvertedDenominatorTarget := Equiv.sigmaCongrRight fun z => (IsLocalization.equivInvSubmonoid z.2 (Localization z.2)).toEquiv
noncomputable abbrev JBInvertedDenominatorForward (x : JBInvertedDenominatorSource) : JBInvertedDenominatorTarget := JBInvertedDenominatorEquiv x
noncomputable abbrev JBInvertedDenominatorBackward (x : JBInvertedDenominatorTarget) : JBInvertedDenominatorSource := JBInvertedDenominatorEquiv.symm x
/-- an element of the fraction field of a unique factorization domain -/
abbrev JBFractionCoprime : Type _ := Σ R : CommRingCat.{0}, Σ h : PLift (IsDomain R), let _ := h.down; PLift (UniqueFactorizationMonoid R) × FractionRing R
noncomputable abbrev JBFractionCoprimeProperty (x : JBFractionCoprime) : Prop := by
  rcases x with ⟨R, ⟨h⟩, ⟨u⟩, x⟩
  exact IsRelPrime (IsFractionRing.num R x) (IsFractionRing.den R x).val
/-- a nonzero element of a Noetherian domain of dimension at most one compared in its fraction field -/
abbrev JBOrderExtension : Type _ := Σ R : CommRingCat.{0}, PLift (IsDomain R) × PLift (IsNoetherianRing R) × PLift (Ring.KrullDimLE 1 R) × {x : R // x ≠ 0}
noncomputable abbrev JBOrderExtensionProperty (x : JBOrderExtension) : Prop := by
  rcases x with ⟨R, ⟨h⟩, ⟨u⟩, ⟨k⟩, x, hx⟩
  exact Ring.ordFrac R (algebraMap R (FractionRing R) x) = Ring.ordMonoidWithZeroHom R x
/-- a lift from the perfection of a quotient of an adically complete ring -/
abbrev JBPerfectLift0 : Type _ := Σ R : CommRingCat.{0}, Σ I : Ideal R, Σ p : ℕ, PLift (Fact p.Prime) × PLift (CharP (R ⧸ I) p) × PLift (IsAdicComplete I R) × Perfection (R ⧸ I) p
noncomputable abbrev JBPerfectLift0Property (x : JBPerfectLift0) : Prop := by
  rcases x with ⟨R, I, p, ⟨hp⟩, ⟨hc⟩, ⟨ha⟩, x⟩
  exact Ideal.Quotient.mk I (Perfection.teichmuller p I x) = Perfection.coeff _ p 0 x
/-- a lift from the perfection of a quotient of an adically complete ring -/
abbrev JBPerfectLift1 : Type _ := Σ R : CommRingCat.{0}, Σ I : Ideal R, Σ p : ℕ, PLift (Fact p.Prime) × PLift (CharP (R ⧸ I) p) × PLift (IsAdicComplete I R) × Perfection (R ⧸ I) p
noncomputable abbrev JBPerfectLift1Property (x : JBPerfectLift1) : Prop := by
  rcases x with ⟨R, I, p, ⟨hp⟩, ⟨hc⟩, ⟨ha⟩, x⟩
  exact Ideal.Quotient.mk I (Perfection.teichmuller₀ p I x) = Perfection.coeff _ p 0 x
/-- the integral and rational structure polynomials of an integral operation at a prime -/
abbrev JBWittExtension : Type _ := Σ X : Type, Σ p : ℕ, PLift (Fact p.Prime) × MvPolynomial X ℤ × ℕ
noncomputable abbrev JBWittExtensionProperty (x : JBWittExtension) : Prop := by
  rcases x with ⟨X, p, ⟨hp⟩, f, n⟩
  exact MvPolynomial.map (Int.castRingHom ℚ) (wittStructureInt p f n) = wittStructureRat p (MvPolynomial.map (Int.castRingHom ℚ) f) n
/-- a coordinate over a ring in which the index parameter is invertible -/
abbrev JBWittReconstruction : Type _ := Σ R : CommRingCat.{0}, Σ p : ℕ, Invertible (p : R) × ℕ
noncomputable abbrev JBWittReconstructionProperty (x : JBWittReconstruction) : Prop := by
  rcases x with ⟨R, p, hp, n⟩
  exact MvPolynomial.bind₁ (xInTermsOfW p R) (wittPolynomial p R n) = MvPolynomial.X n
/-- the coordinate polynomials of one substituted in a Witt polynomial at a prime -/
abbrev JBWittOne : Type _ := Σ p : ℕ, PLift (Fact p.Prime) × ℕ
noncomputable abbrev JBWittOneProperty (x : JBWittOne) : Prop := by
  rcases x with ⟨p, ⟨hp⟩, n⟩
  exact MvPolynomial.bind₁ WittVector.onePoly (wittPolynomial p ℤ n) = 1
/-- a coefficient indexed by a member of the finite truncation set -/
abbrev JBTruncCoefficient : Type _ := Σ R : CommRingCat.{0}, Σ X : Type, Σ s : Finset (X →₀ ℕ), ↥s × MvPowerSeries X R
noncomputable abbrev JBTruncCoefficientProperty (x : JBTruncCoefficient) : Prop := by
  rcases x with ⟨R, X, s, m, f⟩
  exact (MvPowerSeries.truncFinset R s f).coeff m.val = f.coeff m.val
/-- the lexicographic order of a series in finitely many ordered variables -/
abbrev JBLexSeries : Type _ := Σ R : CommRingCat.{0}, Σ n : ℕ, MvPowerSeries (Fin n) R
noncomputable abbrev JBLexSeriesProperty (x : JBLexSeries) : Prop := by
  rcases x with ⟨R, n, f⟩
  exact MvPowerSeries.lexOrder f = ⊤ ↔ f = 0
/-- the indicated coordinate after retaining the entries satisfying a predicate -/
abbrev JBWittSelect : Type _ := Σ R : CommRingCat.{0}, Σ p : ℕ, (ℕ → Prop) × WittVector p R × ℕ
noncomputable abbrev JBWittSelectProperty (x : JBWittSelect) : Prop := by
  rcases x with ⟨R, p, P, x, n⟩
  exact (WittVector.select P x).coeff n = MvPolynomial.aeval x.coeff (WittVector.selectPoly P n)
/-- a polynomial with coefficients in a commutative algebra -/
abbrev JBPolyAlgReconstruction : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Polynomial A
noncomputable abbrev JBPolyAlgReconstructionProperty (x : JBPolyAlgReconstruction) : Prop := by
  rcases x with ⟨R, A, h, x⟩
  exact PolyEquivTensor.toFunAlgHom R A (PolyEquivTensor.invFun R A x) = x
/-- the linear reconstruction of a polynomial from its tensor representation -/
abbrev JBPolyLinearReconstruction : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Polynomial A
noncomputable abbrev JBPolyLinearReconstructionProperty (x : JBPolyLinearReconstruction) : Prop := by
  rcases x with ⟨R, A, h, x⟩
  exact PolyEquivTensor.toFunLinear R A (polyEquivTensor' R A x) = x
/-- a matrix with coefficients in a commutative algebra -/
abbrev JBMatrixAlgReconstruction : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ n : ℕ, Matrix (Fin n) (Fin n) A
noncomputable abbrev JBMatrixAlgReconstructionProperty (x : JBMatrixAlgReconstruction) : Prop := by
  rcases x with ⟨R, A, h, n, x⟩
  exact MatrixEquivTensor.toFunAlgHom (Fin n) R A (MatrixEquivTensor.invFun (Fin n) R A x) = x
/-- the linear reconstruction of a matrix from its tensor representation -/
abbrev JBMatrixLinearReconstruction : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ n : ℕ, Matrix (Fin n) (Fin n) A
noncomputable abbrev JBMatrixLinearReconstructionProperty (x : JBMatrixLinearReconstruction) : Prop := by
  rcases x with ⟨R, A, h, n, x⟩
  exact MatrixEquivTensor.toFunLinear (Fin n) R A (matrixEquivTensor (Fin n) R A x) = x
/-- a tensor of square matrices over a commutative star ring -/
abbrev JBKronAdjoint0 : Type _ := Σ R : CommRingCat.{0}, Σ _s : StarRing R, Σ m : ℕ, Σ n : ℕ, TensorProduct R (Matrix (Fin m) (Fin m) R) (Matrix (Fin n) (Fin n) R)
noncomputable abbrev JBKronAdjoint0Property (x : JBKronAdjoint0) : Prop := by
  rcases x with ⟨R, s, m, n, x⟩
  exact let e := Matrix.kroneckerStarAlgEquiv (Fin m) (Fin n) R; e (star x) = star (e x)
/-- a tensor of square matrices over a commutative star ring -/
abbrev JBKronAdjoint1 : Type _ := Σ R : CommRingCat.{0}, Σ _s : StarRing R, Σ m : ℕ, Σ n : ℕ, TensorProduct R (Matrix (Fin m) (Fin m) R) (Matrix (Fin n) (Fin n) R)
noncomputable abbrev JBKronAdjoint1Property (x : JBKronAdjoint1) : Prop := by
  rcases x with ⟨R, s, m, n, x⟩
  exact let e := Matrix.kroneckerTMulStarAlgEquiv (Fin m) (Fin n) R R R R; e (star x) = star (e x)
/-- a tensor of square matrices over a commutative ring -/
abbrev JBKronAdjoint2 : Type _ := Σ R : CommRingCat.{0}, Σ m : ℕ, Σ n : ℕ, TensorProduct R (Matrix (Fin m) (Fin m) R) (Matrix (Fin n) (Fin n) R)
noncomputable abbrev JBKronAdjoint2Property (x : JBKronAdjoint2) : Prop := by
  rcases x with ⟨R, m, n, x⟩
  exact let e := Matrix.kroneckerTMulAlgEquiv (Fin m) (Fin n) R R R R; e (x*x) = e x * e x
/-- a coefficient of a polynomial over a differential ring -/
abbrev JBDiffCoeff : Type _ := Σ A : CommRingCat.{0}, Differential A × Polynomial A × ℕ
noncomputable abbrev JBDiffCoeffProperty (x : JBDiffCoeff) : Prop := by
  rcases x with ⟨A, d, p, n⟩
  exact (Differential.mapCoeffs p).coeff n = Differential.deriv (p.coeff n)
/-- a polynomial prescribing the derivative of the variable -/
abbrev JBImplicitDiff : Type _ := Σ A : CommRingCat.{0}, Differential A × Polynomial A
noncomputable abbrev JBImplicitDiffProperty (x : JBImplicitDiff) : Prop := by
  rcases x with ⟨A, d, v⟩
  exact Differential.implicitDeriv v Polynomial.X = v
/-- the linear and function presentations of a derivation at an argument -/
abbrev JBForgetDerivation : Type _ := Σ A : CommRingCat.{0}, Derivation ℤ A A × A
noncomputable abbrev JBForgetDerivationProperty (x : JBForgetDerivation) : Prop := by
  rcases x with ⟨A, d, x⟩
  exact Derivation.coeAddMonoidHom d x = Derivation.coeFnAddMonoidHom d x
/-- restriction of a derivation along the structure map -/
abbrev JBRestrictDerivation : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Algebra A B × Derivation ℤ B B
noncomputable abbrev JBRestrictDerivationProperty (x : JBRestrictDerivation) : Prop := by
  rcases x with ⟨A, B, h, d⟩
  exact Derivation.compAlgebraMapL ℤ A B B d = Derivation.compAlgebraMap A d
/-- postcomposition with a linear automorphism -/
abbrev JBCodomainDerivation : Type _ := Σ A : CommRingCat.{0}, (A ≃ₗ[A] A) × Derivation ℤ A A
noncomputable abbrev JBCodomainDerivationProperty (x : JBCodomainDerivation) : Prop := by
  rcases x with ⟨A, e, d⟩
  exact (LinearEquiv.compDer e).symm (LinearEquiv.compDer e d) = d
/-- a pair of compatible derivations and a base ring element -/
abbrev JBCoupledDerivations : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, ↥(Derivation.couple ℤ A B) × A
noncomputable abbrev JBCoupledDerivationsProperty (x : JBCoupledDerivations) : Prop := by
  rcases x with ⟨A, B, h, x, a⟩
  exact x.val.1 (Algebra.ofId A B a) = Algebra.ofId A B (x.val.2 a)
/-- a pair with the equality of the composites along the structure map -/
abbrev JBCouplingData : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, Σ x : Derivation ℤ B B, Σ y : Derivation ℤ A A, PLift (x ∘ Algebra.ofId A B = Algebra.ofId A B ∘ y)
noncomputable abbrev JBCouplingDataProperty (x : JBCouplingData) : Prop := by
  rcases x with ⟨A, B, h, x, y, ⟨e⟩⟩
  exact (Derivation.Compatible.mk x y e).val = (x,y)
/-- a derivation into a square zero ideal and a point of the base ring -/
abbrev JBSqLift : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, Σ I : Ideal B, PLift (I ^ 2 = ⊥) × Derivation ℤ A I × A
noncomputable abbrev JBSqLiftProperty (x : JBSqLift) : Prop := by
  rcases x with ⟨A, B, h, I, ⟨hi⟩, d, x⟩
  exact Ideal.Quotient.mk I (liftOfDerivationToSquareZero I hi d x) = algebraMap A (B ⧸ I) x
/-- a derivation and the associated lift -/
abbrev JBSqRecover : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, Σ I : Ideal B, PLift (I ^ 2 = ⊥) × Derivation ℤ A I
noncomputable abbrev JBSqRecoverProperty (x : JBSqRecover) : Prop := by
  rcases x with ⟨A, B, h, I, ⟨hi⟩, d⟩
  exact let f := derivationToSquareZeroEquivLift I hi d; derivationToSquareZeroOfLift I hi f.val f.property = d
/-- two maps equal modulo an ideal evaluated at one argument -/
abbrev JBSqDifference : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ I : Ideal B, Σ f : A →ₐ[ℤ] B, Σ g : A →ₐ[ℤ] B, PLift ((Ideal.Quotient.mkₐ ℤ I).comp f = (Ideal.Quotient.mkₐ ℤ I).comp g) × A
noncomputable abbrev JBSqDifferenceProperty (x : JBSqDifference) : Prop := by
  rcases x with ⟨A, B, I, f, g, ⟨e⟩, x⟩
  exact (diffToIdealOfQuotientCompEq I f g e x).val = f x - g x
/-- a surjective ring map whose kernel is stable under the derivation -/
abbrev JBDescendSurjective : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ f : A →ₐ[ℤ] B, Σ d : Derivation ℤ A A, PLift (Function.Surjective f) × PLift (∀ x, f x = 0 → f (d x) = 0) × A
noncomputable abbrev JBDescendSurjectiveProperty (x : JBDescendSurjective) : Prop := by
  rcases x with ⟨A, B, f, d, ⟨hf⟩, ⟨hd⟩, x⟩
  exact Derivation.liftOfSurjective (d := d) hf hd (f x) = f (d x)
/-- a surjective ring map with chosen section whose kernel is stable under the derivation -/
abbrev JBDescendRightInverse : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ f : A →ₐ[ℤ] B, Σ s : B → A, Σ d : Derivation ℤ A A, PLift (Function.RightInverse s f) × PLift (∀ x, f x = 0 → f (d x) = 0) × A
noncomputable abbrev JBDescendRightInverseProperty (x : JBDescendRightInverse) : Prop := by
  rcases x with ⟨A, B, f, s, d, ⟨hf⟩, ⟨hd⟩, x⟩
  exact Derivation.liftOfRightInverse (d := d) hf hd (f x) = f (d x)
/-- a linear map and a pair of modules whose tensor product is identified with the base -/
abbrev JBleftCancellation : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, (TensorProduct R M N ≃ₗ[R] R) × (P →ₗ[R] Q)
noncomputable abbrev JBleftCancellationProperty (x : JBleftCancellation) : Prop := by
  rcases x with ⟨R, M, N, P, Q, e, f⟩
  exact (Module.Invertible.leftCancelEquiv Q e).toLinearMap.comp (((f.lTensor N).lTensor M).comp (Module.Invertible.leftCancelEquiv P e).symm.toLinearMap) = f
/-- a linear map and a pair of modules whose tensor product is identified with the base -/
abbrev JBrightCancellation : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, (TensorProduct R M N ≃ₗ[R] R) × (P →ₗ[R] Q)
noncomputable abbrev JBrightCancellationProperty (x : JBrightCancellation) : Prop := by
  rcases x with ⟨R, M, N, P, Q, e, f⟩
  exact (Module.Invertible.rightCancelEquiv Q e).toLinearMap.comp (((f.rTensor M).rTensor N).comp (Module.Invertible.rightCancelEquiv P e).symm.toLinearMap) = f
/-- a linear map and a pair of modules whose tensor product is identified with the base -/
abbrev JBrightwardCancellation : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, (TensorProduct R M N ≃ₗ[R] R) × (P →ₗ[R] Q)
noncomputable abbrev JBrightwardCancellationProperty (x : JBrightwardCancellation) : Prop := by
  rcases x with ⟨R, M, N, P, Q, e, f⟩
  exact Module.Invertible.rTensorInv P Q e (Module.Invertible.rTensorEquiv P Q e f) = f
/-- a pair of linear maps between invertible modules with the given one sided inverse -/
abbrev JBInvertibleLeft : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ f : M →ₗ[R] N, Σ g : N →ₗ[R] M, PLift (Module.Invertible R M) × PLift (Module.Invertible R N) × PLift (Function.LeftInverse f g)
noncomputable abbrev JBInvertibleLeftProperty (x : JBInvertibleLeft) : Prop := by
  rcases x with ⟨R, M, N, f, g, ⟨hm⟩, ⟨hn⟩, ⟨h⟩⟩
  exact ∀ x, g (Module.Invertible.linearEquivOfLeftInverse h x) = x
/-- a pair of linear maps between invertible modules with the given one sided inverse -/
abbrev JBInvertibleRight : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ f : M →ₗ[R] N, Σ g : N →ₗ[R] M, PLift (Module.Invertible R M) × PLift (Module.Invertible R N) × PLift (Function.RightInverse f g)
noncomputable abbrev JBInvertibleRightProperty (x : JBInvertibleRight) : Prop := by
  rcases x with ⟨R, M, N, f, g, ⟨hm⟩, ⟨hn⟩, ⟨h⟩⟩
  exact ∀ x, Module.Invertible.linearEquivOfRightInverse h (g x) = x
/-- an evaluation tensor for an invertible module -/
abbrev JBPicEvaluation : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, PLift (Module.Invertible R M) × TensorProduct R (Module.Dual R M) M
noncomputable abbrev JBPicEvaluationProperty (x : JBPicEvaluation) : Prop := by
  rcases x with ⟨R, M, ⟨h⟩, x⟩
  exact let e := Module.Invertible.linearEquiv R M; e.symm (e x) = x
/-- a vector in the first factor of an inverse pair -/
abbrev JBPicDual : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, (TensorProduct R M N ≃ₗ[R] R) × M
noncomputable abbrev JBPicDualProperty (x : JBPicDual) : Prop := by
  rcases x with ⟨R, M, N, e, x⟩
  exact let d := Module.Invertible.linearEquivDual e; d.symm (d x) = x
/-- two invertible submodules in a faithful commutative algebra -/
abbrev JBPicProduct : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, PLift (FaithfulSMul R A) × (Submodule R A)ˣ × (Submodule R A)ˣ
noncomputable abbrev JBPicProductProperty (x : JBPicProduct) : Prop := by
  rcases x with ⟨R, A, h, ⟨hf⟩, I, J⟩
  exact Submodule.unitsToPic R A (I * J) = Submodule.unitsToPic R A I * Submodule.unitsToPic R A J
/-- multiplication on the indicated tensor of invertible submodules in a faithful algebra -/
abbrev JBPicTensor0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, PLift (FaithfulSMul R A) × (Submodule R A)ˣ × (Submodule R A)ˣ
noncomputable abbrev JBPicTensor0Property (x : JBPicTensor0) : Prop := by
  rcases x with ⟨R, A, h, ⟨hf⟩, I, J⟩
  exact Function.Bijective (Submodule.tensorEquivMul I J)
/-- multiplication on the indicated tensor of invertible submodules in a faithful algebra -/
abbrev JBPicTensor1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, PLift (FaithfulSMul R A) × (Submodule R A)ˣ
noncomputable abbrev JBPicTensor1Property (x : JBPicTensor1) : Prop := by
  rcases x with ⟨R, A, h, ⟨hf⟩, I⟩
  exact Function.Bijective (Submodule.tensorInvEquiv I)
/-- a flat module trivialized over a faithful algebra -/
abbrev JBFlatRealize0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, PLift (Module.Flat R M) × PLift (FaithfulSMul R A) × (TensorProduct R A M ≃ₗ[A] A)
noncomputable abbrev JBFlatRealize0Property (x : JBFlatRealize0) : Prop := by
  rcases x with ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e⟩
  exact Function.Injective (Module.Flat.toAlgebra e)
/-- a flat module trivialized over a faithful algebra -/
abbrev JBFlatRealize1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, PLift (Module.Flat R M) × PLift (FaithfulSMul R A) × (TensorProduct R A M ≃ₗ[A] A)
noncomputable abbrev JBFlatRealize1Property (x : JBFlatRealize1) : Prop := by
  rcases x with ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e⟩
  exact ∀ x : Module.Flat.submoduleAlgebra e, (Module.Flat.submoduleAlgebraEquiv e).symm (Module.Flat.submoduleAlgebraEquiv e x) = x
/-- a flat module trivialized over a faithful algebra -/
abbrev JBFlatRealize2 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, PLift (Module.Flat R M) × PLift (FaithfulSMul R A) × (TensorProduct R A M ≃ₗ[A] A)
noncomputable abbrev JBFlatRealize2Property (x : JBFlatRealize2) : Prop := by
  rcases x with ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e⟩
  exact Function.Bijective (Module.Flat.tensorSubmoduleAlgebraEquiv e)
/-- a flat module trivialized over a faithful algebra and a submodule of the algebra -/
abbrev JBFlatRealize3 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, PLift (Module.Flat R M) × PLift (FaithfulSMul R A) × (TensorProduct R A M ≃ₗ[A] A) × Submodule R A
noncomputable abbrev JBFlatRealize3Property (x : JBFlatRealize3) : Prop := by
  rcases x with ⟨R, A, h, M, ⟨hm⟩, ⟨hf⟩, e, I⟩
  exact Function.Bijective (Module.Flat.tensorSubmoduleAlgebraEquivMul e I)
/-- an endomorphism, a pair of modules and vectors in each -/
abbrev JBEndTensorl : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Module.End R M × M × N
noncomputable abbrev JBEndTensorlProperty (x : JBEndTensorl) : Prop := by
  rcases x with ⟨R, M, N, f, x, y⟩
  exact Module.End.lTensorAlgHom R M N f (TensorProduct.tmul R y x) = TensorProduct.tmul R y (f x)
/-- an endomorphism, a pair of modules and vectors in each -/
abbrev JBEndTensorr : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Module.End R M × M × N
noncomputable abbrev JBEndTensorrProperty (x : JBEndTensorr) : Prop := by
  rcases x with ⟨R, M, N, f, x, y⟩
  exact Module.End.rTensorAlgHom R M N f (TensorProduct.tmul R x y) = TensorProduct.tmul R (f x) y
/-- two endomorphisms and a pair of vectors -/
abbrev JBEndTensorBoth : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Module.End R M × Module.End R N × M × N
noncomputable abbrev JBEndTensorBothProperty (x : JBEndTensorBoth) : Prop := by
  rcases x with ⟨R, M, N, f, g, x, y⟩
  exact Module.endTensorEndAlgHom (R := R) (S := R) (A := R) (M := M) (N := N) (TensorProduct.tmul R f g) (TensorProduct.tmul R x y) = TensorProduct.tmul R (f x) (g y)
/-- a functional valued in an algebra and an elementary tensor -/
abbrev JBExtensionPure : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, (M →ₗ[R] A) × A × M
noncomputable abbrev JBExtensionPureProperty (x : JBExtensionPure) : Prop := by
  rcases x with ⟨R, A, h, M, f, a, x⟩
  exact LinearMap.liftBaseChange A f (TensorProduct.tmul R a x) = a * f x
/-- a base linear map from a module to an algebra -/
abbrev JBExtensionEquiv : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, (M →ₗ[R] A)
noncomputable abbrev JBExtensionEquivProperty (x : JBExtensionEquiv) : Prop := by
  rcases x with ⟨R, A, h, M, f⟩
  exact (LinearMap.liftBaseChangeEquiv A).symm (LinearMap.liftBaseChangeEquiv A f) = f
/-- a tensor extension comparison viewed as a tensor -/
abbrev JBExtensionEnd : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, TensorProduct R A (Module.End R M)
noncomputable abbrev JBExtensionEndProperty (x : JBExtensionEnd) : Prop := by
  rcases x with ⟨R, A, h, M, f⟩
  exact LinearMap.tensorProductEnd R A M f = LinearMap.tensorProduct R A M M f
/-- a scalar and an element of a finite product of algebras -/
abbrev JBRingTensorFamily : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ n : ℕ, Σ B : Fin n → CommRingCat.{0}, (∀ i, Algebra R (B i)) × A × (∀ i, ↥(B i))
noncomputable abbrev JBRingTensorFamilyProperty (x : JBRingTensorFamily) : Prop := by
  rcases x with ⟨R, A, h, n, B, k, a, x⟩
  exact Algebra.TensorProduct.piRight R R A (fun i => ↥(B i)) (TensorProduct.tmul R a x) = fun i => TensorProduct.tmul R a (x i)
/-- a tensor with a product of algebras and a chosen coordinate -/
abbrev JBRingTensorProjection : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ I : Type, Σ B : I → CommRingCat.{0}, (∀ i, Algebra R (B i)) × A × (∀ i, ↥(B i)) × I
noncomputable abbrev JBRingTensorProjectionProperty (x : JBRingTensorProjection) : Prop := by
  rcases x with ⟨R, A, h, I, B, k, a, x, i⟩
  exact Algebra.TensorProduct.piRightHom R R A (fun j => ↥(B j)) (TensorProduct.tmul R a x) i = TensorProduct.tmul R a (x i)
/-- a scalar and a pair of algebra elements -/
abbrev JBRingTensorPair : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, A × A × A
noncomputable abbrev JBRingTensorPairProperty (x : JBRingTensorPair) : Prop := by
  rcases x with ⟨R, A, h, a, b, c⟩
  exact Algebra.TensorProduct.prodRight R R A A A (TensorProduct.tmul R a (b,c)) = (TensorProduct.tmul R a b, TensorProduct.tmul R a c)
/-- two factors in the same commutative algebra -/
abbrev JBRingTensorCommute : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, A × A
noncomputable abbrev JBRingTensorCommuteProperty (x : JBRingTensorCommute) : Prop := by
  rcases x with ⟨R, A, h, a, b⟩
  exact Algebra.TensorProduct.commRight R A A (TensorProduct.tmul R a b) = TensorProduct.tmul R b a
/-- an elementary tensor of two pairs over the same base -/
abbrev JBRingTensorReorder : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, A × A × A × A
noncomputable abbrev JBRingTensorReorderProperty (x : JBRingTensorReorder) : Prop := by
  rcases x with ⟨R, A, h, a, b, c, d⟩
  exact Algebra.TensorProduct.tensorTensorTensorComm R R R R A A A A (TensorProduct.tmul R (TensorProduct.tmul R a b) (TensorProduct.tmul R c d)) = TensorProduct.tmul R (TensorProduct.tmul R a c) (TensorProduct.tmul R b d)
/-- two automorphisms and an elementary tensor -/
abbrev JBRingTensorCongruence : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A ≃ₐ[R] A) × (A ≃ₐ[R] A) × A × A
noncomputable abbrev JBRingTensorCongruenceProperty (x : JBRingTensorCongruence) : Prop := by
  rcases x with ⟨R, A, h, f, g, a, b⟩
  exact Algebra.TensorProduct.congr f g (TensorProduct.tmul R a b) = TensorProduct.tmul R (f a) (g b)
/-- two endomorphisms of a commutative algebra evaluated on separate tensor factors -/
abbrev JBPairing0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A →ₐ[R] A) × (A →ₐ[R] A) × A × A
noncomputable abbrev JBPairing0Property (x : JBPairing0) : Prop := by
  rcases x with ⟨R, A, h, f, g, a, b⟩
  exact Algebra.TensorProduct.productMap f g (TensorProduct.tmul R a b) = f a * g b
/-- two endomorphisms of a commutative algebra evaluated on separate tensor factors -/
abbrev JBPairing1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A →ₐ[R] A) × (A →ₐ[R] A) × A × A
noncomputable abbrev JBPairing1Property (x : JBPairing1) : Prop := by
  rcases x with ⟨R, A, h, f, g, a, b⟩
  exact Algebra.TensorProduct.productLeftAlgHom f g (TensorProduct.tmul R a b) = f a * g b
/-- two endomorphisms of a commutative algebra evaluated on separate tensor factors -/
abbrev JBPairing2 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A →ₐ[R] A) × (A →ₐ[R] A) × A × A
noncomputable abbrev JBPairing2Property (x : JBPairing2) : Prop := by
  rcases x with ⟨R, A, h, f, g, a, b⟩
  exact Algebra.TensorProduct.lift f g (fun _ _ => Commute.all _ _) (TensorProduct.tmul R a b) = f a * g b
/-- a base algebra endomorphism lifted across a tensor product -/
abbrev JBAdjunctionInput0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A →ₐ[R] A)
noncomputable abbrev JBAdjunctionInput0Property (x : JBAdjunctionInput0) : Prop := by
  rcases x with ⟨R, A, h, f⟩
  exact let e := AlgHom.liftEquiv R A A A; e.symm (e f) = f
/-- a base algebra endomorphism lifted across a tensor product -/
abbrev JBAdjunctionInput1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A →ₐ[R] A)
noncomputable abbrev JBAdjunctionInput1Property (x : JBAdjunctionInput1) : Prop := by
  rcases x with ⟨R, A, h, f⟩
  exact let e := Algebra.TensorProduct.liftEquivRight R A A A; e.symm (e f) = f
/-- an algebra endomorphism pair with commuting images -/
abbrev JBAdjunctionInput2 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, {fg : (A →ₐ[R] A) × (A →ₐ[R] A) // ∀ x y, Commute (fg.1 x) (fg.2 y)}
noncomputable abbrev JBAdjunctionInput2Property (x : JBAdjunctionInput2) : Prop := by
  rcases x with ⟨R, A, h, f⟩
  exact let e := Algebra.TensorProduct.liftEquiv (R := R) (S := R) (A := A) (B := A) (C := A); e.symm (e f) = f
/-- a ring map between bases and a compatible map between algebras at two elements -/
abbrev JBRingTensorHom : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra R A, Σ _k : Algebra S B, Σ f : R →+* S, Σ g : A →+* B, PLift (g.comp (algebraMap R A) = (algebraMap S B).comp f) × A × A
noncomputable abbrev JBRingTensorHomProperty (x : JBRingTensorHom) : Prop := by
  rcases x with ⟨R, S, A, B, h, k, f, g, ⟨e⟩, x, y⟩
  exact Algebra.TensorProduct.mapRingHom f g g e e (TensorProduct.tmul R x y) = TensorProduct.tmul S (g x) (g y)
/-- an elementary tensor in the tensor square of an algebra with compatible scalar action -/
abbrev JBCompatible0 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, PLift (TensorProduct.CompatibleSMul R S S S) × S × S
noncomputable abbrev JBCompatible0Property (x : JBCompatible0) : Prop := by
  rcases x with ⟨R, S, h, ⟨k⟩, x, y⟩
  exact Algebra.TensorProduct.mapOfCompatibleSMul R S S S S (TensorProduct.tmul S x y) = TensorProduct.tmul R x y
/-- an elementary tensor in the tensor square of an algebra with compatible scalar action -/
abbrev JBCompatible1 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, PLift (TensorProduct.CompatibleSMul R S S S) × S × S
noncomputable abbrev JBCompatible1Property (x : JBCompatible1) : Prop := by
  rcases x with ⟨R, S, h, ⟨k⟩, x, y⟩
  exact Algebra.TensorProduct.equivOfCompatibleSMul R S S S S (TensorProduct.tmul S x y) = TensorProduct.tmul R x y
/-- an elementary tensor in the tensor square of an algebra with compatible scalar action -/
abbrev JBCompatible2 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, PLift (TensorProduct.CompatibleSMul R S S S) × S × S
noncomputable abbrev JBCompatible2Property (x : JBCompatible2) : Prop := by
  rcases x with ⟨R, S, h, ⟨k⟩, x, y⟩
  exact Algebra.TensorProduct.lidOfCompatibleSMul R S S (TensorProduct.tmul R x y) = x * y
/-- an elementary tensor in the tensor square of an algebra with compatible scalar action -/
abbrev JBCompatible3 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, PLift (TensorProduct.CompatibleSMul R S S S) × S × S
noncomputable abbrev JBCompatible3Property (x : JBCompatible3) : Prop := by
  rcases x with ⟨R, S, h, ⟨k⟩, x, y⟩
  exact Algebra.TensorProduct.lmulEquiv R S (TensorProduct.tmul R x y) = x * y
/-- an elementary tensor in the tensor square of an algebra -/
abbrev JBCompatible4 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, S × S
noncomputable abbrev JBCompatible4Property (x : JBCompatible4) : Prop := by
  rcases x with ⟨R, S, h, x, y⟩
  exact Algebra.TensorProduct.lmul'' R (TensorProduct.tmul R x y) = x * y
/-- a tensor in the source of a pushout comparison -/
abbrev JBPushoutMultiply : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _s : Algebra R S, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _i : Algebra S B, Σ _j : Algebra A B, Σ u : PLift (IsScalarTower R S B), Σ v : PLift (IsScalarTower R A B), let _ := u.down; let _ := v.down; PLift (Algebra.IsPushout R S A B) × TensorProduct R S A
noncomputable abbrev JBPushoutMultiplyProperty (x : JBPushoutMultiply) : Prop := by
  rcases x with ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, t⟩
  exact let e := Algebra.IsPushout.equiv R S A B; e.symm (e t) = t
/-- the algebra and module cancellation comparisons at a base element -/
abbrev JBPushoutCancel : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _s : Algebra R S, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _i : Algebra S B, Σ _j : Algebra A B, Σ u : PLift (IsScalarTower R S B), Σ v : PLift (IsScalarTower R A B), let _ := u.down; let _ := v.down; PLift (Algebra.IsPushout R S A B) × A
noncomputable abbrev JBPushoutCancelProperty (x : JBPushoutCancel) : Prop := by
  rcases x with ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, x⟩
  exact Algebra.IsPushout.cancelBaseChangeAlg R S A B A (TensorProduct.tmul A (1 : B) x) = Algebra.IsPushout.cancelBaseChange R S A B A (TensorProduct.tmul A (1 : B) x)
/-- two maps to the pushout and an element of the left source -/
abbrev JBPushoutDesc0 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _s : Algebra R S, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _i : Algebra S B, Σ _j : Algebra A B, Σ u : PLift (IsScalarTower R S B), Σ v : PLift (IsScalarTower R A B), let _ := u.down; let _ := v.down; PLift (Algebra.IsPushout R S A B) × (S →ₐ[R] B) × (A →ₐ[R] B) × S
noncomputable abbrev JBPushoutDesc0Property (x : JBPushoutDesc0) : Prop := by
  rcases x with ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, f, g, x⟩
  exact Algebra.pushoutDesc B f g (fun _ _ => mul_comm _ _) (algebraMap S B x) = f x
/-- two maps to the pushout and an element of the right source -/
abbrev JBPushoutDesc1 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _s : Algebra R S, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _i : Algebra S B, Σ _j : Algebra A B, Σ u : PLift (IsScalarTower R S B), Σ v : PLift (IsScalarTower R A B), let _ := u.down; let _ := v.down; PLift (Algebra.IsPushout R S A B) × (S →ₐ[R] B) × (A →ₐ[R] B) × A
noncomputable abbrev JBPushoutDesc1Property (x : JBPushoutDesc1) : Prop := by
  rcases x with ⟨R, S, A, B, s, a, b, i, j, ⟨u⟩, ⟨v⟩, ⟨h⟩, f, g, x⟩
  exact Algebra.pushoutDesc B f g (fun _ _ => mul_comm _ _) (algebraMap A B x) = g x
/-- a module identified after scalar extension with the algebra and an endomorphism at a point -/
abbrev JBHomBasePair : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, Σ M : ModuleCat.{0} R, Σ α : M →ₗ[R] S, PLift (IsBaseChange S α) × Module.End R M × M
noncomputable abbrev JBHomBasePairProperty (x : JBHomBasePair) : Prop := by
  rcases x with ⟨R, S, h, M, α, ⟨j⟩, f, x⟩
  exact IsBaseChange.linearMapLeftRightHom j α f (α x) = α (f x)
/-- a tensor of endomorphisms of a finite free module with a chosen base change -/
abbrev JBHomBaseRight : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, Σ M : ModuleCat.{0} R, Σ α : M →ₗ[R] S, PLift (IsBaseChange S α) × PLift (Module.Free R M) × PLift (Module.Finite R M) × TensorProduct R S (Module.End R M)
noncomputable abbrev JBHomBaseRightProperty (x : JBHomBaseRight) : Prop := by
  rcases x with ⟨R, S, h, M, α, ⟨j⟩, ⟨hf⟩, ⟨hn⟩, t⟩
  exact IsBaseChange.linearMapRightBaseChangeEquiv M j t = IsBaseChange.linearMapRightBaseChangeHom S M α t
/-- a tensor in the scalar extension of the target of a base change -/
abbrev JBBaseChangeTensor : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, Σ M : ModuleCat.{0} R, Σ α : M →ₗ[R] S, PLift (IsBaseChange S α) × TensorProduct S S S
noncomputable abbrev JBBaseChangeTensorProperty (x : JBBaseChangeTensor) : Prop := by
  rcases x with ⟨R, S, h, M, α, ⟨j⟩, x⟩
  exact let e := IsBaseChange.tensorEquiv j S; e.symm (e x) = x
/-- a base ideal in a scalar extension -/
abbrev JBQuotTensor0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Ideal R
noncomputable abbrev JBQuotTensor0Property (x : JBQuotTensor0) : Prop := by
  rcases x with ⟨R, A, h, I⟩
  exact Function.Bijective (Algebra.TensorProduct.quotIdealMapEquivTensorQuot A I)
/-- a base ideal in a scalar extension -/
abbrev JBQuotTensor1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Ideal R
noncomputable abbrev JBQuotTensor1Property (x : JBQuotTensor1) : Prop := by
  rcases x with ⟨R, A, h, I⟩
  exact Function.Bijective (Algebra.TensorProduct.quotIdealMapEquivQuotTensor A I)
/-- an ideal in one factor of the tensor square of an algebra -/
abbrev JBQuotTensor2 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Ideal A
noncomputable abbrev JBQuotTensor2Property (x : JBQuotTensor2) : Prop := by
  rcases x with ⟨R, A, h, I⟩
  exact Function.Bijective (Algebra.TensorProduct.tensorQuotientEquiv (R := R) R A A I)
/-- an ideal in one factor of the tensor square of an algebra -/
abbrev JBQuotTensor3 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Ideal A
noncomputable abbrev JBQuotTensor3Property (x : JBQuotTensor3) : Prop := by
  rcases x with ⟨R, A, h, I⟩
  exact Function.Bijective (Algebra.TensorProduct.quotientTensorEquiv (R := R) R A A I)
/-- a basis and a chosen index after extending scalars -/
abbrev JBExtendedBasis : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, Σ I : Type, Module.Basis I R M × I
noncomputable abbrev JBExtendedBasisProperty (x : JBExtendedBasis) : Prop := by
  rcases x with ⟨R, A, h, M, I, b, i⟩
  exact Algebra.TensorProduct.basis A b i = TensorProduct.tmul R (1 : A) (b i)
/-- the difference of the two inclusions evaluated on a scalar from the base ring -/
abbrev JBDifferenceScalar : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, R
noncomputable abbrev JBDifferenceScalarProperty (x : JBDifferenceScalar) : Prop := by
  rcases x with ⟨R, A, h, x⟩
  exact Algebra.TensorProduct.includeLeftSubRight R A (algebraMap R A x) = 0
/-- base change of a finite power of the ground ring -/
abbrev JBCoordChange : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, ℕ
noncomputable abbrev JBCoordChangeProperty (x : JBCoordChange) : Prop := by
  rcases x with ⟨R, A, h, n⟩
  exact Function.Bijective (Algebra.TensorProduct.piScalarRight R R A (Fin n))
/-- a tensor with a multivariate polynomial and a selected monomial -/
abbrev JBRingTensorCoeff : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ X : Type, A × MvPolynomial X A × (X →₀ ℕ)
noncomputable abbrev JBRingTensorCoeffProperty (x : JBRingTensorCoeff) : Prop := by
  rcases x with ⟨R, A, h, X, a, p, d⟩
  exact (MvPolynomial.rTensorAlgEquiv (TensorProduct.tmul R a p)).coeff d = TensorProduct.tmul R a (p.coeff d)
/-- the two algebra comparisons on an extended multivariate polynomial -/
abbrev JBScalarTensorCoeff : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ X : Type, TensorProduct R A (MvPolynomial X R)
noncomputable abbrev JBScalarTensorCoeffProperty (x : JBScalarTensorCoeff) : Prop := by
  rcases x with ⟨R, A, h, X, p⟩
  exact MvPolynomial.scalarRTensorAlgEquiv (R := R) (N := A) (σ := X) p = MvPolynomial.algebraTensorAlgEquiv R A p
/-- an elementary tensor with two successive scalar factors -/
abbrev JBScalarCancel : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, A × A × A
noncomputable abbrev JBScalarCancelProperty (x : JBScalarCancel) : Prop := by
  rcases x with ⟨R, A, h, a, c, b⟩
  exact Algebra.TensorProduct.cancelBaseChange R A A A A (TensorProduct.tmul A a (TensorProduct.tmul R c b)) = TensorProduct.tmul R (c • a) b
/-- an elementary tensor with a vector in the kernel -/
abbrev JBFlatKerPure : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, Σ f : P →ₗ[R] Q, M × ↥(LinearMap.ker f)
noncomputable abbrev JBFlatKerPureProperty (x : JBFlatKerPure) : Prop := by
  rcases x with ⟨R, M, P, Q, f, m, x⟩
  exact LinearMap.tensorKer R M f (TensorProduct.tmul R m x) = LinearMap.tensorKerBil R M f m x
/-- a tensor of a flat module with the kernel -/
abbrev JBFlatKerInv : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, Σ f : P →ₗ[R] Q, PLift (Module.Flat R M) × TensorProduct R M ↥(LinearMap.ker f)
noncomputable abbrev JBFlatKerInvProperty (x : JBFlatKerInv) : Prop := by
  rcases x with ⟨R, M, P, Q, f, ⟨hf⟩, x⟩
  exact LinearMap.tensorKerInv R M f (LinearMap.tensorKer R M f x) = x
/-- a flat module and the linear kernel -/
abbrev JBFlatKerIso : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, Σ _f : P →ₗ[R] Q, PLift (Module.Flat R M)
noncomputable abbrev JBFlatKerIsoProperty (x : JBFlatKerIso) : Prop := by
  rcases x with ⟨R, M, P, Q, f, ⟨hf⟩⟩
  exact Function.Bijective (LinearMap.tensorKerEquiv R M f)
/-- an elementary tensor with a vector in the equalizer -/
abbrev JBFlatEqLocusPure : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, Σ f : P →ₗ[R] Q, Σ g : P →ₗ[R] Q, M × ↥(LinearMap.eqLocus f g)
noncomputable abbrev JBFlatEqLocusPureProperty (x : JBFlatEqLocusPure) : Prop := by
  rcases x with ⟨R, M, P, Q, f, g, m, x⟩
  exact LinearMap.tensorEqLocus R M f g (TensorProduct.tmul R m x) = LinearMap.tensorEqLocusBil R M f g m x
/-- a tensor of a flat module with the equalizer -/
abbrev JBFlatEqLocusInv : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, Σ f : P →ₗ[R] Q, Σ g : P →ₗ[R] Q, PLift (Module.Flat R M) × TensorProduct R M ↥(LinearMap.eqLocus f g)
noncomputable abbrev JBFlatEqLocusInvProperty (x : JBFlatEqLocusInv) : Prop := by
  rcases x with ⟨R, M, P, Q, f, g, ⟨hf⟩, x⟩
  exact LinearMap.tensorEqLocusInv R M f g (LinearMap.tensorEqLocus R M f g x) = x
/-- a flat module and the linear equalizer -/
abbrev JBFlatEqLocusIso : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ Q : ModuleCat.{0} R, Σ _f : P →ₗ[R] Q, Σ _g : P →ₗ[R] Q, PLift (Module.Flat R M)
noncomputable abbrev JBFlatEqLocusIsoProperty (x : JBFlatEqLocusIso) : Prop := by
  rcases x with ⟨R, M, P, Q, f, g, ⟨hf⟩⟩
  exact Function.Bijective (LinearMap.tensorEqLocusEquiv R M f g)
/-- a submodule over a base with a flat extension -/
abbrev JBFlatSubspace : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, PLift (Module.Flat R A) × Submodule R M
noncomputable abbrev JBFlatSubspaceProperty (x : JBFlatSubspace) : Prop := by
  rcases x with ⟨R, A, h, M, ⟨hf⟩, p⟩
  exact Function.Bijective (Submodule.toBaseChange.toLinearEquiv A p)
/-- two submodules over a faithfully flat extension -/
abbrev JBFaithfulSubspace : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : ModuleCat.{0} R, PLift (Module.FaithfullyFlat R A) × Submodule R M × Submodule R M
noncomputable abbrev JBFaithfulSubspaceProperty (x : JBFaithfulSubspace) : Prop := by
  rcases x with ⟨R, A, h, M, ⟨hf⟩, p, q⟩
  exact Submodule.baseChangeOrderEmbedding R M A p ≤ Submodule.baseChangeOrderEmbedding R M A q ↔ p ≤ q
/-- a surjective map with flat target tensored with a module -/
abbrev JBSurjKernel : Type _ := Σ R : CommRingCat.{0}, Σ _M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ P : ModuleCat.{0} R, Σ f : N →ₗ[R] P, PLift (Module.Flat R P) × PLift (Function.Surjective f)
noncomputable abbrev JBSurjKernelProperty (x : JBSurjKernel) : Prop := by
  rcases x with ⟨R, M, N, P, f, ⟨hp⟩, ⟨hs⟩⟩
  exact Function.Bijective (LinearMap.kerLTensorEquivOfSurjective f hs M)
/-- a tensor with the equalizer of two algebra maps -/
abbrev JBAlgEqComparison : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ f : A →ₐ[R] A, Σ g : A →ₐ[R] A, TensorProduct R A ↥(AlgHom.equalizer f g)
noncomputable abbrev JBAlgEqComparisonProperty (x : JBAlgEqComparison) : Prop := by
  rcases x with ⟨R, A, h, f, g, x⟩
  exact AlgHom.tensorEqualizer R A f g x = AlgHom.tensorEqualizerAux R A f g x
/-- the equalizer comparison for two algebra maps after flat extension -/
abbrev JBAlgEqFlat : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ _f : A →ₐ[R] A, Σ _g : A →ₐ[R] A, PLift (Module.Flat R A)
noncomputable abbrev JBAlgEqFlatProperty (x : JBAlgEqFlat) : Prop := by
  rcases x with ⟨R, A, h, f, g, ⟨hf⟩⟩
  exact Function.Bijective (AlgHom.tensorEqualizerEquiv R A f g)
/-- a surjective map of algebras with target flat over the base and another algebra -/
abbrev JBAlgKerFlat : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ T : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _s : Algebra R S, Σ _t : Algebra R T, Σ _a : Algebra R A, Σ _b : Algebra S T, PLift (IsScalarTower R S T) × PLift (Module.Flat R T) × PLift (Function.Surjective (algebraMap S T))
noncomputable abbrev JBAlgKerFlatProperty (x : JBAlgKerFlat) : Prop := by
  rcases x with ⟨R, S, T, A, s, t, a, b, ⟨k⟩, ⟨hf⟩, ⟨hs⟩⟩
  exact Function.Bijective (Algebra.kerTensorProductMapIdToAlgHomEquiv R S T A hs)
/-- the difference of the two elementary tensors associated with an algebra element -/
abbrev JBKaehlerDifference : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S × S
noncomputable abbrev JBKaehlerDifferenceProperty (x : JBKaehlerDifference) : Prop := by
  rcases x with ⟨R, S, h, x⟩
  exact TensorProduct.tmul R (1 : S) x - TensorProduct.tmul R x (1 : S) ∈ KaehlerDifferential.ideal R S
/-- the presentation by symbols indexed by algebra elements -/
abbrev JBKaehlerRelations : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S
noncomputable abbrev JBKaehlerRelationsProperty (x : JBKaehlerRelations) : Prop := by
  rcases x with ⟨R, S, h⟩
  exact LinearMap.ker (Finsupp.linearCombination S (KaehlerDifferential.D R S)) = KaehlerDifferential.kerTotal R S
/-- the algebra and ring identifications after taking the cotangent quotient -/
abbrev JBKaehlerQuot : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S
noncomputable abbrev JBKaehlerQuotProperty (x : JBKaehlerQuot) : Prop := by
  rcases x with ⟨R, S, h⟩
  exact (KaehlerDifferential.quotientCotangentIdeal R S).toRingEquiv = KaehlerDifferential.quotientCotangentIdealRingEquiv R S
/-- the image of a universal differential up a tower -/
abbrev JBKaehlerMap : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra A B, PLift (IsScalarTower R A B) × A
noncomputable abbrev JBKaehlerMapProperty (x : JBKaehlerMap) : Prop := by
  rcases x with ⟨R, A, B, a, b, c, ⟨k⟩, x⟩
  exact KaehlerDifferential.map R R A B (KaehlerDifferential.D R A x) = KaehlerDifferential.D R B (algebraMap A B x)
/-- an elementary tensor in the extended module of differentials -/
abbrev JBKaehlerTensor : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra A B, PLift (IsScalarTower R A B) × B × KaehlerDifferential R A
noncomputable abbrev JBKaehlerTensorProperty (x : JBKaehlerTensor) : Prop := by
  rcases x with ⟨R, A, B, a, b, c, ⟨k⟩, x, y⟩
  exact KaehlerDifferential.mapBaseChange R A B (TensorProduct.tmul A x y) = x • KaehlerDifferential.map R R A B y
/-- a kernel element mapped to the extended module of differentials -/
abbrev JBKaehlerKernel : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra A B, PLift (IsScalarTower R A B) × ↥(RingHom.ker (algebraMap A B))
noncomputable abbrev JBKaehlerKernelProperty (x : JBKaehlerKernel) : Prop := by
  rcases x with ⟨R, A, B, a, b, c, ⟨k⟩, x⟩
  exact KaehlerDifferential.kerToTensor R A B x = TensorProduct.tmul A (1 : B) (KaehlerDifferential.D R A x.val)
/-- a derivation evaluated on the tensor square of its algebra -/
abbrev JBDerTensor : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _s : Algebra R S, Derivation R S S × S × S
noncomputable abbrev JBDerTensorProperty (x : JBDerTensor) : Prop := by
  rcases x with ⟨R, S, s, D, a, b⟩
  exact Derivation.tensorProductTo D (TensorProduct.tmul R a b) = a • D b
/-- a generator of the free presentation of the module of differentials -/
abbrev JBQuotKer : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _s : Algebra R S, S
noncomputable abbrev JBQuotKerProperty (x : JBQuotKer) : Prop := by
  rcases x with ⟨R, S, s, a⟩
  exact KaehlerDifferential.derivationQuotKerTotal R S a = (KaehlerDifferential.kerTotal R S).mkQ (Finsupp.single a 1)
/-- comparison of lifts modulo the cotangent ideal with sections of multiplication modulo the squared diagonal ideal -/
abbrev JBCotangentLift : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Algebra R S
noncomputable abbrev JBCotangentLiftProperty (x : JBCotangentLift) : Prop := by
  rcases x with ⟨R, S, s⟩
  exact Function.Bijective (KaehlerDifferential.endEquivAuxEquiv R S)
/-- an algebra endomorphism at an integral element -/
abbrev JBClosureMorphism : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A →ₐ[R] A) × ↥(integralClosure R A)
noncomputable abbrev JBClosureMorphismProperty (x : JBClosureMorphism) : Prop := by
  rcases x with ⟨R, A, h, f, x⟩
  exact (AlgHom.mapIntegralClosure f x).val = f x.val
/-- an algebra automorphism transporting an integral element -/
abbrev JBClosureAut : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, (A ≃ₐ[R] A) × ↥(integralClosure R A)
noncomputable abbrev JBClosureAutProperty (x : JBClosureAut) : Prop := by
  rcases x with ⟨R, A, h, f, x⟩
  exact (AlgEquiv.mapIntegralClosure f).symm (AlgEquiv.mapIntegralClosure f x) = x
/-- two elements of a finite torsion free extension of integrally closed domains -/
abbrev JBIntTrace : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, PLift (IsDomain A) × PLift (IsIntegrallyClosed A) × PLift (IsDomain B) × PLift (IsIntegrallyClosed B) × PLift (Module.Finite A B) × PLift (Module.IsTorsionFree A B) × B × B
noncomputable abbrev JBIntTraceProperty (x : JBIntTrace) : Prop := by
  rcases x with ⟨A, B, h, ⟨ha⟩, ⟨ca⟩, ⟨hb⟩, ⟨cb⟩, ⟨hf⟩, ⟨ht⟩, x, y⟩
  exact Algebra.intTrace A B (x + y) = Algebra.intTrace A B x + Algebra.intTrace A B y
/-- two elements of a finite torsion free extension of integrally closed domains -/
abbrev JBIntNorm : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, PLift (IsDomain A) × PLift (IsIntegrallyClosed A) × PLift (IsDomain B) × PLift (IsIntegrallyClosed B) × PLift (Module.Finite A B) × PLift (Module.IsTorsionFree A B) × B × B
noncomputable abbrev JBIntNormProperty (x : JBIntNorm) : Prop := by
  rcases x with ⟨A, B, h, ⟨ha⟩, ⟨ca⟩, ⟨hb⟩, ⟨cb⟩, ⟨hf⟩, ⟨ht⟩, x, y⟩
  exact Algebra.intNorm A B (x * y) = Algebra.intNorm A B x * Algebra.intNorm A B y
/-- a chosen integral closure with a distinguished element -/
abbrev JBIntegralModel : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra A B, PLift (IsScalarTower R A B) × PLift (IsIntegralClosure A R B) × A
noncomputable abbrev JBIntegralModelProperty (x : JBIntegralModel) : Prop := by
  rcases x with ⟨R, A, B, a, b, c, ⟨t⟩, ⟨h⟩, x⟩
  exact let e := IsIntegralClosure.equiv R A B (integralClosure R B); e.symm (e x) = x
/-- a lift of a canonical integral element to a chosen integral closure -/
abbrev JBIntegralLift : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra A B, PLift (IsScalarTower R A B) × PLift (IsIntegralClosure A R B) × ↥(integralClosure R B)
noncomputable abbrev JBIntegralLiftProperty (x : JBIntegralLift) : Prop := by
  rcases x with ⟨R, A, B, a, b, c, ⟨t⟩, ⟨h⟩, x⟩
  exact algebraMap A B (IsIntegralClosure.lift R A B x) = algebraMap (integralClosure R B) B x
/-- an algebraic field extension over the fraction field of the base and a field map -/
abbrev JBIntegralGalois0 : Type _ := Σ A : CommRingCat.{0}, Σ K : Type, Σ L : Type, Σ _k : Field K, Σ _l : Field L, Σ _ak : Algebra A K, Σ _kl : Algebra K L, Σ _al : Algebra A L, PLift (IsFractionRing A K) × PLift (IsScalarTower A K L) × PLift (Algebra.IsAlgebraic K L) × (L ≃ₐ[K] L)
noncomputable abbrev JBIntegralGalois0Property (x : JBIntegralGalois0) : Prop := by
  rcases x with ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f⟩
  exact let e := galRestrict A K L (integralClosure A L); e.symm (e f) = f
/-- an algebraic field extension over the fraction field of the base and a field map -/
abbrev JBIntegralGalois1 : Type _ := Σ A : CommRingCat.{0}, Σ K : Type, Σ L : Type, Σ _k : Field K, Σ _l : Field L, Σ _ak : Algebra A K, Σ _kl : Algebra K L, Σ _al : Algebra A L, PLift (IsFractionRing A K) × PLift (IsScalarTower A K L) × PLift (Algebra.IsAlgebraic K L) × (L →ₐ[K] L)
noncomputable abbrev JBIntegralGalois1Property (x : JBIntegralGalois1) : Prop := by
  rcases x with ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f⟩
  exact let e := galRestrictHom A K L (integralClosure A L); e.symm (e f) = f
/-- an algebraic field extension over the fraction field of the base and a field map -/
abbrev JBIntegralGalois2 : Type _ := Σ A : CommRingCat.{0}, Σ K : Type, Σ L : Type, Σ _k : Field K, Σ _l : Field L, Σ _ak : Algebra A K, Σ _kl : Algebra K L, Σ _al : Algebra A L, PLift (IsFractionRing A K) × PLift (IsScalarTower A K L) × PLift (Algebra.IsAlgebraic K L) × (L →ₐ[K] L)
noncomputable abbrev JBIntegralGalois2Property (x : JBIntegralGalois2) : Prop := by
  rcases x with ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f⟩
  exact galLift K L L (galRestrict' A (integralClosure A L) (integralClosure A L) f) = f
/-- an algebraic field extension over the fraction field of the base and an integral closure automorphism with a test element -/
abbrev JBIntegralGalois3 : Type _ := Σ A : CommRingCat.{0}, Σ K : Type, Σ L : Type, Σ _k : Field K, Σ _l : Field L, Σ _ak : Algebra A K, Σ _kl : Algebra K L, Σ _al : Algebra A L, PLift (IsFractionRing A K) × PLift (IsScalarTower A K L) × PLift (Algebra.IsAlgebraic K L) × (↥(integralClosure A L) ≃ₐ[A] ↥(integralClosure A L)) × ↥(integralClosure A L)
noncomputable abbrev JBIntegralGalois3Property (x : JBIntegralGalois3) : Prop := by
  rcases x with ⟨A, K, L, k, l, ak, kl, al, ⟨hf⟩, ⟨ht⟩, ⟨ha⟩, f, x⟩
  exact galLiftEquiv K L L f (algebraMap (integralClosure A L) L x) = algebraMap (integralClosure A L) L (f x)
/-- a basis coordinate for the dual basis in a finite separable extension -/
abbrev JBTraceBasis : Type _ := Σ K : Type, Σ L : Type, Σ _k : Field K, Σ _l : Field L, Σ _h : Algebra K L, Σ I : Type, PLift (FiniteDimensional K L) × PLift (Algebra.IsSeparable K L) × PLift (Finite I) × DecidableEq I × Module.Basis I K L × L × I
noncomputable abbrev JBTraceBasisProperty (x : JBTraceBasis) : Prop := by
  rcases x with ⟨K, L, k, l, h, I, ⟨hf⟩, ⟨hs⟩, ⟨hi⟩, d, b, x, i⟩
  exact (Module.Basis.traceDual b).repr x i = Algebra.traceForm K L x (b i)
/-- an indexed family and a row and embedding of its embedding matrix -/
abbrev JBEmbEntry : Type _ := Σ K : Type, Σ L : Type, Σ _k : Field K, Σ _l : Field L, Σ _h : Algebra K L, Σ I : Type, (I → L) × I × (L →ₐ[K] L)
noncomputable abbrev JBEmbEntryProperty (x : JBEmbEntry) : Prop := by
  rcases x with ⟨K, L, k, l, h, I, b, i, f⟩
  exact Algebra.embeddingsMatrix K L b i f = f (b i)
/-- an embedding matrix with columns indexed by an equivalence -/
abbrev JBEmbIndex : Type _ := Σ K : Type, Σ L : Type, Σ _k : Field K, Σ _l : Field L, Σ _h : Algebra K L, Σ I : Type, (I → L) × (I ≃ (L →ₐ[K] L)) × I × I
noncomputable abbrev JBEmbIndexProperty (x : JBEmbIndex) : Prop := by
  rcases x with ⟨K, L, k, l, h, I, b, e, i, j⟩
  exact Algebra.embeddingsMatrixReindex K L b e i j = e j (b i)
section JBDifferentModels
attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra
/-- the different of a finite torsion free extension of an integrally closed domain with Dedekind target and separable fraction fields -/
abbrev JBDifferentNonzero : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, Σ da : PLift (IsDomain A), Σ db : PLift (IsDedekindDomain B), Σ tf : PLift (Module.IsTorsionFree A B), let _ := da.down; let _ := db.down; let _ := tf.down; PLift (IsIntegrallyClosed A) × PLift (Module.Finite A B) × PLift (Algebra.IsSeparable (FractionRing A) (FractionRing B))
noncomputable abbrev JBDifferentNonzeroProperty (x : JBDifferentNonzero) : Prop := by
  rcases x with ⟨A, B, h, ⟨da⟩, ⟨db⟩, ⟨tf⟩, ⟨ca⟩, ⟨hf⟩, ⟨hs⟩⟩
  exact differentIdeal A B ≠ ⊥
/-- a submodule of the fraction field, compared with its double trace dual -/
abbrev JBTraceDualInclusion : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, Σ da : PLift (IsDomain A), Σ db : PLift (IsDedekindDomain B), Σ tf : PLift (Module.IsTorsionFree A B), let _ := da.down; let _ := db.down; let _ := tf.down; PLift (IsIntegrallyClosed A) × PLift (Module.Finite A B) × PLift (Algebra.IsSeparable (FractionRing A) (FractionRing B)) × Submodule B (FractionRing B)
noncomputable abbrev JBTraceDualInclusionProperty (x : JBTraceDualInclusion) : Prop := by
  rcases x with ⟨A, B, h, ⟨da⟩, ⟨db⟩, ⟨tf⟩, ⟨ca⟩, ⟨hf⟩, ⟨hs⟩, I⟩
  exact I ≤ Submodule.traceDual A (FractionRing A) (Submodule.traceDual A (FractionRing A) I)
/-- a fractional ideal of the Dedekind domain with the indicated finite separable extension -/
abbrev JBFracTraceDual : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _h : Algebra A B, Σ da : PLift (IsDomain A), Σ db : PLift (IsDedekindDomain B), Σ tf : PLift (Module.IsTorsionFree A B), let _ := da.down; let _ := db.down; let _ := tf.down; PLift (IsIntegrallyClosed A) × PLift (Module.Finite A B) × PLift (Algebra.IsSeparable (FractionRing A) (FractionRing B)) × FractionalIdeal (nonZeroDivisors B) (FractionRing B)
noncomputable abbrev JBFracTraceDualProperty (x : JBFracTraceDual) : Prop := by
  rcases x with ⟨A, B, h, ⟨da⟩, ⟨db⟩, ⟨tf⟩, ⟨ca⟩, ⟨hf⟩, ⟨hs⟩, I⟩
  exact FractionalIdeal.dual A (FractionRing A) (FractionalIdeal.dual A (FractionRing A) I) = I
end JBDifferentModels
/-- two units of a Dedekind domain and a positive exponent -/
abbrev JBSelmerUnits : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDedekindDomain R), let _ := hd.down; Σ n : ℕ, PLift (Fact (0 < n)) × Rˣ × Rˣ
noncomputable abbrev JBSelmerUnitsProperty (x : JBSelmerUnits) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, n, ⟨hn⟩, x, y⟩
  exact let f := IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := FractionRing R) (n := n); f (x*y) = f x * f y
/-- the map from units modulo powers to the Selmer group with empty exceptional set -/
abbrev JBSelmerInjective : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDedekindDomain R), let _ := hd.down; Σ n : ℕ, PLift (Fact (0 < n))
noncomputable abbrev JBSelmerInjectiveProperty (x : JBSelmerInjective) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, n, ⟨hn⟩⟩
  exact Function.Injective (IsDedekindDomain.selmerGroup.fromUnitLift (R := R) (K := FractionRing R) (n := n))
/-- a unit mapped into the fraction field modulo powers -/
abbrev JBSelmerMember : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDedekindDomain R), let _ := hd.down; Σ n : ℕ, PLift (Fact (0 < n)) × Rˣ
noncomputable abbrev JBSelmerMemberProperty (x : JBSelmerMember) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, n, ⟨hn⟩, x⟩
  exact (IsDedekindDomain.selmerGroup.fromUnit (R := R) (K := FractionRing R) (n := n) x).val ∈ IsDedekindDomain.selmerGroup (R := R) (K := FractionRing R) (S := ∅) (n := n)
/-- an ideal in a finite torsion free extension of Dedekind domains -/
abbrev JBRelNorm : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, PLift (IsDedekindDomain R) × PLift (IsDedekindDomain S) × PLift (Module.Finite R S) × PLift (Module.IsTorsionFree R S) × Ideal S
noncomputable abbrev JBRelNormProperty (x : JBRelNorm) : Prop := by
  rcases x with ⟨R, S, h, ⟨hr⟩, ⟨hs⟩, ⟨hf⟩, ⟨ht⟩, I⟩
  exact Ideal.spanNorm R I = Ideal.relNorm R I
/-- two ideals in a finite torsion free extension of Dedekind domains -/
abbrev JBRelProduct : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _h : Algebra R S, PLift (IsDedekindDomain R) × PLift (IsDedekindDomain S) × PLift (Module.Finite R S) × PLift (Module.IsTorsionFree R S) × Ideal S × Ideal S
noncomputable abbrev JBRelProductProperty (x : JBRelProduct) : Prop := by
  rcases x with ⟨R, S, h, ⟨hr⟩, ⟨hs⟩, ⟨hf⟩, ⟨ht⟩, I, J⟩
  exact Ideal.relNorm R (I*J) = Ideal.relNorm R I * Ideal.relNorm R J
/-- the induced order map on ideal divisors from a surjection of quotients with Dedekind target ring -/
abbrev JBIdealQuot : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ I : Ideal R, Σ J : Ideal A, Σ f : (R ⧸ I) →+* (A ⧸ J), PLift (IsDedekindDomain A) × PLift (Function.Surjective f)
noncomputable abbrev JBIdealQuotProperty (x : JBIdealQuot) : Prop := by
  rcases x with ⟨R, A, I, J, f, ⟨hd⟩, ⟨hf⟩⟩
  exact Monotone (IsDedekindDomain.idealFactorsFunOfQuotHom hf)
/-- a nonzero element in a principal ideal domain with normalization -/
abbrev JBPrincipalFactor : Type _ := Σ R : CommRingCat.{0}, Σ h : PLift (IsDomain R), let _ := h.down; PLift (IsPrincipalIdealRing R) × NormalizationMonoid R × {x : R // x ≠ 0}
noncomputable abbrev JBPrincipalFactorProperty (x : JBPrincipalFactor) : Prop := by
  rcases x with ⟨R, ⟨h⟩, ⟨hi⟩, hn, x, hx⟩
  exact Function.Bijective (Ideal.normalizedFactorsEquivSpanNormalizedFactors hx)
/-- a torsion free extension to a Dedekind domain and compatible localizations at a nonzero prime of the base -/
abbrev JBLocalPrimes : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ P : CommRingCat.{0}, Σ Q : CommRingCat.{0}, Σ _s : Algebra R S, Σ _p : Algebra R P, Σ _q : Algebra S Q, Σ _i : Algebra P Q, Σ _j : Algebra R Q, Σ p : Ideal R, Σ hp : PLift p.IsPrime, let _ := hp.down; PLift (IsDomain R) × PLift (IsDedekindDomain S) × PLift (Module.IsTorsionFree R S) × PLift (IsLocalization.AtPrime P p) × PLift (IsLocalRing P) × PLift (IsLocalization (Algebra.algebraMapSubmonoid S p.primeCompl) Q) × PLift (IsScalarTower R S Q) × PLift (IsScalarTower R P Q) × PLift (p ≠ ⊥)
noncomputable abbrev JBLocalPrimesProperty (x : JBLocalPrimes) : Prop := by
  rcases x with ⟨R, S, P, Q, s, a, b, i, j, p, ⟨hp⟩, ⟨hr⟩, ⟨hs⟩, ⟨ht⟩, ⟨hl⟩, ⟨hm⟩, ⟨hq⟩, ⟨hu⟩, ⟨hv⟩, ⟨hn⟩⟩
  exact Function.Bijective (IsDedekindDomain.primesOverEquivPrimesOver (S := S) p P Q hn)
/-- a domain and a submonoid of nonzero denominators -/
abbrev JBFractionImage : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDomain R), let _ := hd.down; Σ M : Submonoid R, PLift (M ≤ nonZeroDivisors R)
noncomputable abbrev JBFractionImageProperty (x : JBFractionImage) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, M, ⟨h⟩⟩
  exact Localization.subalgebra.ofField (FractionRing R) M h = Localization.subalgebra (FractionRing R) M h
/-- a scalar mapped into a localization at nonzero denominators -/
abbrev JBLocalizationScalar : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDomain R), let _ := hd.down; Σ M : Submonoid R, PLift (M ≤ nonZeroDivisors R) × R
noncomputable abbrev JBLocalizationScalarProperty (x : JBLocalizationScalar) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, M, ⟨h⟩, x⟩
  exact Localization.mapToFractionRing (FractionRing R) M (Localization M) h (algebraMap R (Localization M) x) = algebraMap R (FractionRing R) x
/-- a domain automorphism lifted to its fraction field at a point -/
abbrev JBFractionAut : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDomain R), let _ := hd.down; (R ≃ₐ[ℤ] R) × FractionRing R
noncomputable abbrev JBFractionAutProperty (x : JBFractionAut) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, f, x⟩
  exact let e := IsFractionRing.algEquivOfAlgEquiv (K := FractionRing R) (L := FractionRing R) f; e.symm (e x) = x
/-- an injective algebra map into a field and a fraction -/
abbrev JBFractionLift : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDomain R), let _ := hd.down; Σ f : R →ₐ[ℤ] FractionRing R, PLift (Function.Injective f) × FractionRing R
noncomputable abbrev JBFractionLiftProperty (x : JBFractionLift) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, f, ⟨hf⟩, x⟩
  exact IsFractionRing.liftAlgHom hf x = IsFractionRing.lift hf x
/-- a fraction compared with its image in the iterated fraction field -/
abbrev JBFractionRepeat : Type _ := Σ R : CommRingCat.{0}, Σ hd : PLift (IsDomain R), let _ := hd.down; FractionRing R
noncomputable abbrev JBFractionRepeatProperty (x : JBFractionRepeat) : Prop := by
  rcases x with ⟨R, ⟨hd⟩, x⟩
  exact let e := IsFractionRing.algEquiv R (FractionRing R) (FractionRing (FractionRing R)); e.symm (e x) = x
/-- an injective algebra endomorphism localized away from an element and its image -/
abbrev JBAwayInjection : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ f : A →ₐ[R] A, PLift (Function.Injective f) × A
noncomputable abbrev JBAwayInjectionProperty (x : JBAwayInjection) : Prop := by
  rcases x with ⟨R, A, h, f, ⟨hf⟩, x⟩
  exact Function.Injective (IsLocalization.Away.mapₐ (Localization.Away x) (Localization.Away (f x)) f x)
/-- localizations of the base and algebra at a submonoid and its image, with an injective endomorphism -/
abbrev JBSubmonoidInjection : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : Submonoid R, Σ P : CommRingCat.{0}, Σ Q : CommRingCat.{0}, Σ _p : Algebra R P, Σ _q : Algebra R Q, Σ _a : Algebra A Q, Σ _b : Algebra P Q, Σ f : A →ₐ[R] A, PLift (IsLocalization M P) × PLift (IsLocalization (Algebra.algebraMapSubmonoid A M) Q) × PLift (IsScalarTower R A Q) × PLift (IsScalarTower R P Q) × PLift (Function.Injective f)
noncomputable abbrev JBSubmonoidInjectionProperty (x : JBSubmonoidInjection) : Prop := by
  rcases x with ⟨R, A, h, M, P, Q, p, q, a, b, f, ⟨hp⟩, ⟨hq⟩, ⟨ht⟩, ⟨hu⟩, ⟨hf⟩⟩
  exact Function.Injective (IsLocalization.mapₐ M P Q Q f)
/-- a basis and an index for a module mapped to its localization -/
abbrev JBLocalizedModuleBasis : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _s : Algebra R S, Σ D : Submonoid R, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ _n : Module S N, Σ f : M →ₗ[R] N, PLift (IsScalarTower R S N) × PLift (IsLocalization D S) × PLift (IsLocalizedModule D f) × (Σ I : Type, Module.Basis I R M × I)
noncomputable abbrev JBLocalizedModuleBasisProperty (x : JBLocalizedModuleBasis) : Prop := by
  rcases x with ⟨R, S, s, D, M, N, n, f, ⟨ht⟩, ⟨hs⟩, ⟨hf⟩, I, v, i⟩
  exact Module.Basis.ofIsLocalizedModule S D f v i = f (v i)
/-- an automorphism and a localized vector -/
abbrev JBLocalizedModuleMap : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _s : Algebra R S, Σ D : Submonoid R, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ _n : Module S N, Σ f : M →ₗ[R] N, PLift (IsScalarTower R S N) × PLift (IsLocalization D S) × PLift (IsLocalizedModule D f) × (M ≃ₗ[R] M) × N
noncomputable abbrev JBLocalizedModuleMapProperty (x : JBLocalizedModuleMap) : Prop := by
  rcases x with ⟨R, S, s, D, M, N, n, f, ⟨ht⟩, ⟨hs⟩, ⟨hf⟩, e, x⟩
  exact IsLocalizedModule.mapEquiv D f f S e x = IsLocalizedModule.mapExtendScalars D f f S e.toLinearMap x
/-- an algebra endomorphism and a kernel element in a compatible localization square -/
abbrev JBLocalizedAlgKer : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ M : Submonoid R, Σ P : CommRingCat.{0}, Σ Q : CommRingCat.{0}, Σ _p : Algebra R P, Σ _q : Algebra R Q, Σ _a : Algebra A Q, Σ _b : Algebra P Q, Σ f : A →ₐ[R] A, PLift (IsLocalization M P) × PLift (IsLocalization (Algebra.algebraMapSubmonoid A M) Q) × PLift (IsScalarTower R A Q) × PLift (IsScalarTower R P Q) × ↥(RingHom.ker f)
noncomputable abbrev JBLocalizedAlgKerProperty (x : JBLocalizedAlgKer) : Prop := by
  rcases x with ⟨R, A, h, M, P, Q, p, q, a, b, f, ⟨hp⟩, ⟨hq⟩, ⟨ht⟩, ⟨hu⟩, x⟩
  exact (AlgHom.toKerIsLocalization M P Q Q f x).val = algebraMap A Q x.val
/-- a kernel element of a ring map that respects the two denominator systems -/
abbrev JBLocalizedRingKer : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ M : Submonoid R, Σ N : Submonoid S, Σ f : R →+* S, PLift (M ≤ Submonoid.comap f N) × ↥(RingHom.ker f)
noncomputable abbrev JBLocalizedRingKerProperty (x : JBLocalizedRingKer) : Prop := by
  rcases x with ⟨R, S, M, N, f, ⟨h⟩, x⟩
  exact (RingHom.toKerIsLocalization (Localization M) (Localization N) f h x).val = algebraMap R (Localization M) x.val
/-- an algebra endomorphism over the base and an element after extending the scalar action to the localization -/
abbrev JBLocalizationScalars : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _s : Algebra R S, Σ _a : Algebra R A, Σ _h : Algebra S A, Σ M : Submonoid R, PLift (IsLocalization M S) × PLift (IsScalarTower R S A) × (A →ₐ[R] A) × A
noncomputable abbrev JBLocalizationScalarsProperty (x : JBLocalizationScalars) : Prop := by
  rcases x with ⟨R, S, A, s, a, h, M, ⟨hl⟩, ⟨ht⟩, f, x⟩
  exact AlgHom.extendScalarsOfIsLocalization S M f x = f x
/-- a scalar extension and a denominator system in an algebra -/
abbrev JBLocalizationTensor : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _s : Algebra R S, Σ _a : Algebra R A, Submonoid A
noncomputable abbrev JBLocalizationTensorProperty (x : JBLocalizationTensor) : Prop := by
  rcases x with ⟨R, S, A, s, a, M⟩
  exact Function.Bijective (IsLocalization.tensorProductEquivOfMapIncludeRight R S M (Localization M) (Localization (M.map (Algebra.TensorProduct.includeRight (R := R) (A := S)))))
/-- a coefficient times a monomial in the elementary symmetric polynomials -/
abbrev JBSymmetricMono : Type _ := Σ R : CommRingCat.{0}, Σ n : ℕ, (Fin n →₀ ℕ) × R
noncomputable abbrev JBSymmetricMonoProperty (x : JBSymmetricMono) : Prop := by
  rcases x with ⟨R, n, t, a⟩
  exact (MvPolynomial.esymmAlgHomMonomial (Fin n) t a).IsSymmetric
/-- an expression in as many variables as elementary generators -/
abbrev JBSymmetricCoords : Type _ := Σ R : CommRingCat.{0}, Σ n : ℕ, MvPolynomial (Fin n) R
noncomputable abbrev JBSymmetricCoordsProperty (x : JBSymmetricCoords) : Prop := by
  rcases x with ⟨R, n, p⟩
  exact (MvPolynomial.esymmAlgEquiv (Fin n) R (n := n) (Fintype.card_fin n)).symm (MvPolynomial.esymmAlgHom (Fin n) R n p) = p
/-- a multiset and a sum of univariate polynomials on its entries -/
abbrev JBSymmetricSum : Type _ := Σ R : CommRingCat.{0}, Multiset R × Polynomial R
noncomputable abbrev JBSymmetricSumProperty (x : JBSymmetricSum) : Prop := by
  rcases x with ⟨R, m, p⟩
  exact MvPolynomial.symmetricSubalgebra.aevalMultiset (Fin m.card) R m (MvPolynomial.symmetricSubalgebra.sumPolynomial (Fin m.card) p) = (m.map (fun x => Polynomial.aeval x p)).sum
/-- the quotient by an ideal mapped to the quotient by its multiple, followed by reduction modulo the multiplier -/
abbrev JBIdealQuotExact : Type _ := Σ R : CommRingCat.{0}, R × Ideal R
noncomputable abbrev JBIdealQuotExactProperty (x : JBIdealQuotExact) : Prop := by
  rcases x with ⟨R, a, I⟩
  exact Function.Exact (Ideal.mulQuot a I) (Ideal.quotOfMul a I)
/-- multiplication on the indicated quotient by a nonzero divisor -/
abbrev JBIdealQuotInject : Type _ := Σ R : CommRingCat.{0}, ↥(nonZeroDivisors R) × Ideal R
noncomputable abbrev JBIdealQuotInjectProperty (x : JBIdealQuotInject) : Prop := by
  rcases x with ⟨R, a, I⟩
  exact Function.Injective (Ideal.mulQuot a.val I)
/-- two regular elements in a Noetherian ring of dimension at most one -/
abbrev JBOrderProd : Type _ := Σ R : CommRingCat.{0}, PLift (IsNoetherianRing R) × PLift (Ring.KrullDimLE 1 R) × ↥(nonZeroDivisors R) × ↥(nonZeroDivisors R)
noncomputable abbrev JBOrderProdProperty (x : JBOrderProd) : Prop := by
  rcases x with ⟨R, ⟨h⟩, ⟨k⟩, x, y⟩
  exact Ring.ordMonoidHom (x*y) = Ring.ordMonoidHom x * Ring.ordMonoidHom y
/-- the coefficient index of the indicated generating function -/
abbrev JBCounting0 : Type _ := ℕ
noncomputable abbrev JBCounting0Property (x : JBCounting0) : Prop := by
  let n := x
  exact PowerSeries.coeff n PowerSeries.catalanSeries = catalan n
/-- the coefficient index of the indicated generating function -/
abbrev JBCounting1 : Type _ := ℕ
noncomputable abbrev JBCounting1Property (x : JBCounting1) : Prop := by
  let n := x
  exact PowerSeries.coeff n PowerSeries.largeSchroderSeries = Nat.largeSchroder n
/-- a basis index and a polynomial of degree below the bound -/
abbrev JBDegreeBasis : Type _ := Σ R : CommRingCat.{0}, Σ n : ℕ, Fin n × ↥(Polynomial.degreeLT R n)
noncomputable abbrev JBDegreeBasisProperty (x : JBDegreeBasis) : Prop := by
  rcases x with ⟨R, n, i, p⟩
  exact (Polynomial.degreeLT.basis R n).repr p i = p.val.coeff i.val
/-- an index in the first block of the product basis -/
abbrev JBDegreeProduct : Type _ := CommRingCat.{0} × (Σ m : ℕ, ℕ × Fin m)
noncomputable abbrev JBDegreeProductProperty (x : JBDegreeProduct) : Prop := by
  rcases x with ⟨R, m, n, i⟩
  exact Polynomial.degreeLT.basisProd R m n (i.castAdd n) = (Polynomial.degreeLT.basis R m i, 0)
/-- a monomial in the support of a polynomial with natural weights -/
abbrev JBWeightedPower : Type _ := Σ R : CommRingCat.{0}, Σ X : Type, Σ f : MvPolynomial X R, (X → ℕ) × ↥f.support
noncomputable abbrev JBWeightedPowerProperty (x : JBWeightedPower) : Prop := by
  rcases x with ⟨R, X, f, w, d⟩
  exact Finsupp.weight w d.val ≤ MvPolynomial.weightedTotalDegree w f
/-- a finitely supported family of coefficients and a selected index -/
abbrev JBLinearCoefficient : Type _ := Σ R : CommRingCat.{0}, Σ X : Type, (X →₀ R) × X
noncomputable abbrev JBLinearCoefficientProperty (x : JBLinearCoefficient) : Prop := by
  rcases x with ⟨R, X, c, i⟩
  exact (MvPolynomial.sumSMulX c).coeff (Finsupp.single i 1) = c i
/-- a diagonal pairing over a domain with at least two nonzero coefficients and no common nonunit divisor -/
abbrev JBQuadraticPrimitive : Type _ := Σ R : CommRingCat.{0}, Σ X : Type, Σ c : X →₀ R, PLift (IsDomain R) × PLift c.support.Nontrivial × PLift (∀ r, (∀ i, r ∣ c i) → IsUnit r)
noncomputable abbrev JBQuadraticPrimitiveProperty (x : JBQuadraticPrimitive) : Prop := by
  rcases x with ⟨R, X, c, ⟨hr⟩, ⟨hs⟩, ⟨hc⟩⟩
  exact Irreducible (MvPolynomial.sumSMulXSMulY c)
/-- an algebraically independent family and a polynomial in that family -/
abbrev JBIndependentGener : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ I : Type, Σ x : I → A, PLift (AlgebraicIndependent R x) × MvPolynomial I R
noncomputable abbrev JBIndependentGenerProperty (x : JBIndependentGener) : Prop := by
  rcases x with ⟨R, A, a, I, x, ⟨h⟩, p⟩
  exact AlgebraicIndependent.repr h (AlgebraicIndependent.aevalEquiv h p) = p
/-- a polynomial on an algebraically independent subfamily -/
abbrev JBIndependentSet : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ I : Type, Σ x : I → A, Σ s : Set I, PLift (AlgebraicIndepOn R x s) × MvPolynomial s R
noncomputable abbrev JBIndependentSetProperty (x : JBIndependentSet) : Prop := by
  rcases x with ⟨R, A, a, I, x, s, ⟨h⟩, p⟩
  exact (AlgebraicIndepOn.aevalEquiv h).symm (AlgebraicIndepOn.aevalEquiv h p) = p
/-- a polynomial expansion with a transcendental generator -/
abbrev JBTranscendental0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ x : A, PLift (Transcendental R x) × Polynomial R
noncomputable abbrev JBTranscendental0Property (x : JBTranscendental0) : Prop := by
  rcases x with ⟨R, A, a, x, ⟨h⟩, p⟩
  exact let e := Polynomial.algEquivOfTranscendental R x h; e.symm (e p) = p
/-- a polynomial expansion with a transcendental generator -/
abbrev JBTranscendental1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : Algebra R A, Σ x : A, PLift (Transcendental R x) × Polynomial (Polynomial R)
noncomputable abbrev JBTranscendental1Property (x : JBTranscendental1) : Prop := by
  rcases x with ⟨R, A, a, x, ⟨h⟩, p⟩
  exact let e := Polynomial.Bivariate.Transcendental.algEquivAdjoin h; e.symm (e p) = p
/-- a ring, a finite matrix index, and a module over the ring -/
abbrev JBMatrixCorner : Type _ := Σ R : RingCat.{0}, Σ n : ℕ, Fin n × ModuleCat.{0} R
noncomputable abbrev JBMatrixCornerProperty (x : JBMatrixCorner) : Prop := by
  rcases x with ⟨R, n, i, M⟩
  exact ((MatrixModCat.toModuleCat R i).obj ((ModuleCat.toMatrixModCat R (Fin n)).obj M)) = (ModuleCat.matrixEquivalence R i).inverse.obj ((ModuleCat.matrixEquivalence R i).functor.obj M)
/-- a vector and a chosen matrix corner -/
abbrev JBMatrixCornerVector : Type _ := Σ R : RingCat.{0}, Σ n : ℕ, Σ _i : Fin n, Σ M : ModuleCat.{0} R, M
noncomputable abbrev JBMatrixCornerVectorProperty (x : JBMatrixCornerVector) : Prop := by
  rcases x with ⟨R, n, i, M, v⟩
  exact let e := fromModuleCatToModuleCatLinearEquiv R M i; e (e.symm v) = v
/-- an element of a graded algebra and a degree -/
abbrev JBGradedComponentValue : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Σ G : ℕ → Submodule R A, Σ _g : GradedAlgebra G, ℕ × A
noncomputable abbrev JBGradedComponentValueProperty (x : JBGradedComponentValue) : Prop := by
  rcases x with ⟨R, A, a, G, g, n, x⟩
  exact GradedAlgebra.proj G n x = GradedRing.proj G n x
/-- an element of a graded algebra -/
abbrev JBGradedConstantValue : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Σ G : ℕ → Submodule R A, Σ _g : GradedAlgebra G, A
noncomputable abbrev JBGradedConstantValueProperty (x : JBGradedConstantValue) : Prop := by
  rcases x with ⟨R, A, a, G, g, x⟩
  exact (GradedRing.projZeroRingHom' G x : A) = GradedRing.projZeroRingHom G x
/-- a submodule of an arbitrary module -/
abbrev JBIsotypicSubobject : Type _ := Σ R : RingCat.{0}, Σ M : ModuleCat.{0} R, Submodule R M
noncomputable abbrev JBIsotypicSubobjectProperty (x : JBIsotypicSubobject) : Prop := by
  rcases x with ⟨R, M, N⟩
  exact N ≤ isotypicComponent R M N
/-- an endomorphism of a semisimple module -/
abbrev JBIsotypicRing : Type _ := Σ R : RingCat.{0}, Σ M : ModuleCat.{0} R, Σ _s : PLift (IsSemisimpleModule R M), Module.End R M
noncomputable abbrev JBIsotypicRingProperty (x : JBIsotypicRing) : Prop := by
  rcases x with ⟨R, M, ⟨s⟩, f⟩
  classical
  let e := IsSemisimpleModule.endRingEquiv R M
  exact e.symm (e f) = f
/-- an endomorphism of a semisimple module -/
abbrev JBIsotypicAlg : Type _ := Σ R : RingCat.{0}, Σ M : ModuleCat.{0} R, Σ _s : PLift (IsSemisimpleModule R M), Module.End R M
noncomputable abbrev JBIsotypicAlgProperty (x : JBIsotypicAlg) : Prop := by
  rcases x with ⟨R, M, ⟨s⟩, f⟩
  classical
  let e := IsSemisimpleModule.endAlgEquiv ℕ R M
  exact e.symm (e f) = f
/-- elements of linearly disjoint subalgebras -/
abbrev JBDisjointProduct0 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R S, Σ A : Subalgebra R S, Σ B : Subalgebra R S, PLift (A.LinearDisjoint B) × A × B
noncomputable abbrev JBDisjointProduct0Property (x : JBDisjointProduct0) : Prop := by
  rcases x with ⟨R, S, a, A, B, ⟨h⟩, x, y⟩
  exact (h.mulMap (TensorProduct.tmul R x y) : S) = (x : S) * (y : S)
/-- elements of linearly disjoint subalgebras generating the ambient algebra -/
abbrev JBDisjointProduct1 : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R S, Σ A : Subalgebra R S, Σ B : Subalgebra R S, PLift (A.LinearDisjoint B) × PLift (A ⊔ B = ⊤) × A × B
noncomputable abbrev JBDisjointProduct1Property (x : JBDisjointProduct1) : Prop := by
  rcases x with ⟨R, S, a, A, B, ⟨h⟩, ⟨g⟩, x, y⟩
  exact (h.mulMapLeftOfSupEqTop g (TensorProduct.tmul R x y) : S) = (x : S) * (y : S)
/-- a basis vector in one of two linearly disjoint generating subalgebras -/
abbrev JBDisjointBasisLeft : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R S, Σ A : Subalgebra R S, Σ B : Subalgebra R S, PLift (A.LinearDisjoint B) × PLift (A ⊔ B = ⊤) × (Σ I : Type, Module.Basis I R A × I)
noncomputable abbrev JBDisjointBasisLeftProperty (x : JBDisjointBasisLeft) : Prop := by
  rcases x with ⟨R, S, a, A, B, ⟨h⟩, ⟨g⟩, I, b, i⟩
  exact h.basisOfBasisLeft g b i = algebraMap A S (b i)
/-- a basis vector in one of two linearly disjoint generating subalgebras -/
abbrev JBDisjointBasisRight : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R S, Σ A : Subalgebra R S, Σ B : Subalgebra R S, PLift (A.LinearDisjoint B) × PLift (A ⊔ B = ⊤) × (Σ I : Type, Module.Basis I R B × I)
noncomputable abbrev JBDisjointBasisRightProperty (x : JBDisjointBasisRight) : Prop := by
  rcases x with ⟨R, S, a, A, B, ⟨h⟩, ⟨g⟩, I, b, i⟩
  exact h.basisOfBasisRight g b i = algebraMap B S (b i)
/-- a map from a formally smooth algebra to a quotient by a nilpotent ideal -/
abbrev JBSmoothIdealLift : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Σ _s : PLift (Algebra.FormallySmooth R A), Σ B : CommRingCat.{0}, Σ _b : Algebra R B, Σ I : Ideal B, PLift (IsNilpotent I) × (A →ₐ[R] (B ⧸ I))
noncomputable abbrev JBSmoothIdealLiftProperty (x : JBSmoothIdealLift) : Prop := by
  rcases x with ⟨R, A, a, ⟨s⟩, B, b, I, ⟨h⟩, f⟩
  exact (Ideal.Quotient.mkₐ R I).comp (Algebra.FormallySmooth.lift I h f) = f
/-- a map from a formally smooth algebra and a surjection with nilpotent kernel -/
abbrev JBSmoothSurjectionLift : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Σ _s : PLift (Algebra.FormallySmooth R A), Σ B : CommRingCat.{0}, Σ _b : Algebra R B, Σ C : CommRingCat.{0}, Σ _c : Algebra R C, Σ g : B →ₐ[R] C, PLift (Function.Surjective g) × PLift (IsNilpotent (RingHom.ker (g : B →+* C))) × (A →ₐ[R] C)
noncomputable abbrev JBSmoothSurjectionLiftProperty (x : JBSmoothSurjectionLift) : Prop := by
  rcases x with ⟨R, A, a, ⟨s⟩, B, b, C, c, g, ⟨h⟩, ⟨k⟩, f⟩
  exact g.comp (Algebra.FormallySmooth.liftOfSurjective f g h k) = f
/-- a scalar in a formally unramified algebra essentially of finite type -/
abbrev JBUnramifiedTensor : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R S, PLift (Algebra.FormallyUnramified R S) × PLift (Algebra.EssFiniteType R S) × S
noncomputable abbrev JBUnramifiedTensorProperty (x : JBUnramifiedTensor) : Prop := by
  rcases x with ⟨R, S, a, ⟨u⟩, ⟨e⟩, s⟩
  exact TensorProduct.tmul R (1 : S) s * Algebra.FormallyUnramified.elem R S = TensorProduct.tmul R s (1 : S) * Algebra.FormallyUnramified.elem R S
/-- a module over an essentially finite type formally unramified algebra with compatible base action -/
abbrev JBUnramifiedSection : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R S, PLift (Algebra.FormallyUnramified R S) × PLift (Algebra.EssFiniteType R S) × (Σ M : ModuleCat.{0} S, Σ _b : Module R M, PLift (IsScalarTower R S M))
noncomputable abbrev JBUnramifiedSectionProperty (x : JBUnramifiedSection) : Prop := by
  rcases x with ⟨R, S, a, ⟨u⟩, ⟨e⟩, M, b, ⟨h⟩⟩
  exact (TensorProduct.AlgebraTensorModule.lift ((Algebra.lsmul S S M).toLinearMap.flip.restrictScalars R).flip).comp (Algebra.FormallyUnramified.sec R S M) = LinearMap.id
/-- an ideal and a polynomial over the same ring -/
abbrev JBReesMembership : Type _ := Σ R : CommRingCat.{0}, Ideal R × Polynomial R
noncomputable abbrev JBReesMembershipProperty (x : JBReesMembership) : Prop := by
  rcases x with ⟨R, I, p⟩
  exact p ∈ reesAlgebra I ↔ ∀ n, p.coeff n ∈ I ^ n
/-- a family of ideals and a tuple over their common ring -/
abbrev JBIdealPiMembership : Type _ := Σ R : CommRingCat.{0}, Σ J : Type, (J → Ideal R) × (J → R)
noncomputable abbrev JBIdealPiMembershipProperty (x : JBIdealPiMembership) : Prop := by
  rcases x with ⟨R, J, I, x⟩
  exact x ∈ Ideal.pi (R := fun _ : J => ↥R) I ↔ ∀ i, x i ∈ I i
/-- a basis, a basis index and a nonzero generator in a domain -/
abbrev JBPrincipalBasis : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _d : PLift (IsDomain S), Σ _a : Algebra R S, Σ J : Type, Σ x : S, PLift (x ≠ 0) × Module.Basis J R S × J
noncomputable abbrev JBPrincipalBasisProperty (x : JBPrincipalBasis) : Prop := by
  rcases x with ⟨R, S, ⟨d⟩, a, J, x, ⟨h⟩, b, j⟩
  exact (Ideal.basisSpanSingleton b h j : S) = x * b j
/-- a family of module elements with finitely supported ideal coefficients -/
abbrev JBIdealSparse : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ J : Type, Σ I : Ideal R, (J → M) × (J →₀ I)
noncomputable abbrev JBIdealSparseProperty (x : JBIdealSparse) : Prop := by
  rcases x with ⟨R, M, J, I, v, f⟩
  exact Ideal.finsuppTotal J M I v f = f.sum fun i x => (x : R) • v i
/-- an element and a homogeneous submodule of a graded module -/
abbrev JBGradedSubmoduleCriterion : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ G : ℕ → Submodule R M, Σ _d : DirectSum.Decomposition G, Σ P : Submodule R M, PLift (P.IsHomogeneous G) × M
noncomputable abbrev JBGradedSubmoduleCriterionProperty (x : JBGradedSubmoduleCriterion) : Prop := by
  rcases x with ⟨R, M, G, d, P, ⟨h⟩, x⟩
  exact x ∈ P ↔ ∀ i, (DirectSum.decompose G x i : M) ∈ P
/-- an ideal in a graded algebra -/
abbrev JBGradedIdealCore : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Σ G : ℕ → Submodule R A, Σ _g : GradedAlgebra G, Ideal A
noncomputable abbrev JBGradedIdealCoreProperty (x : JBGradedIdealCore) : Prop := by
  rcases x with ⟨R, A, a, G, g, I⟩
  exact Ideal.homogeneousCore' G I ≤ I
/-- compatible maps to the quotients of an adically complete algebra and a level -/
abbrev JBAdicCompatibleMaps : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _s : Algebra R S, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Σ I : Ideal S, Σ f : (n : ℕ) → A →ₐ[R] (S ⧸ (I ^ n)), PLift (IsAdicComplete I S) × PLift (∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorₐ R (Ideal.pow_le_pow_right hle)).comp (f n) = f m) × ℕ
noncomputable abbrev JBAdicCompatibleMapsProperty (x : JBAdicCompatibleMaps) : Prop := by
  rcases x with ⟨R, S, s, A, a, I, f, ⟨c⟩, ⟨h⟩, n⟩
  exact (Ideal.Quotient.mkₐ R (I ^ n)).comp (IsAdicComplete.liftAlgHom I f h) = f n
/-- compatible ring maps along a strictly increasing sequence of powers in a complete ring and an index -/
abbrev JBAdicSparseMaps : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ I : Ideal S, Σ a : ℕ → ℕ, Σ ha : PLift (StrictMono a), Σ f : (n : ℕ) → R →+* (S ⧸ (I ^ a n)), PLift (IsAdicComplete I S) × PLift (∀ {m : ℕ}, (Ideal.Quotient.factorPow I (ha.down.monotone m.le_succ)).comp (f (m + 1)) = f m) × ℕ
noncomputable abbrev JBAdicSparseMapsProperty (x : JBAdicSparseMaps) : Prop := by
  rcases x with ⟨R, S, I, a, ⟨ha⟩, f, ⟨c⟩, ⟨h⟩, n⟩
  exact (Ideal.Quotient.mk (I ^ a n)).comp (IsAdicComplete.StrictMono.liftRingHom I ha f h) = f n
/-- compatible linear maps along a strictly increasing sequence of ideal powers and an index -/
abbrev JBAdicSparseModule : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ I : Ideal R, Σ a : ℕ → ℕ, Σ ha : PLift (StrictMono a), Σ f : (n : ℕ) → M →ₗ[R] N ⧸ (I ^ a n • ⊤ : Submodule R N), PLift (∀ {m : ℕ}, (Submodule.factorPow I N (ha.down.monotone m.le_succ)).comp (f (m + 1)) = f m) × ℕ
noncomputable abbrev JBAdicSparseModuleProperty (x : JBAdicSparseModule) : Prop := by
  rcases x with ⟨R, M, N, I, a, ⟨ha⟩, f, ⟨h⟩, n⟩
  exact IsAdicComplete.StrictMono.extend ha f (a n) = f n
/-- a finite group of automorphisms over the invariant base and a prime with finite residue field -/
abbrev JBArithmeticFrob : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R S, Σ G : GrpCat.{0}, Σ _g : MulSemiringAction G S, Σ Q : Ideal S, PLift (SMulCommClass G R S) × PLift (Finite G) × PLift (Algebra.IsInvariant R S G) × PLift Q.IsPrime × PLift (Finite (S ⧸ Q))
noncomputable abbrev JBArithmeticFrobProperty (x : JBArithmeticFrob) : Prop := by
  rcases x with ⟨R, S, a, G, g, Q, ⟨c⟩, ⟨f⟩, ⟨i⟩, ⟨p⟩, ⟨t⟩⟩
  exact IsArithFrobAt R (arithFrobAt R G Q) Q
/-- a compatible isomorphism of acting groups and an element of inertia -/
abbrev JBInertiaTransport : Type _ := Σ R : CommRingCat.{0}, Σ G : GrpCat.{0}, Σ H : GrpCat.{0}, Σ _g : MulSemiringAction G R, Σ _h : MulSemiringAction H R, Σ I : Ideal R, Σ e : G ≃* H, PLift (∀ (m : G) (x : R), (e m) • x = m • x) × Ideal.inertia G I
noncomputable abbrev JBInertiaTransportProperty (x : JBInertiaTransport) : Prop := by
  rcases x with ⟨R, G, H, g, k, I, e, ⟨h⟩, m⟩
  exact let f := Ideal.inertiaEquiv I e h; f.symm (f m) = m
/-- two faithful base rings for a common Galois action and an element of the first -/
abbrev JBGaloisBaseTransport : Type _ := Σ G : GrpCat.{0}, Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _r : Algebra R B, Σ _s : Algebra S B, Σ _g : MulSemiringAction G B, PLift (IsGaloisGroup G R B) × PLift (FaithfulSMul R B) × PLift (IsGaloisGroup G S B) × PLift (FaithfulSMul S B) × R
noncomputable abbrev JBGaloisBaseTransportProperty (x : JBGaloisBaseTransport) : Prop := by
  rcases x with ⟨G, R, S, B, r, s, g, ⟨u⟩, ⟨v⟩, ⟨w⟩, ⟨t⟩, x⟩
  exact let e := IsGaloisGroup.ringEquiv G R S B; e.symm (e x) = x
/-- a nonzero ideal and an injective extension of domains -/
abbrev JBIntegralIdealMap : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra A B, Σ _d : PLift (IsDomain A), Σ _e : PLift (IsDomain B), Σ _t : PLift (Module.IsTorsionFree A B), ↥(nonZeroDivisors (Ideal A))
noncomputable abbrev JBIntegralIdealMapProperty (x : JBIntegralIdealMap) : Prop := by
  rcases x with ⟨A, B, a, ⟨d⟩, ⟨e⟩, ⟨t⟩, I⟩
  exact (ClassGroup.extendedIdeal A B I).val = I.val.map (algebraMap A B)
/-- two fractional ideals and an injective extension of domains -/
abbrev JBFractionalIdealMap : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra A B, Σ _d : PLift (IsDomain A), Σ _e : PLift (IsDomain B), Σ _t : PLift (Module.IsTorsionFree A B), FractionalIdeal (nonZeroDivisors A) (FractionRing A) × FractionalIdeal (nonZeroDivisors A) (FractionRing A)
noncomputable abbrev JBFractionalIdealMapProperty (x : JBFractionalIdealMap) : Prop := by
  rcases x with ⟨A, B, a, ⟨d⟩, ⟨e⟩, ⟨t⟩, I, J⟩
  exact let f := FractionalIdeal.extendedHom (A := A) (K := FractionRing A) (FractionRing B) B; f (I * J) = f I * f J
/-- a ring map preserving denominators and two fractional ideals -/
abbrev JBLocalizedIdealSum : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ M : Submonoid A, Σ N : Submonoid B, Σ f : A →+* B, PLift (M ≤ Submonoid.comap f N) × FractionalIdeal M (Localization M) × FractionalIdeal M (Localization M)
noncomputable abbrev JBLocalizedIdealSumProperty (x : JBLocalizedIdealSum) : Prop := by
  rcases x with ⟨A, B, M, N, f, ⟨h⟩, I, J⟩
  exact FractionalIdeal.extended (Localization N) h (I + J) = I.extended (Localization N) h + J.extended (Localization N) h
/-- a map out of a perfect ring and a perfection of its target in prime characteristic -/
abbrev JBPerfectionLift : Type _ := Σ p : ℕ, Σ q : PLift (Fact p.Prime), Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ P : CommRingCat.{0}, Σ _r : PLift (CharP R p), Σ s : PLift (CharP S p), Σ t : PLift (CharP P p), Σ _a : PLift (PerfectRing R p), Σ b : PLift (PerfectRing P p), Σ π : P →+* S, PLift (@PerfectionMap p q.down S _ s.down P _ t.down b.down π) × (R →+* S)
noncomputable abbrev JBPerfectionLiftProperty (x : JBPerfectionLift) : Prop := by
  rcases x with ⟨p, ⟨q⟩, R, S, P, ⟨r⟩, ⟨s⟩, ⟨t⟩, ⟨a⟩, ⟨b⟩, π, ⟨h⟩, f⟩
  exact π.comp (PerfectionMap.lift p R S P π h f) = f
/-- a commutative Hopf algebra, a Hopf ideal and an element -/
abbrev JBHopfQuotient0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : HopfAlgebra R A, Σ I : Ideal A, PLift (Ideal.IsHopfIdeal R I) × A
noncomputable abbrev JBHopfQuotient0Property (x : JBHopfQuotient0) : Prop := by
  rcases x with ⟨R, A, h, I, ⟨g⟩, x⟩
  exact Bialgebra.Quotient.counitAlgHom (R := R) I (Ideal.Quotient.mk I x) = Bialgebra.counitAlgHom R A x
/-- a commutative Hopf algebra, a Hopf ideal and an element -/
abbrev JBHopfQuotient1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _h : HopfAlgebra R A, Σ I : Ideal A, PLift (Ideal.IsHopfIdeal R I) × A
noncomputable abbrev JBHopfQuotient1Property (x : JBHopfQuotient1) : Prop := by
  rcases x with ⟨R, A, h, I, ⟨g⟩, x⟩
  exact Bialgebra.Quotient.comulAlgHom (R := R) I (Ideal.Quotient.mk I x) = Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R I) (Bialgebra.comulAlgHom R A x)
/-- an element of a simple subalgebra in a tower -/
abbrev JBAdjoinedMap : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ C : CommRingCat.{0}, Σ _a : Algebra A B, Σ _b : Algebra B C, Σ _c : Algebra A C, Σ _t : PLift (IsScalarTower A B C), Σ b : B, ↥(Algebra.adjoin A ({b} : Set B))
noncomputable abbrev JBAdjoinedMapProperty (x : JBAdjoinedMap) : Prop := by
  rcases x with ⟨A, B, C, a, r, c, ⟨t⟩, b, x⟩
  exact (Algebra.RingHom.adjoinAlgebraMap (A := A) (C := C) b x : C) = algebraMap B C x
/-- an integral generator, a root of its minimal polynomial in a target algebra and a scalar -/
abbrev JBAdjoinedEval : Type _ := Σ F : Type, Σ _f : Field F, Σ S : CommRingCat.{0}, Σ T : CommRingCat.{0}, Σ _a : Algebra F S, Σ _b : Algebra F T, Σ x : S, Σ y : T, PLift (IsIntegral F x) × PLift (Polynomial.aeval y (minpoly F x) = 0) × F
noncomputable abbrev JBAdjoinedEvalProperty (x : JBAdjoinedEval) : Prop := by
  rcases x with ⟨F, f, S, T, a, b, x, y, ⟨hx⟩, ⟨h⟩, z⟩
  exact Algebra.adjoin.liftSingleton F x y h (algebraMap F (Algebra.adjoin F {x}) z) = algebraMap F T z
/-- a homomorphism out of the top of a tower of algebras -/
abbrev JBTowerHomSplit : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ C : CommRingCat.{0}, Σ _a : Algebra A B, Σ _b : Algebra B C, Σ _c : Algebra A C, Σ _t : PLift (IsScalarTower A B C), Σ D : CommRingCat.{0}, Σ _d : Algebra A D, C →ₐ[A] D
noncomputable abbrev JBTowerHomSplitProperty (x : JBTowerHomSplit) : Prop := by
  rcases x with ⟨A, B, C, a, b, c, ⟨t⟩, D, d, f⟩
  exact let e := algHomEquivSigma (A := A) (B := B) (C := C) (D := D); e.symm (e f) = f
/-- an endomorphism of a torsion-free algebraic field algebra over a domain -/
abbrev JBAlgebraicAutomorphism0 : Type _ := Σ K : CommRingCat.{0}, Σ _k : PLift (IsDomain K), Σ L : Type, Σ _l : Field L, Σ _a : Algebra K L, PLift (Module.IsTorsionFree K L) × PLift (Algebra.IsAlgebraic K L) × (L →ₐ[K] L)
noncomputable abbrev JBAlgebraicAutomorphism0Property (x : JBAlgebraicAutomorphism0) : Prop := by
  rcases x with ⟨K, ⟨k⟩, L, l, a, ⟨t⟩, ⟨h⟩, f⟩
  exact ((Algebra.IsAlgebraic.algEquivEquivAlgHom K L).symm f).toAlgHom = f
/-- an algebra endomorphism of a finite field extension -/
abbrev JBAlgebraicAutomorphism1 : Type _ := Σ K : Type, Σ _k : Field K, Σ L : Type, Σ _l : Field L, Σ _a : Algebra K L, PLift (FiniteDimensional K L) × (L →ₐ[K] L)
noncomputable abbrev JBAlgebraicAutomorphism1Property (x : JBAlgebraicAutomorphism1) : Prop := by
  rcases x with ⟨K, k, L, l, a, ⟨h⟩, f⟩
  exact ((algEquivEquivAlgHom K L).symm f).toAlgHom = f
/-- a polynomial residue class modulo a distinguished polynomial over a complete ring -/
abbrev JBDistinguishedReduction : Type _ := Σ R : CommRingCat.{0}, Σ I : Ideal R, Σ g : Polynomial R, PLift (IsAdicComplete I R) × PLift (g.IsDistinguishedAt I) × (Polynomial R ⧸ Ideal.span ({g} : Set (Polynomial R)))
noncomputable abbrev JBDistinguishedReductionProperty (x : JBDistinguishedReduction) : Prop := by
  rcases x with ⟨R, I, g, ⟨c⟩, ⟨h⟩, x⟩
  exact h.algEquivQuotient.symm (h.algEquivQuotient x) = x
/-- a valuation, a multiplicative set disjoint from its support and a ring element -/
abbrev JBValuationLocalized : Type _ := Σ A : CommRingCat.{0}, Σ Γ : Type, Σ _g : LinearOrderedCommGroupWithZero Γ, Σ v : Valuation A Γ, Σ S : Submonoid A, PLift (S ≤ v.supp.primeCompl) × A
noncomputable abbrev JBValuationLocalizedProperty (x : JBValuationLocalized) : Prop := by
  rcases x with ⟨A, Γ, g, v, S, ⟨h⟩, x⟩
  exact v.extendToLocalization h (Localization S) (algebraMap A (Localization S) x) = v x
/-- a valuative extension and a positive element of the base -/
abbrev JBValuationPositive : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _v : ValuativeRel A, Σ _w : ValuativeRel B, Σ _a : Algebra A B, PLift (ValuativeExtension A B) × ↥(ValuativeRel.posSubmonoid A)
noncomputable abbrev JBValuationPositiveProperty (x : JBValuationPositive) : Prop := by
  rcases x with ⟨A, B, v, w, a, ⟨h⟩, x⟩
  exact (ValuativeExtension.mapPosSubmonoid A B x : B) = algebraMap A B x
/-- an element of a discrete valuation ring with specified fraction field -/
abbrev JBDVRTransport : Type _ := Σ A : CommRingCat.{0}, Σ K : Type, Σ _k : Field K, Σ _a : Algebra A K, Σ d : PLift (IsDomain A), PLift (@IsDiscreteValuationRing A _ d.down) × PLift (IsFractionRing A K) × A
noncomputable abbrev JBDVRTransportProperty (x : JBDVRTransport) : Prop := by
  rcases x with ⟨A, K, k, a, ⟨d⟩, ⟨v⟩, ⟨f⟩, x⟩
  exact let e := IsDiscreteValuationRing.equivValuationSubring (A := A) (K := K); e.symm (e x) = x
/-- a scalar and an element of a subalgebra before extension of scalars -/
abbrev JBSubalgebraPure : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ C : Subalgebra R A, B × C
noncomputable abbrev JBSubalgebraPureProperty (x : JBSubalgebraPure) : Prop := by
  rcases x with ⟨R, A, B, a, b, C, y, x⟩
  exact TensorProduct.tmul R y (x : A) ∈ C.baseChange B
/-- an isomorphism of algebras and a submodule in the source -/
abbrev JBSubmoduleOverIdeal : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, (A ≃ₐ[R] B) × Submodule R A
noncomputable abbrev JBSubmoduleOverIdealProperty (x : JBSubmoduleOverIdeal) : Prop := by
  rcases x with ⟨R, A, B, a, b, f, M⟩
  exact (Submodule.mapAlgEquiv f).symm (Submodule.mapAlgEquiv f M) = M
/-- a polynomial with coefficients in an algebra -/
abbrev JBPolyTensors : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Polynomial A
noncomputable abbrev JBPolyTensorsProperty (x : JBPolyTensors) : Prop := by
  rcases x with ⟨R, A, a, p⟩
  exact let e := PolyEquivTensor.equiv R A; e (e.symm p) = p
/-- a finite subset of an algebra over a ring -/
abbrev JBPolyFiniteEvaluation : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Finset A
noncomputable abbrev JBPolyFiniteEvaluationProperty (x : JBPolyFiniteEvaluation) : Prop := by
  rcases x with ⟨R, A, a, s⟩
  exact (PolynomialLaw.φ R s).range = Algebra.adjoin R (s : Set A)
/-- a module and a scalar defining multiplication followed by the quotient map -/
abbrev JBScalarShortComplex : Type _ := Σ R : CommRingCat.{0}, ModuleCat.{0} R × R
noncomputable abbrev JBScalarShortComplexProperty (x : JBScalarShortComplex) : Prop := by
  rcases x with ⟨R, M, r⟩
  exact (ModuleCat.smulShortComplex M r).Exact
/-- a finitely supported family of linear maps, a vector and an index -/
abbrev JBSparseLinearEvaluation : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ J : Type, (J →₀ M →ₗ[R] N) × M × J
noncomputable abbrev JBSparseLinearEvaluationProperty (x : JBSparseLinearEvaluation) : Prop := by
  rcases x with ⟨R, M, N, J, f, x, i⟩
  exact LinearMap.finsuppLinearMap R f x i = f i x
/-- a unital linear map multiplicative on pure tensors and an arbitrary tensor -/
abbrev JBTensorRefinement0 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ C : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra R C, Σ f : TensorProduct R A B →ₗ[R] C, PLift (∀ (a b : A) (c d : B) , f (TensorProduct.tmul R (a*b) (c*d)) = f (TensorProduct.tmul R a c) * f (TensorProduct.tmul R b d)) × PLift (f (TensorProduct.tmul R (1 : A) (1 : B)) = 1) × TensorProduct R A B
noncomputable abbrev JBTensorRefinement0Property (x : JBTensorRefinement0) : Prop := by
  rcases x with ⟨R, A, B, C, a, b, c, f, ⟨h⟩, ⟨u⟩, x⟩
  exact Algebra.TensorProduct.algHomOfLinearMapTensorProduct f h u x = f x
/-- a unital linear equivalence multiplicative on pure tensors and an arbitrary tensor -/
abbrev JBTensorRefinement1 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ C : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra R C, Σ f : TensorProduct R A B ≃ₗ[R] C, PLift (∀ (a b : A) (c d : B) , f (TensorProduct.tmul R (a*b) (c*d)) = f (TensorProduct.tmul R a c) * f (TensorProduct.tmul R b d)) × PLift (f (TensorProduct.tmul R (1 : A) (1 : B)) = 1) × TensorProduct R A B
noncomputable abbrev JBTensorRefinement1Property (x : JBTensorRefinement1) : Prop := by
  rcases x with ⟨R, A, B, C, a, b, c, f, ⟨h⟩, ⟨u⟩, x⟩
  exact Algebra.TensorProduct.algEquivOfLinearEquivTensorProduct f h u x = f x
/-- a unital linear equivalence multiplicative on pure tensors and an arbitrary tensor -/
abbrev JBTensorRefinement2 : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ C : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra R B, Σ _c : Algebra R C, Σ D : CommRingCat.{0}, Σ _d : Algebra R D, Σ f : TensorProduct R (TensorProduct R A B) C ≃ₗ[R] D, PLift (∀ (a b : A) (c d : B) (u v : C) , f (TensorProduct.tmul R (TensorProduct.tmul R (a*b) (c*d)) (u*v)) = f (TensorProduct.tmul R (TensorProduct.tmul R a c) u) * f (TensorProduct.tmul R (TensorProduct.tmul R b d) v)) × PLift (f (TensorProduct.tmul R (TensorProduct.tmul R (1 : A) (1 : B)) (1 : C)) = 1) × TensorProduct R (TensorProduct R A B) C
noncomputable abbrev JBTensorRefinement2Property (x : JBTensorRefinement2) : Prop := by
  rcases x with ⟨R, A, B, C, a, b, c, D, d, f, ⟨h⟩, ⟨u⟩, x⟩
  exact Algebra.TensorProduct.algEquivOfLinearEquivTripleTensorProduct f h u x = f x
/-- two tensor product presentations and three vectors -/
abbrev JBTensorAssociativityLaw : Type _ := Σ R : CommRingCat.{0}, Σ A : ModuleCat.{0} R, Σ B : ModuleCat.{0} R, Σ C : ModuleCat.{0} R, Σ U : ModuleCat.{0} R, Σ V : ModuleCat.{0} R, Σ f : A →ₗ[R] B →ₗ[R] U, Σ g : B →ₗ[R] C →ₗ[R] V, PLift (IsTensorProduct f) × PLift (IsTensorProduct g) × A × B × C
noncomputable abbrev JBTensorAssociativityLawProperty (x : JBTensorAssociativityLaw) : Prop := by
  rcases x with ⟨R, A, B, C, U, V, f, g, ⟨p⟩, ⟨q⟩, a, b, c⟩
  exact IsTensorProduct.assocOfMapSMul (T := ↥R) f p g q (by intros; simp) (by intros; simp) (TensorProduct.tmul R (f a b) c) = TensorProduct.tmul R a (g b c)
/-- a tower, a tensor generating a principal ideal and an element after base change of the quotient -/
abbrev JBTensorQuotientLaw : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R A, Σ _b : Algebra A B, Σ _c : Algebra R B, Σ _s : Algebra R S, Σ _t : PLift (IsScalarTower R A B), Σ e : TensorProduct R A S, TensorProduct A B (TensorProduct R A S ⧸ Ideal.span ({e} : Set (TensorProduct R A S)))
noncomputable abbrev JBTensorQuotientLawProperty (x : JBTensorQuotientLaw) : Prop := by
  rcases x with ⟨R, A, B, S, a, b, c, s, ⟨t⟩, e, x⟩
  exact let f := Algebra.tensorQuotientTensorEquiv B e; f.symm (f x) = x
/-- a ring map and a root of unity in the source -/
abbrev JBUnityImage : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ n : ℕ, (R →+* S) × ↥(rootsOfUnity n R)
noncomputable abbrev JBUnityImageProperty (x : JBUnityImage) : Prop := by
  rcases x with ⟨R, S, n, f, x⟩
  exact ((restrictRootsOfUnity f n x : Sˣ) : S) = f ((x : Rˣ) : R)
/-- a character of a cyclic group with chosen generator -/
abbrev JBCyclicRoot : Type _ := Σ G : CommGrpCat.{0}, Σ H : CommGrpCat.{0}, Σ g : G, PLift (∀ x : G, x ∈ Subgroup.zpowers g) × (G →* H)
noncomputable abbrev JBCyclicRootProperty (x : JBCyclicRoot) : Prop := by
  rcases x with ⟨G, H, g, ⟨h⟩, f⟩
  exact let e := IsCyclic.monoidHomMulEquivRootsOfUnityOfGenerator h H; e.symm (e f) = f
/-- an element of an algebra expressed as an internal graded sum -/
abbrev JBInternalGradedSum : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ _a : Algebra R A, Σ M : ℕ → Submodule R A, PLift (SetLike.GradedMonoid M) × PLift (DirectSum.IsInternal M) × A
noncomputable abbrev JBInternalGradedSumProperty (x : JBInternalGradedSum) : Prop := by
  rcases x with ⟨R, A, a, M, ⟨g⟩, ⟨h⟩, x⟩
  exact let e := DirectSum.IsInternal.coeAlgEquiv h; e (e.symm x) = x
/-- a prime of a product ring -/
abbrev JBProductSpectrum : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, PrimeSpectrum (R × S)
noncomputable abbrev JBProductSpectrumProperty (x : JBProductSpectrum) : Prop := by
  rcases x with ⟨R, S, p⟩
  exact let e := PrimeSpectrum.primeSpectrumProd R S; e.symm (e p) = p
/-- a scalar and an ideal defining the maps between the three quotients -/
abbrev JBVanishingQuotients : Type _ := Σ R : CommRingCat.{0}, R × Ideal R
noncomputable abbrev JBVanishingQuotientsProperty (x : JBVanishingQuotients) : Prop := by
  rcases x with ⟨R, a, I⟩
  exact Function.Exact (Ideal.mulQuot a I) (Ideal.quotOfMul a I)
/-- two regular elements in a Noetherian ring of dimension at most one -/
abbrev JBVanishingProduct : Type _ := Σ R : CommRingCat.{0}, PLift (IsNoetherianRing R) × PLift (Ring.KrullDimLE 1 R) × ↥(nonZeroDivisors R) × ↥(nonZeroDivisors R)
noncomputable abbrev JBVanishingProductProperty (x : JBVanishingProduct) : Prop := by
  rcases x with ⟨R, ⟨n⟩, ⟨d⟩, x, y⟩
  exact (Ring.ordMonoidHom (R := R) (x * y)).toAdd = (Ring.ordMonoidHom (R := R) x).toAdd + (Ring.ordMonoidHom (R := R) y).toAdd
/-- a finitely supported family of coefficients and an index -/
abbrev JBLinearPolynomialValue : Type _ := Σ R : CommRingCat.{0}, Σ J : Type, (J →₀ R) × J
noncomputable abbrev JBLinearPolynomialValueProperty (x : JBLinearPolynomialValue) : Prop := by
  rcases x with ⟨R, J, c, i⟩
  exact (MvPolynomial.sumSMulX c).coeff (Finsupp.single i 1) = c i
/-- a diagonal pairing with at least two nonzero coefficients and only units as common divisors over a domain -/
abbrev JBSplitQuadratic : Type _ := Σ R : CommRingCat.{0}, Σ J : Type, Σ c : J →₀ R, PLift (IsDomain R) × PLift c.support.Nontrivial × PLift (∀ r : R, (∀ i, r ∣ c i) → IsUnit r)
noncomputable abbrev JBSplitQuadraticProperty (x : JBSplitQuadratic) : Prop := by
  rcases x with ⟨R, J, c, ⟨d⟩, ⟨h⟩, ⟨u⟩⟩
  exact Irreducible (MvPolynomial.sumSMulXSMulY c)
/-- a family of allowed supports and a coefficient for each allowed monomial -/
abbrev JBMonomialTables : Type _ := Σ R : CommRingCat.{0}, Σ J : Type, Σ K : Type, Σ m : J → Finset (K →₀ ℕ), (Σ j, ↥(m j)) → R
noncomputable abbrev JBMonomialTablesProperty (x : JBMonomialTables) : Prop := by
  rcases x with ⟨R, J, K, m, c⟩
  classical
  exact let e := FirstOrder.Ring.mvPolynomialSupportLEEquiv (R := ↥R) m; e (e.symm c) = c
/-- a defining relation between two polynomials in the presentation of a divided power algebra -/
abbrev JBDividedPowerRelation : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ p : MvPolynomial (ℕ × M) R, Σ q : MvPolynomial (ℕ × M) R, PLift (DividedPowerAlgebra.Rel R M p q)
noncomputable abbrev JBDividedPowerRelationProperty (x : JBDividedPowerRelation) : Prop := by
  rcases x with ⟨R, M, p, q, ⟨h⟩⟩
  exact p - q ∈ DividedPowerAlgebra.RelI R M
/-- an element of an ideal in a rational algebra -/
abbrev JBRationalDpow : Type _ := Σ R : CommRingCat.{0}, Σ _a : Algebra ℚ R, Σ I : Ideal R, ↥I
noncomputable abbrev JBRationalDpowProperty (x : JBRationalDpow) : Prop := by
  rcases x with ⟨R, a, I, x⟩
  classical
  exact DividedPowers.RatAlgebra.dpow I 0 x = 1
/-- an algebra and a flat extension of its base -/
abbrev JBFlatClosure : Type _ := Σ R : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra R S, Σ _b : Algebra R B, PLift (Module.Flat R S)
noncomputable abbrev JBFlatClosureProperty (x : JBFlatClosure) : Prop := by
  rcases x with ⟨R, S, B, a, b, ⟨h⟩⟩
  exact Function.Injective (TensorProduct.toIntegralClosure R S B)
/-- a section of a square-zero extension and an element of the source -/
abbrev JBSquareZeroDifferential : Type _ := Σ R : CommRingCat.{0}, Σ P : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R P, Σ _b : Algebra R S, Σ f : P →ₐ[R] S, Σ g : S →ₐ[R] P, PLift (RingHom.ker f ^ 2 = ⊥) × PLift (f.comp g = AlgHom.id R S) × P
noncomputable abbrev JBSquareZeroDifferentialProperty (x : JBSquareZeroDifferential) : Prop := by
  rcases x with ⟨R, P, S, a, b, f, g, ⟨h⟩, ⟨k⟩, x⟩
  exact (derivationOfSectionOfKerSqZero f h g k x : P) = x - g (f x)
/-- a nonzero element of a unique factorization ring with normalization and a candidate factor -/
abbrev JBFactorCount : Type _ := Σ R : CommRingCat.{0}, Σ _u : PLift (UniqueFactorizationMonoid R), Σ _n : NormalizationMonoid R, Σ x : R, PLift (x ≠ 0) × R
noncomputable abbrev JBFactorCountProperty (x : JBFactorCount) : Prop := by
  rcases x with ⟨R, ⟨u⟩, n, x, ⟨h⟩, p⟩
  classical
  exact factorization x p = Multiset.count p (UniqueFactorizationMonoid.normalizedFactors x)
/-- a submodule together with a minimal primary decomposition -/
abbrev JBMinimalPrimary : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : Submodule R M, Σ t : Finset (Submodule R M), PLift (Submodule.IsMinimalPrimaryDecomposition N t)
noncomputable abbrev JBMinimalPrimaryProperty (x : JBMinimalPrimary) : Prop := by
  rcases x with ⟨R, M, N, t, ⟨h⟩⟩
  exact t.inf id = N
/-- a module, a rank and a scalar algebra -/
abbrev JBGrassmannIdentity : Type _ := Σ R : CommRingCat.{0}, Σ _M : ModuleCat.{0} R, ℕ × CommAlgCat.{0,0} R
noncomputable abbrev JBGrassmannIdentityProperty (x : JBGrassmannIdentity) : Prop := by
  rcases x with ⟨R, M, k, A⟩
  exact let F := Module.Grassmannian.functor (R := R) (M := M) k; F.map (CategoryTheory.CategoryStruct.id A) = CategoryTheory.CategoryStruct.id (F.obj A)
/-- a commutative semiring viewed as the base for its Picard group -/
abbrev JBPicardIdentity : Type _ := CommSemiRingCat.{0}
noncomputable abbrev JBPicardIdentityProperty (x : JBPicardIdentity) : Prop := by
  let R := x
  exact CommRing.Pic.functor.map (CategoryTheory.CategoryStruct.id R) = CategoryTheory.CategoryStruct.id (CommRing.Pic.functor.obj R)
/-- two numerators and two denominators from an Ore set -/
abbrev JBOreDenominator : Type _ := Σ R : RingCat.{0}, Σ S : Submonoid R, Σ _o : OreLocalization.OreSet S, R × R × S × S
noncomputable abbrev JBOreDenominatorProperty (x : JBOreDenominator) : Prop := by
  rcases x with ⟨R, S, o, x, y, s, t⟩
  exact let d := OreLocalization.oreDivAddChar' x y s t; (d.2.1 : R) * s = d.1 * (t : R)
/-- a prime over the base point and a second prime defining a change of base -/
abbrev JBResidueFibre : Type _ := Σ R : CommRingCat.{0}, Σ A : CommRingCat.{0}, Σ S : CommRingCat.{0}, Σ _a : Algebra R A, Σ _s : Algebra R S, Σ p : Ideal R, Σ q : Ideal A, PLift p.IsPrime × PLift q.IsPrime × PLift (q.LiesOver p) × ↥(p.primesOver S)
noncomputable abbrev JBResidueFibreProperty (x : JBResidueFibre) : Prop := by
  rcases x with ⟨R, A, S, a, s, p, q, ⟨hp⟩, ⟨hq⟩, ⟨h⟩, x⟩
  exact ∀ H : Function.Bijective (Ideal.ResidueField.mapₐ p q (Algebra.ofId _ _) (q.over_def p)), let e := Ideal.fiberIsoOfBijectiveResidueField (S := ↥S) H; e (e.symm x) = x
/-- an endomorphism and an independent spanning family of fully invariant submodules -/
abbrev JBInvariantSummands0 : Type _ := Σ R : RingCat.{0}, Σ M : ModuleCat.{0} R, Σ J : Type, Σ N : J → Submodule R M, PLift (iSupIndep N) × PLift (iSup N = ⊤) × PLift (∀ i, (N i).IsFullyInvariant) × Module.End R M
noncomputable abbrev JBInvariantSummands0Property (x : JBInvariantSummands0) : Prop := by
  rcases x with ⟨R, M, J, N, ⟨p⟩, ⟨s⟩, ⟨h⟩, f⟩
  classical
  exact let e := p.ringEquiv s h; e.symm (e f) = f
/-- an endomorphism and an independent spanning family of fully invariant submodules -/
abbrev JBInvariantSummands1 : Type _ := Σ R : RingCat.{0}, Σ M : ModuleCat.{0} R, Σ J : Type, Σ N : J → Submodule R M, PLift (iSupIndep N) × PLift (iSup N = ⊤) × PLift (∀ i, (N i).IsFullyInvariant) × Module.End R M
noncomputable abbrev JBInvariantSummands1Property (x : JBInvariantSummands1) : Prop := by
  rcases x with ⟨R, M, J, N, ⟨p⟩, ⟨s⟩, ⟨h⟩, f⟩
  classical
  exact let e := p.algEquiv ℕ s h; e.symm (e f) = f
/-- a group of algebra automorphisms and two ideals lying over one another -/
abbrev JBStabilizerAction : Type _ := Σ A : CommRingCat.{0}, Σ B : CommRingCat.{0}, Σ _a : Algebra A B, Σ G : GrpCat.{0}, Σ _g : MulSemiringAction G B, Σ P : Ideal A, Σ Q : Ideal B, PLift (SMulCommClass G A B) × PLift (Q.LiesOver P)
noncomputable abbrev JBStabilizerActionProperty (x : JBStabilizerAction) : Prop := by
  rcases x with ⟨A, B, a, G, g, P, Q, ⟨c⟩, ⟨h⟩⟩
  exact ∀ (K L : Type) [Field K] [Field L] [Algebra (A ⧸ P) K] [Algebra (B ⧸ Q) L] [Algebra (A ⧸ P) L] [IsScalarTower (A ⧸ P) (B ⧸ Q) L] [Algebra K L] [IsScalarTower (A ⧸ P) K L] [IsFractionRing (A ⧸ P) K] [IsFractionRing (B ⧸ Q) L], let f := IsFractionRing.stabilizerHom G P Q K L; ∀ x y, f (x * y) = f x * f y
section JBCoprimeDifferentModels
attribute [local instance] FractionRing.liftAlgebra
/-- the base ring, the composite and the two intermediate rings for the integral basis comparison -/
abbrev JBCoprimeBases : Type _ := CommRingCat.{0} × CommRingCat.{0} × CommRingCat.{0} × CommRingCat.{0}
noncomputable abbrev JBCoprimeBasesProperty (x : JBCoprimeBases) : Prop := by
  rcases x with ⟨A, B, R₁, R₂⟩
  exact ∀ (K L : Type) [Field K] [Algebra A K] [IsFractionRing A K] [Field L] [Algebra B L] [Algebra A L] [Algebra K L] [FiniteDimensional K L] [IsScalarTower A K L] [IsDomain R₁] [Algebra A R₁] [Algebra A R₂] [Algebra R₁ B] [Algebra R₂ B] [Algebra R₁ L] [Algebra R₂ L] [IsScalarTower A R₁ L] [IsScalarTower R₁ B L] [IsScalarTower R₂ B L] [Module.Finite A R₂] (F₁ F₂ : IntermediateField K L) [Algebra R₁ ↥F₁] [Algebra R₂ ↥F₂] [Module.IsTorsionFree R₁ ↥F₁] [IsScalarTower A (↥F₂) L] [IsScalarTower A R₂ ↥F₂] [IsScalarTower R₁ (↥F₁) L] [IsScalarTower R₂ (↥F₂) L] [Algebra.IsSeparable K ↥F₂] [Algebra.IsSeparable (↥F₁) L] [IsDomain A] [IsDedekindDomain B] [IsDedekindDomain R₁] [IsDedekindDomain R₂] [IsFractionRing B L] [IsFractionRing R₁ ↥F₁] [IsFractionRing R₂ ↥F₂] [IsIntegrallyClosed A] [IsIntegralClosure B R₁ L] [Module.IsTorsionFree R₁ B] [Module.IsTorsionFree R₂ B] [Algebra A B] [Module.Finite A B] [Module.IsTorsionFree A B] [Module.IsTorsionFree A R₁] [Module.IsTorsionFree A R₂] [Module.Finite A R₁] [Module.Finite R₂ B] [IsScalarTower A R₂ B] [Module.Finite R₁ B] [Algebra.IsSeparable (FractionRing A) (FractionRing B)] [IsScalarTower A R₁ B] (h₁ : F₁.LinearDisjoint ↥F₂) (h₂ : F₁.toSubalgebra ⊔ F₂.toSubalgebra = ⊤) (h₃ : IsCoprime (Ideal.map (algebraMap R₁ B) (differentIdeal A R₁)) (Ideal.map (algebraMap R₂ B) (differentIdeal A R₂))) (ι : Type) (b : Module.Basis ι A R₂) (i : ι), (Module.Basis.ofIsCoprimeDifferentIdeal A B R₁ R₂ h₁ h₂ h₃ b) i = (algebraMap R₂ B) (b i)
end JBCoprimeDifferentModels
/-- a complex in an abelian category with specified shape -/
abbrev JBOpComplex0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBOpComplex0Property (x : JBOpComplex0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact (HomologicalComplex.opFunctor V c).obj (Opposite.op X) = HomologicalComplex.op X
/-- a complex in an abelian category with specified shape -/
abbrev JBOpComplex1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex (Opposite V) c.symm
noncomputable abbrev JBOpComplex1Property (x : JBOpComplex1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact (HomologicalComplex.opInverse V c).obj X = Opposite.op (HomologicalComplex.unopSymm (c := c) X)
/-- a complex in an abelian category with specified shape -/
abbrev JBOpComplex2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBOpComplex2Property (x : JBOpComplex2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact CategoryTheory.CategoryStruct.comp ((HomologicalComplex.opFunctor V c).map ((HomologicalComplex.opUnitIso V c).hom.app (Opposite.op X))) ((HomologicalComplex.opCounitIso V c).hom.app ((HomologicalComplex.opFunctor V c).obj (Opposite.op X))) = CategoryTheory.CategoryStruct.id ((HomologicalComplex.opEquivalence V c).functor.obj (Opposite.op X))
/-- a complex in an abelian category with specified shape -/
abbrev JBUnopComplex0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex (Opposite V) c
noncomputable abbrev JBUnopComplex0Property (x : JBUnopComplex0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact (HomologicalComplex.unopFunctor V c).obj (Opposite.op X) = HomologicalComplex.unop X
/-- a complex in an abelian category with specified shape -/
abbrev JBUnopComplex1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c.symm
noncomputable abbrev JBUnopComplex1Property (x : JBUnopComplex1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact (HomologicalComplex.unopInverse V c).obj X = Opposite.op (HomologicalComplex.opSymm (c := c) X)
/-- a complex in an abelian category with specified shape -/
abbrev JBUnopComplex2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex (Opposite V) c
noncomputable abbrev JBUnopComplex2Property (x : JBUnopComplex2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact CategoryTheory.CategoryStruct.comp ((HomologicalComplex.unopFunctor V c).map ((HomologicalComplex.unopUnitIso V c).hom.app (Opposite.op X))) ((HomologicalComplex.unopCounitIso V c).hom.app ((HomologicalComplex.unopFunctor V c).obj (Opposite.op X))) = CategoryTheory.CategoryStruct.id ((HomologicalComplex.unopEquivalence V c).functor.obj (Opposite.op X))
/-- a complex in an abelian category and a degree -/
abbrev JBDualComponents0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBDualComponents0Property (x : JBDualComponents0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.cyclesOpNatIso V c i).hom.app (Opposite.op X) = (HomologicalComplex.cyclesOpIso X i).hom
/-- a complex in an abelian category and a degree -/
abbrev JBDualComponents1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBDualComponents1Property (x : JBDualComponents1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.opcyclesOpNatIso V c i).hom.app (Opposite.op X) = (HomologicalComplex.opcyclesOpIso X i).hom
/-- a complex in an abelian category and a degree -/
abbrev JBDualComponents2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBDualComponents2Property (x : JBDualComponents2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.homologyOpNatIso V c i).hom.app (Opposite.op X) = (HomologicalComplex.homologyOp X i).hom
/-- a complex in an abelian category and a degree -/
abbrev JBDualComponents3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex (Opposite V) c × I
noncomputable abbrev JBDualComponents3Property (x : JBDualComponents3) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.homologyUnop X i).hom (HomologicalComplex.homologyUnop X i).inv = CategoryTheory.CategoryStruct.id _
/-- two shapes and the endpoints of a possible two-step path -/
abbrev JBShapePair : Type _ := Σ I : Type, ComplexShape I × ComplexShape I × I × I
noncomputable abbrev JBShapePairProperty (x : JBShapePair) : Prop := by
  rcases x with ⟨I, c, d, x, y⟩
  exact (ComplexShape.trans c d).Rel x y ↔ ∃ z, c.Rel x z ∧ d.Rel z y
/-- two indices of the identity shape -/
abbrev JBShapeIdentity : Type _ := Σ I : Type, I × I
noncomputable abbrev JBShapeIdentityProperty (x : JBShapeIdentity) : Prop := by
  rcases x with ⟨I, x, y⟩
  exact (ComplexShape.refl I).Rel x y ↔ x = y
/-- an integral step and two degrees -/
abbrev JBShapeShift : Type _ := ℤ × ℤ × ℤ
noncomputable abbrev JBShapeShiftProperty (x : JBShapeShift) : Prop := by
  rcases x with ⟨n, x, y⟩
  exact (ComplexShape.up' n).Rel x y ↔ (ComplexShape.down' n).Rel y x
/-- a total complex shape and two indices -/
abbrev JBTotalDegree : Type _ := Σ I : Type, Σ c : ComplexShape I, Σ _t : TotalComplexShape c c c, I × I
noncomputable abbrev JBTotalDegreeProperty (x : JBTotalDegree) : Prop := by
  rcases x with ⟨I, c, t, i, j⟩
  exact ComplexShape.π c c c (i,j) = TotalComplexShape.π c c c (i,j) ∧ ComplexShape.ε₁ c c c (i,j) = TotalComplexShape.ε₁ c c c (i,j) ∧ ComplexShape.ε₂ c c c (i,j) = TotalComplexShape.ε₂ c c c (i,j)
/-- an associative total shape and three indices -/
abbrev JBTotalAssociation : Type _ := Σ I : Type, Σ c : ComplexShape I, Σ _t : TotalComplexShape c c c, PLift (ComplexShape.Associative c c c c c c) × I × I × I
noncomputable abbrev JBTotalAssociationProperty (x : JBTotalAssociation) : Prop := by
  rcases x with ⟨I, c, t, ⟨h⟩, i, j, k⟩
  exact ComplexShape.r c c c c c (i,j,k) = ComplexShape.π c c c (i,ComplexShape.π c c c (j,k))
/-- a tensor sign convention and two indices -/
abbrev JBTensorSign : Type _ := Σ I : Type, Σ _m : AddMonoid I, Σ c : ComplexShape I, Σ _t : ComplexShape.TensorSigns c, I × I
noncomputable abbrev JBTensorSignProperty (x : JBTensorSign) : Prop := by
  rcases x with ⟨I, m, c, t, i, j⟩
  exact c.ε (i + j) = ComplexShape.TensorSigns.ε' c (Multiplicative.ofAdd i) * c.ε j
/-- two indices of a symmetric total complex shape -/
abbrev JBTotalSymmetrySign : Type _ := Σ I : Type, Σ c : ComplexShape I, Σ _t : TotalComplexShape c c c, Σ _s : TotalComplexShapeSymmetry c c c, PLift (TotalComplexShapeSymmetrySymmetry c c c) × I × I
noncomputable abbrev JBTotalSymmetrySignProperty (x : JBTotalSymmetrySign) : Prop := by
  rcases x with ⟨I, c, t, b, ⟨h⟩, i, j⟩
  exact ComplexShape.σ c c c j i = TotalComplexShapeSymmetry.σ c c c i j
/-- a pair of indices with prescribed total degree in a shape with interchange -/
abbrev JBTotalSymmetryIndex : Type _ := Σ I : Type, Σ c : ComplexShape I, Σ _t : TotalComplexShape c c c, Σ _s : TotalComplexShapeSymmetry c c c, Σ k : I, {p : I × I // ComplexShape.π c c c p = k}
noncomputable abbrev JBTotalSymmetryIndexProperty (x : JBTotalSymmetryIndex) : Prop := by
  rcases x with ⟨I, c, t, b, k, p⟩
  exact let e := ComplexShape.symmetryEquiv c c c k; e.symm (e p) = p
/-- a complex and the central degree of its three adjacent terms -/
abbrev JBNeighbour0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBNeighbour0Property (x : JBNeighbour0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, j⟩
  exact ∀ (i k : I) (hi : c.prev j = i) (hk : c.next j = k), CategoryTheory.CategoryStruct.comp (X.cyclesIsoSc' i j k hi hk).hom (X.cyclesIsoSc' i j k hi hk).inv = CategoryTheory.CategoryStruct.id _
/-- a complex and the central degree of its three adjacent terms -/
abbrev JBNeighbour1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBNeighbour1Property (x : JBNeighbour1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, j⟩
  exact ∀ (i k : I) (hi : c.prev j = i) (hk : c.next j = k), CategoryTheory.CategoryStruct.comp (X.opcyclesIsoSc' i j k hi hk).hom (X.opcyclesIsoSc' i j k hi hk).inv = CategoryTheory.CategoryStruct.id _
/-- a complex and the central degree of its three adjacent terms -/
abbrev JBNeighbour2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBNeighbour2Property (x : JBNeighbour2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, j⟩
  exact ∀ (i k : I) (hi : c.prev j = i) (hk : c.next j = k), CategoryTheory.CategoryStruct.comp (X.homologyIsoSc' i j k hi hk).hom (X.homologyIsoSc' i j k hi hk).inv = CategoryTheory.CategoryStruct.id _
/-- a degree in a complex over an abelian category -/
abbrev JBCycleArrow0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBCycleArrow0Property (x : JBCycleArrow0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.next i = j) (Y : V) (f : Quiver.Hom Y (X.X i)) (p : CategoryTheory.CategoryStruct.comp f (X.d i j) = 0), CategoryTheory.CategoryStruct.comp (X.liftCycles f j h p) (X.iCycles i) = f
/-- a degree in a complex over an abelian category -/
abbrev JBCycleArrow1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBCycleArrow1Property (x : JBCycleArrow1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.prev i = j) (Y : V) (f : Quiver.Hom (X.X i) Y) (p : CategoryTheory.CategoryStruct.comp (X.d j i) f = 0), CategoryTheory.CategoryStruct.comp (X.pOpcycles i) (X.descOpcycles f j h p) = f
/-- a degree in a complex over an abelian category -/
abbrev JBCycleArrow2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBCycleArrow2Property (x : JBCycleArrow2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.Rel i j) (Y : V) (f : Quiver.Hom Y (X.X i)) (p : CategoryTheory.CategoryStruct.comp f (X.d i j) = 0), CategoryTheory.CategoryStruct.comp (X.liftCycles' f j h p) (X.iCycles i) = f
/-- a degree in a complex over an abelian category -/
abbrev JBCycleArrow3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBCycleArrow3Property (x : JBCycleArrow3) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.Rel j i) (Y : V) (f : Quiver.Hom (X.X i) Y) (p : CategoryTheory.CategoryStruct.comp (X.d j i) f = 0), CategoryTheory.CategoryStruct.comp (X.pOpcycles i) (X.descOpcycles' f j h p) = f
/-- a degree in a complex in an abelian category -/
abbrev JBVanishingDifferential0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBVanishingDifferential0Property (x : JBVanishingDifferential0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.next i = j) (p : X.d i j = 0), CategoryTheory.CategoryStruct.comp (X.iCyclesIso i j h p).hom (X.iCyclesIso i j h p).inv = CategoryTheory.CategoryStruct.id _
/-- a degree in a complex in an abelian category -/
abbrev JBVanishingDifferential1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBVanishingDifferential1Property (x : JBVanishingDifferential1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.next i = j) (p : X.d i j = 0), CategoryTheory.CategoryStruct.comp (X.isoHomologyι i j h p).hom (X.isoHomologyι i j h p).inv = CategoryTheory.CategoryStruct.id _
/-- a degree in a complex in an abelian category -/
abbrev JBVanishingDifferential2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBVanishingDifferential2Property (x : JBVanishingDifferential2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.prev i = j) (p : X.d j i = 0), CategoryTheory.CategoryStruct.comp (X.pOpcyclesIso j i h p).hom (X.pOpcyclesIso j i h p).inv = CategoryTheory.CategoryStruct.id _
/-- a degree in a complex in an abelian category -/
abbrev JBVanishingDifferential3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBVanishingDifferential3Property (x : JBVanishingDifferential3) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ (j : I) (h : c.prev i = j) (p : X.d j i = 0), CategoryTheory.CategoryStruct.comp (X.isoHomologyπ j i h p).hom (X.isoHomologyπ j i h p).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category and a specified degree -/
abbrev JBComplexFunctorValue0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBComplexFunctorValue0Property (x : JBComplexFunctorValue0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.cyclesFunctor V c i).obj X = X.cycles i
/-- a complex in an abelian category and a specified degree -/
abbrev JBComplexFunctorValue1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBComplexFunctorValue1Property (x : JBComplexFunctorValue1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.opcyclesFunctor V c i).obj X = X.opcycles i
/-- a complex in an abelian category and a specified degree -/
abbrev JBComplexFunctorValue2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBComplexFunctorValue2Property (x : JBComplexFunctorValue2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact (HomologicalComplex.shortComplexFunctor' V c (c.prev i) i (c.next i)).obj X = X.sc' (c.prev i) i (c.next i) ∧ CategoryTheory.CategoryStruct.comp (HomologicalComplex.natIsoSc' V c (c.prev i) i (c.next i) rfl rfl).hom (HomologicalComplex.natIsoSc' V c (c.prev i) i (c.next i) rfl rfl).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category and a specified degree -/
abbrev JBComplexFunctorValue3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBComplexFunctorValue3Property (x : JBComplexFunctorValue3) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.homologyFunctorIso' V c (c.prev i) i (c.next i) rfl rfl).hom (HomologicalComplex.homologyFunctorIso' V c (c.prev i) i (c.next i) rfl rfl).inv = CategoryTheory.CategoryStruct.id _
/-- a short complex in an abelian category -/
abbrev JBExactLifting0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBExactLifting0Property (x : JBExactLifting0) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (h : S.Exact) (Y : V) [CategoryTheory.Mono S.f] (k : Quiver.Hom Y S.X₂) (p : CategoryTheory.CategoryStruct.comp k S.g = 0), CategoryTheory.CategoryStruct.comp (h.lift k p) S.f = k
/-- a short complex in an abelian category -/
abbrev JBExactLifting1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBExactLifting1Property (x : JBExactLifting1) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (h : S.Exact) (Y : V) [CategoryTheory.Epi S.g] (k : Quiver.Hom S.X₂ Y) (p : CategoryTheory.CategoryStruct.comp S.f k = 0), CategoryTheory.CategoryStruct.comp S.g (h.desc k p) = k
/-- a short complex in an abelian category -/
abbrev JBExactLifting2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBExactLifting2Property (x : JBExactLifting2) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (h : S.Exact) (Y : V) [CategoryTheory.Projective Y] (k : Quiver.Hom Y S.X₂) (p : CategoryTheory.CategoryStruct.comp k S.g = 0), CategoryTheory.CategoryStruct.comp (h.liftFromProjective k p) S.f = k
/-- a short complex in an abelian category -/
abbrev JBExactLifting3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBExactLifting3Property (x : JBExactLifting3) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (h : S.Exact) (Y : V) [CategoryTheory.Injective Y] (k : Quiver.Hom S.X₂ Y) (p : CategoryTheory.CategoryStruct.comp S.f k = 0), CategoryTheory.CategoryStruct.comp S.g (h.descToInjective k p) = k
/-- a short complex in an abelian category -/
abbrev JBInducedShort0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBInducedShort0Property (x : JBInducedShort0) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (Y : V) (k : Quiver.Hom Y S.opcycles) (p : CategoryTheory.CategoryStruct.comp k S.fromOpcycles = 0), CategoryTheory.CategoryStruct.comp (S.liftHomology k p) S.homologyι = k
/-- a short complex in an abelian category -/
abbrev JBInducedShort1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBInducedShort1Property (x : JBInducedShort1) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (Y : V) (k : Quiver.Hom S.cycles Y) (p : CategoryTheory.CategoryStruct.comp S.toCycles k = 0), CategoryTheory.CategoryStruct.comp S.homologyπ (S.descHomology k p) = k
/-- a short complex in an abelian category -/
abbrev JBInducedShort2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBInducedShort2Property (x : JBInducedShort2) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (Y : V) (k : Quiver.Hom Y S.X₂) (p : CategoryTheory.CategoryStruct.comp k S.g = 0), S.liftLeftHomology k p = CategoryTheory.CategoryStruct.comp (S.liftCycles k p) S.leftHomologyπ
/-- a short complex in an abelian category -/
abbrev JBInducedShort3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBInducedShort3Property (x : JBInducedShort3) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (Y : V) (k : Quiver.Hom S.X₂ Y) (p : CategoryTheory.CategoryStruct.comp S.f k = 0), S.descRightHomology k p = CategoryTheory.CategoryStruct.comp S.rightHomologyι (S.descOpcycles k p)
/-- a functor between abelian categories preserving zero maps and homology -/
abbrev JBPreservedFunctor0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ W : Type, Σ _w : CategoryTheory.Category.{0} W, Σ _b : CategoryTheory.Abelian W, Σ F : CategoryTheory.Functor V W, Σ z : PLift F.PreservesZeroMorphisms, PLift (let _ := z.down; F.PreservesHomology)
noncomputable abbrev JBPreservedFunctor0Property (x : JBPreservedFunctor0) : Prop := by
  rcases x with ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact CategoryTheory.CategoryStruct.comp (CategoryTheory.ShortComplex.cyclesFunctorIso F).hom (CategoryTheory.ShortComplex.cyclesFunctorIso F).inv = CategoryTheory.CategoryStruct.id _
/-- a functor between abelian categories preserving zero maps and homology -/
abbrev JBPreservedFunctor1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ W : Type, Σ _w : CategoryTheory.Category.{0} W, Σ _b : CategoryTheory.Abelian W, Σ F : CategoryTheory.Functor V W, Σ z : PLift F.PreservesZeroMorphisms, PLift (let _ := z.down; F.PreservesHomology)
noncomputable abbrev JBPreservedFunctor1Property (x : JBPreservedFunctor1) : Prop := by
  rcases x with ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact CategoryTheory.CategoryStruct.comp (CategoryTheory.ShortComplex.opcyclesFunctorIso F).hom (CategoryTheory.ShortComplex.opcyclesFunctorIso F).inv = CategoryTheory.CategoryStruct.id _
/-- a functor between abelian categories preserving zero maps and homology -/
abbrev JBPreservedFunctor2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ W : Type, Σ _w : CategoryTheory.Category.{0} W, Σ _b : CategoryTheory.Abelian W, Σ F : CategoryTheory.Functor V W, Σ z : PLift F.PreservesZeroMorphisms, PLift (let _ := z.down; F.PreservesHomology)
noncomputable abbrev JBPreservedFunctor2Property (x : JBPreservedFunctor2) : Prop := by
  rcases x with ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact CategoryTheory.CategoryStruct.comp (CategoryTheory.ShortComplex.homologyFunctorIso F).hom (CategoryTheory.ShortComplex.homologyFunctorIso F).inv = CategoryTheory.CategoryStruct.id _
/-- a functor between abelian categories preserving zero maps and homology -/
abbrev JBPreservedFunctor3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ W : Type, Σ _w : CategoryTheory.Category.{0} W, Σ _b : CategoryTheory.Abelian W, Σ F : CategoryTheory.Functor V W, Σ z : PLift F.PreservesZeroMorphisms, PLift (let _ := z.down; F.PreservesHomology)
noncomputable abbrev JBPreservedFunctor3Property (x : JBPreservedFunctor3) : Prop := by
  rcases x with ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact CategoryTheory.CategoryStruct.comp (CategoryTheory.ShortComplex.leftHomologyFunctorIso F).hom (CategoryTheory.ShortComplex.leftHomologyFunctorIso F).inv = CategoryTheory.CategoryStruct.id _
/-- a functor between abelian categories preserving zero maps and homology -/
abbrev JBPreservedFunctor4 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ W : Type, Σ _w : CategoryTheory.Category.{0} W, Σ _b : CategoryTheory.Abelian W, Σ F : CategoryTheory.Functor V W, Σ z : PLift F.PreservesZeroMorphisms, PLift (let _ := z.down; F.PreservesHomology)
noncomputable abbrev JBPreservedFunctor4Property (x : JBPreservedFunctor4) : Prop := by
  rcases x with ⟨V, v, a, W, w, b, F, ⟨z⟩, ⟨p⟩⟩
  exact CategoryTheory.CategoryStruct.comp (CategoryTheory.ShortComplex.rightHomologyFunctorIso F).hom (CategoryTheory.ShortComplex.rightHomologyFunctorIso F).inv = CategoryTheory.CategoryStruct.id _
/-- a small diagram of short complexes in an abelian category -/
abbrev JBShortLimit0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (CategoryTheory.ShortComplex V)
noncomputable abbrev JBShortLimit0Property (x : JBShortLimit0) : Prop := by
  rcases x with ⟨V, v, b, J, j, F⟩
  exact ∀ [CategoryTheory.Limits.HasLimitsOfShape J V], (CategoryTheory.ShortComplex.isLimitLimitCone F).lift (CategoryTheory.ShortComplex.limitCone F) = CategoryTheory.CategoryStruct.id _
/-- a small diagram of short complexes in an abelian category -/
abbrev JBShortLimit1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (CategoryTheory.ShortComplex V)
noncomputable abbrev JBShortLimit1Property (x : JBShortLimit1) : Prop := by
  rcases x with ⟨V, v, b, J, j, F⟩
  exact ∀ [CategoryTheory.Limits.HasLimitsOfShape J V], (CategoryTheory.ShortComplex.isLimitOfIsLimitπ (CategoryTheory.ShortComplex.limitCone F) (CategoryTheory.ShortComplex.isLimitπ₁MapConeLimitCone F) (CategoryTheory.ShortComplex.isLimitπ₂MapConeLimitCone F) (CategoryTheory.ShortComplex.isLimitπ₃MapConeLimitCone F)).lift (CategoryTheory.ShortComplex.limitCone F) = CategoryTheory.CategoryStruct.id _
/-- a small diagram of short complexes in an abelian category -/
abbrev JBShortColimit0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (CategoryTheory.ShortComplex V)
noncomputable abbrev JBShortColimit0Property (x : JBShortColimit0) : Prop := by
  rcases x with ⟨V, v, b, J, j, F⟩
  exact ∀ [CategoryTheory.Limits.HasColimitsOfShape J V], (CategoryTheory.ShortComplex.isColimitColimitCocone F).desc (CategoryTheory.ShortComplex.colimitCocone F) = CategoryTheory.CategoryStruct.id _
/-- a small diagram of short complexes in an abelian category -/
abbrev JBShortColimit1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (CategoryTheory.ShortComplex V)
noncomputable abbrev JBShortColimit1Property (x : JBShortColimit1) : Prop := by
  rcases x with ⟨V, v, b, J, j, F⟩
  exact ∀ [CategoryTheory.Limits.HasColimitsOfShape J V], (CategoryTheory.ShortComplex.isColimitOfIsColimitπ (CategoryTheory.ShortComplex.colimitCocone F) (CategoryTheory.ShortComplex.isColimitπ₁MapCoconeColimitCocone F) (CategoryTheory.ShortComplex.isColimitπ₂MapCoconeColimitCocone F) (CategoryTheory.ShortComplex.isColimitπ₃MapCoconeColimitCocone F)).desc (CategoryTheory.ShortComplex.colimitCocone F) = CategoryTheory.CategoryStruct.id _
/-- input to the snake lemma in an abelian category -/
abbrev JBSnakeReverse : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex.SnakeInput V
noncomputable abbrev JBSnakeReverseProperty (x : JBSnakeReverse) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact S.op.L₀ = S.L₃.op ∧ S.op.L₁ = S.L₂.op
/-- a homotopy between maps of short complexes -/
abbrev JBShortHomotopyReverse : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CategoryTheory.ShortComplex V, Σ Y : CategoryTheory.ShortComplex V, Σ f : Quiver.Hom X Y, Σ g : Quiver.Hom X Y, CategoryTheory.ShortComplex.Homotopy f g
noncomputable abbrev JBShortHomotopyReverseProperty (x : JBShortHomotopyReverse) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f, g, h⟩
  exact CategoryTheory.ShortComplex.Homotopy.unop (CategoryTheory.ShortComplex.Homotopy.op h) = h
/-- chosen homology map data for a short complex morphism -/
abbrev JBShortDataReverse : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CategoryTheory.ShortComplex V, Σ Y : CategoryTheory.ShortComplex V, Σ f : Quiver.Hom X Y, Σ p : X.HomologyData, Σ q : Y.HomologyData, CategoryTheory.ShortComplex.HomologyMapData f p q
noncomputable abbrev JBShortDataReverseProperty (x : JBShortDataReverse) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f, p, q, h⟩
  exact (CategoryTheory.ShortComplex.HomologyMapData.unop (CategoryTheory.ShortComplex.HomologyMapData.op h)).left.φK = h.left.φK
/-- a cochain complex starting at zero -/
abbrev JBInitialCochain0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ
noncomputable abbrev JBInitialCochain0Property (x : JBInitialCochain0) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp (X.opcycles₀Iso).hom (X.opcycles₀Iso).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex starting at zero -/
abbrev JBInitialCochain1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ
noncomputable abbrev JBInitialCochain1Property (x : JBInitialCochain1) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp (X.isoHomologyπ₀).hom (X.isoHomologyπ₀).inv = CategoryTheory.CategoryStruct.id _
/-- a short complex over an abelian category -/
abbrev JBInitialCochain2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBInitialCochain2Property (x : JBInitialCochain2) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp (X.homologyIsoImageICyclesCompPOpcycles).hom (X.homologyIsoImageICyclesCompPOpcycles).inv = CategoryTheory.CategoryStruct.id _
/-- a surjective linear map together with its kernel inclusion -/
abbrev JBSurjectiveKernelSequence : Type _ := Σ R : CommRingCat.{0}, Σ M : ModuleCat.{0} R, Σ N : ModuleCat.{0} R, Σ f : M →ₗ[R] N, PLift (Function.Surjective f)
noncomputable abbrev JBSurjectiveKernelSequenceProperty (x : JBSurjectiveKernelSequence) : Prop := by
  rcases x with ⟨R, M, N, f, ⟨p⟩⟩
  exact f.shortComplexKer.ShortExact
/-- a degree and an object in an abelian category with specified complex shape -/
abbrev JBSingleValue0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, I × V
noncomputable abbrev JBSingleValue0Property (x : JBSingleValue0) : Prop := by
  rcases x with ⟨V, v, a, I, c, i, A⟩
  classical
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleObjXSelf c i A).hom (HomologicalComplex.singleObjXSelf c i A).inv = CategoryTheory.CategoryStruct.id _
/-- a degree and an object in an abelian category with specified complex shape -/
abbrev JBSingleValue1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, I × V
noncomputable abbrev JBSingleValue1Property (x : JBSingleValue1) : Prop := by
  rcases x with ⟨V, v, a, I, c, i, A⟩
  classical
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleObjCyclesSelfIso c i A).hom (HomologicalComplex.singleObjCyclesSelfIso c i A).inv = CategoryTheory.CategoryStruct.id _
/-- a degree and an object in an abelian category with specified complex shape -/
abbrev JBSingleValue2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, I × V
noncomputable abbrev JBSingleValue2Property (x : JBSingleValue2) : Prop := by
  rcases x with ⟨V, v, a, I, c, i, A⟩
  classical
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleObjOpcyclesSelfIso c i A).hom (HomologicalComplex.singleObjOpcyclesSelfIso c i A).inv = CategoryTheory.CategoryStruct.id _
/-- a degree and an object in an abelian category with specified complex shape -/
abbrev JBSingleValue3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, I × V
noncomputable abbrev JBSingleValue3Property (x : JBSingleValue3) : Prop := by
  rcases x with ⟨V, v, a, I, c, i, A⟩
  classical
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleObjHomologySelfIso c i A).hom (HomologicalComplex.singleObjHomologySelfIso c i A).inv = CategoryTheory.CategoryStruct.id _
/-- a degree and an object in an abelian category with specified complex shape -/
abbrev JBSingleValue4 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, I × V
noncomputable abbrev JBSingleValue4Property (x : JBSingleValue4) : Prop := by
  rcases x with ⟨V, v, a, I, c, i, A⟩
  classical
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleObjXIsoOfEq c i A i rfl).hom (HomologicalComplex.singleObjXIsoOfEq c i A i rfl).inv = CategoryTheory.CategoryStruct.id _
/-- two endomorphisms with both products zero and a complex shape on natural degrees -/
abbrev JBAlternatingShape0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ A : V, Σ f : Quiver.Hom A A, Σ t : Quiver.Hom A A, PLift (CategoryTheory.CategoryStruct.comp f t = 0) × PLift (CategoryTheory.CategoryStruct.comp t f = 0) × ComplexShape ℕ
noncomputable abbrev JBAlternatingShape0Property (x : JBAlternatingShape0) : Prop := by
  rcases x with ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  exact ∀ (d : ∀ i j, c.Rel i j → Odd (i+j)) (n : ℕ) (p : c.Rel (c.prev n) n) (q : c.Rel n (c.next n)) (r : Even n), CategoryTheory.CategoryStruct.comp (HomologicalComplex.alternatingConstScIsoEven A h g d p q r).hom (HomologicalComplex.alternatingConstScIsoEven A h g d p q r).inv = CategoryTheory.CategoryStruct.id _
/-- two endomorphisms with both products zero and a complex shape on natural degrees -/
abbrev JBAlternatingShape1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ A : V, Σ f : Quiver.Hom A A, Σ t : Quiver.Hom A A, PLift (CategoryTheory.CategoryStruct.comp f t = 0) × PLift (CategoryTheory.CategoryStruct.comp t f = 0) × ComplexShape ℕ
noncomputable abbrev JBAlternatingShape1Property (x : JBAlternatingShape1) : Prop := by
  rcases x with ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  exact ∀ (d : ∀ i j, c.Rel i j → Odd (i+j)) (n : ℕ) (p : c.Rel (c.prev n) n) (q : c.Rel n (c.next n)) (r : Odd n), CategoryTheory.CategoryStruct.comp (HomologicalComplex.alternatingConstScIsoOdd A h g d p q r).hom (HomologicalComplex.alternatingConstScIsoOdd A h g d p q r).inv = CategoryTheory.CategoryStruct.id _
/-- two endomorphisms with both products zero and a complex shape on natural degrees -/
abbrev JBAlternatingShape2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ A : V, Σ f : Quiver.Hom A A, Σ t : Quiver.Hom A A, PLift (CategoryTheory.CategoryStruct.comp f t = 0) × PLift (CategoryTheory.CategoryStruct.comp t f = 0) × ComplexShape ℕ
noncomputable abbrev JBAlternatingShape2Property (x : JBAlternatingShape2) : Prop := by
  rcases x with ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  exact ∀ (d : ∀ i j, c.Rel i j → Odd (i+j)) (n : ℕ) (p : c.Rel (c.prev n) n) (q : c.Rel n (c.next n)) (r : Even n), CategoryTheory.CategoryStruct.comp (HomologicalComplex.alternatingConstHomologyIsoEven A h g d p q r).hom (HomologicalComplex.alternatingConstHomologyIsoEven A h g d p q r).inv = CategoryTheory.CategoryStruct.id _
/-- two endomorphisms with both products zero and a complex shape on natural degrees -/
abbrev JBAlternatingShape3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ A : V, Σ f : Quiver.Hom A A, Σ t : Quiver.Hom A A, PLift (CategoryTheory.CategoryStruct.comp f t = 0) × PLift (CategoryTheory.CategoryStruct.comp t f = 0) × ComplexShape ℕ
noncomputable abbrev JBAlternatingShape3Property (x : JBAlternatingShape3) : Prop := by
  rcases x with ⟨V, v, a, A, f, t, ⟨h⟩, ⟨g⟩, c⟩
  classical
  exact ∀ (d : ∀ i j, c.Rel i j → Odd (i+j)) (n : ℕ) (p : c.Rel (c.prev n) n) (q : c.Rel n (c.next n)) (r : Odd n), CategoryTheory.CategoryStruct.comp (HomologicalComplex.alternatingConstHomologyIsoOdd A h g d p q r).hom (HomologicalComplex.alternatingConstHomologyIsoOdd A h g d p q r).inv = CategoryTheory.CategoryStruct.id _
/-- a diagram of complexes indexed by a small category -/
abbrev JBDegreewiseUniversal0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (HomologicalComplex V c)
noncomputable abbrev JBDegreewiseUniversal0Property (x : JBDegreewiseUniversal0) : Prop := by
  rcases x with ⟨V, v, a, I, c, J, j, F⟩
  exact ∀ [CategoryTheory.Limits.HasLimitsOfShape J V], (HomologicalComplex.isLimitConeOfHasLimitEval F).lift (HomologicalComplex.coneOfHasLimitEval F) = CategoryTheory.CategoryStruct.id _
/-- a diagram of complexes indexed by a small category -/
abbrev JBDegreewiseUniversal1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (HomologicalComplex V c)
noncomputable abbrev JBDegreewiseUniversal1Property (x : JBDegreewiseUniversal1) : Prop := by
  rcases x with ⟨V, v, a, I, c, J, j, F⟩
  exact ∀ [CategoryTheory.Limits.HasColimitsOfShape J V], (HomologicalComplex.isColimitCoconeOfHasColimitEval F).desc (HomologicalComplex.coconeOfHasColimitEval F) = CategoryTheory.CategoryStruct.id _
/-- a diagram of complexes indexed by a small category -/
abbrev JBDegreewiseUniversal2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (HomologicalComplex V c)
noncomputable abbrev JBDegreewiseUniversal2Property (x : JBDegreewiseUniversal2) : Prop := by
  rcases x with ⟨V, v, a, I, c, J, j, F⟩
  exact ∀ (s : CategoryTheory.Limits.Cone F) (h : ∀ i, CategoryTheory.Limits.IsLimit ((HomologicalComplex.eval V c i).mapCone s)), (HomologicalComplex.isLimitOfEval F s h).lift s = CategoryTheory.CategoryStruct.id _
/-- a diagram of complexes indexed by a small category -/
abbrev JBDegreewiseUniversal3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ J : Type, Σ _j : CategoryTheory.Category.{0} J, CategoryTheory.Functor J (HomologicalComplex V c)
noncomputable abbrev JBDegreewiseUniversal3Property (x : JBDegreewiseUniversal3) : Prop := by
  rcases x with ⟨V, v, a, I, c, J, j, F⟩
  exact ∀ (s : CategoryTheory.Limits.Cocone F) (h : ∀ i, CategoryTheory.Limits.IsColimit ((HomologicalComplex.eval V c i).mapCocone s)), (HomologicalComplex.isColimitOfEval F s h).desc s = CategoryTheory.CategoryStruct.id _
/-- two adjacent degrees with Euler signs -/
abbrev JBEulerSign : Type _ := Σ I : Type, Σ c : ComplexShape I, Σ _e : c.EulerCharSigns, Σ i : I, Σ j : I, PLift (c.Rel i j)
noncomputable abbrev JBEulerSignProperty (x : JBEulerSign) : Prop := by
  rcases x with ⟨I, c, e, i, j, ⟨h⟩⟩
  exact ComplexShape.EulerCharSigns.χ c j = - c.χ i
/-- a complex over a field with finite dimensional terms and a finite set containing their rank support -/
abbrev JBEulerFinite0 : Type _ := Σ K : Type, Σ _k : Field K, Σ I : Type, Σ c : ComplexShape I, Σ _e : c.EulerCharSigns, Σ X : HomologicalComplex (ModuleCat.{0} K) c, Σ s : Finset I, PLift (∀ i, Module.Finite K (X.X i)) × PLift (GradedObject.finrankSupport X.X ⊆ s)
noncomputable abbrev JBEulerFinite0Property (x : JBEulerFinite0) : Prop := by
  rcases x with ⟨K, k, I, c, e, X, s, ⟨d⟩, ⟨h⟩⟩
  exact HomologicalComplex.eulerChar X = GradedObject.eulerChar c X.X ∧ GradedObject.eulerChar c X.X = s.sum (fun i => (c.χ i : ℤ) * Module.finrank K (X.X i))
/-- a complex over a field with finite dimensional homology and a finite set containing their rank support -/
abbrev JBEulerFinite1 : Type _ := Σ K : Type, Σ _k : Field K, Σ I : Type, Σ c : ComplexShape I, Σ _e : c.EulerCharSigns, Σ X : HomologicalComplex (ModuleCat.{0} K) c, Σ s : Finset I, PLift (∀ i, Module.Finite K ((fun i => X.homology i) i)) × PLift (GradedObject.finrankSupport (fun i => X.homology i) ⊆ s)
noncomputable abbrev JBEulerFinite1Property (x : JBEulerFinite1) : Prop := by
  rcases x with ⟨K, k, I, c, e, X, s, ⟨d⟩, ⟨h⟩⟩
  exact HomologicalComplex.homologyEulerChar X = GradedObject.eulerChar c (fun i => X.homology i) ∧ GradedObject.eulerChar c (fun i => X.homology i) = s.sum (fun i => (c.χ i : ℤ) * Module.finrank K ((fun i => X.homology i) i))
/-- a cochain complex starting at zero -/
abbrev JBCochainAugment : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ
noncomputable abbrev JBCochainAugmentProperty (x : JBCochainAugment) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (Y : V) (f : Quiver.Hom ((CochainComplex.single₀ V).obj Y) X), let p := CochainComplex.fromSingle₀Equiv X Y f; CochainComplex.fromSingle₀AsComplex X Y f = CochainComplex.augment X p.val p.property
/-- a cochain complex starting at zero -/
abbrev JBCochainTruncate : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ
noncomputable abbrev JBCochainTruncateProperty (x : JBCochainTruncate) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact (CochainComplex.fromSingle₀Equiv (CochainComplex.truncate.obj X) (X.X 0) (CochainComplex.toTruncate X)).val = X.d 0 1
/-- a cochain complex starting at zero -/
abbrev JBCochainRestore : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ
noncomputable abbrev JBCochainRestoreProperty (x : JBCochainRestore) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp (CochainComplex.augmentTruncate X).hom (CochainComplex.augmentTruncate X).inv = CategoryTheory.CategoryStruct.id _
/-- a shape in an abelian category and a specified degree -/
abbrev JBComplexFunctorIdentity : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, I
noncomputable abbrev JBComplexFunctorIdentityProperty (x : JBComplexFunctorIdentity) : Prop := by
  rcases x with ⟨V, v, a, I, c, i⟩
  classical
  exact CategoryTheory.CategoryStruct.comp (CategoryTheory.Functor.mapHomologicalComplexIdIso V c).hom (CategoryTheory.Functor.mapHomologicalComplexIdIso V c).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleCompEvalIsoSelf V c i).hom (HomologicalComplex.singleCompEvalIsoSelf V c i).inv = CategoryTheory.CategoryStruct.id _
/-- a shape and a degree for a complex over an abelian category -/
abbrev JBComplexSingleFunctor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, I
noncomputable abbrev JBComplexSingleFunctorProperty (x : JBComplexSingleFunctor) : Prop := by
  rcases x with ⟨V, v, a, I, c, i⟩
  classical
  exact ∀ (F : CategoryTheory.Functor V V) [F.PreservesZeroMorphisms], CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleMapHomologicalComplex F c i).hom (HomologicalComplex.singleMapHomologicalComplex F c i).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBComplexIsoMap : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBComplexIsoMapProperty (x : JBComplexIsoMap) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact ∀ (F G : CategoryTheory.Functor V V) [F.PreservesZeroMorphisms] [G.PreservesZeroMorphisms] (e : CategoryTheory.Iso F G), CategoryTheory.CategoryStruct.comp ((CategoryTheory.NatIso.mapHomologicalComplex e c).app X).hom ((CategoryTheory.NatIso.mapHomologicalComplex e c).app X).inv = CategoryTheory.CategoryStruct.id _
/-- an isomorphism of complexes and a degree -/
abbrev JBComplexComponents : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ X : HomologicalComplex V c, Σ Y : HomologicalComplex V c, CategoryTheory.Iso X Y × I
noncomputable abbrev JBComplexComponentsProperty (x : JBComplexComponents) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, Y, e, i⟩
  exact (HomologicalComplex.Hom.isoOfComponents (HomologicalComplex.Hom.isoApp e) (fun j k _ => e.hom.comm j k)).hom.f i = e.hom.f i
/-- a complex and two degrees -/
abbrev JBComplexNaturalD : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I × I
noncomputable abbrev JBComplexNaturalDProperty (x : JBComplexNaturalD) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i, j⟩
  exact (HomologicalComplex.dNatTrans V c i j).app X = X.d i j
/-- two parallel maps of complexes and a degree -/
abbrev JBComplexAdditive : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ X : HomologicalComplex V c, Σ Y : HomologicalComplex V c, Quiver.Hom X Y × Quiver.Hom X Y × I
noncomputable abbrev JBComplexAdditiveProperty (x : JBComplexAdditive) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, Y, f, g, i⟩
  exact HomologicalComplex.Hom.fAddMonoidHom i (f + g) = f.f i + g.f i
/-- a short complex and a stage in the forward construction -/
abbrev JBRecursiveCochain : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V × ℕ
noncomputable abbrev JBRecursiveCochainProperty (x : JBRecursiveCochain) : Prop := by
  rcases x with ⟨V, v, a, S, n⟩
  exact ∀ (t : ∀ (T : CategoryTheory.ShortComplex V), Σ' (Y : V) (f : Quiver.Hom T.X₃ Y), CategoryTheory.CategoryStruct.comp T.g f = 0), (CochainComplex.mk S.X₁ S.X₂ S.X₃ S.f S.g S.zero t).X (n+2) = (CochainComplex.mkAux S.X₁ S.X₂ S.X₃ S.f S.g S.zero t n).X₃
/-- a short complex and a stage of the chain construction -/
abbrev JBRecursiveChain : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V × ℕ
noncomputable abbrev JBRecursiveChainProperty (x : JBRecursiveChain) : Prop := by
  rcases x with ⟨V, v, a, S, n⟩
  exact ∀ (t : ∀ (T : CategoryTheory.ShortComplex V), Σ' (Y : V) (f : Quiver.Hom Y T.X₁), CategoryTheory.CategoryStruct.comp f T.f = 0), (ChainComplex.mk S.X₃ S.X₂ S.X₁ S.g S.f S.zero t).X (n+2) = (ChainComplex.mkAux S.X₃ S.X₂ S.X₁ S.g S.f S.zero t n).X₁ ∧ CategoryTheory.CategoryStruct.comp (ChainComplex.mkXIso S.X₃ S.X₂ S.X₁ S.g S.f S.zero t n).hom (ChainComplex.mkXIso S.X₃ S.X₂ S.X₁ S.g S.f S.zero t n).inv = CategoryTheory.CategoryStruct.id _
/-- an arrow starting an inductive cochain complex -/
abbrev JBRecursiveCochainMap : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : V, Σ Y : V, Quiver.Hom X Y
noncomputable abbrev JBRecursiveCochainMapProperty (x : JBRecursiveCochainMap) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ (t : ∀ {U W : V} (u : Quiver.Hom U W), Σ' (Z : V) (w : Quiver.Hom W Z), CategoryTheory.CategoryStruct.comp u w = 0), (CochainComplex.mk' X Y f t).d 0 1 = f
/-- an arrow and an index for an inductive chain complex -/
abbrev JBRecursiveChainMap : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : V, Σ Y : V, Quiver.Hom Y X × ℕ
noncomputable abbrev JBRecursiveChainMapProperty (x : JBRecursiveChainMap) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f, n⟩
  exact ∀ (t : ∀ {U W : V} (u : Quiver.Hom W U), Σ' (Z : V) (w : Quiver.Hom Z W), CategoryTheory.CategoryStruct.comp w u = 0), CategoryTheory.CategoryStruct.comp (ChainComplex.mk'XIso X Y f t n).hom (ChainComplex.mk'XIso X Y f t n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map and an index -/
abbrev JBCochainMaps : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℕ, Σ Y : CochainComplex V ℕ, Quiver.Hom X Y × ℕ
noncomputable abbrev JBCochainMapsProperty (x : JBCochainMaps) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f, n⟩
  exact (CochainComplex.ofHom (X := X) (Y := Y) f.f (fun i => f.comm i (i+1))).f n = f.f n
/-- a cochain complex and an index -/
abbrev JBCochainTerms : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ × ℕ
noncomputable abbrev JBCochainTermsProperty (x : JBCochainTerms) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact (CochainComplex.of X.X (fun i => X.d i (i+1)) (fun i => X.d_comp_d i (i+1) (i+2))).X n = X.X n
/-- two cochain complexes for the recursive construction of a cochain map -/
abbrev JBCochainSuccessor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ × CochainComplex V ℕ
noncomputable abbrev JBCochainSuccessorProperty (x : JBCochainSuccessor) : Prop := by
  rcases x with ⟨V, v, a, X, Y⟩
  exact ∀ (u : Quiver.Hom (X.X 0) (Y.X 0)) (v : Quiver.Hom (X.X 1) (Y.X 1)) (h : CategoryTheory.CategoryStruct.comp u (Y.d 0 1) = CategoryTheory.CategoryStruct.comp (X.d 0 1) v) (t : ∀ (n : ℕ) (p : Σ' (f : Quiver.Hom (X.X n) (Y.X n)) (g : Quiver.Hom (X.X (n+1)) (Y.X (n+1))), CategoryTheory.CategoryStruct.comp f (Y.d n (n+1)) = CategoryTheory.CategoryStruct.comp (X.d n (n+1)) g), Σ' (k : Quiver.Hom (X.X (n+2)) (Y.X (n+2))), CategoryTheory.CategoryStruct.comp p.2.1 (Y.d (n+1) (n+2)) = CategoryTheory.CategoryStruct.comp (X.d (n+1) (n+2)) k), (CochainComplex.mkHom X Y u v h t).f 0 = u ∧ (CochainComplex.mkHom X Y u v h t).f 1 = v
/-- a cochain complex in an abelian category and a cutoff degree -/
abbrev JBCochainBoundary0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ
noncomputable abbrev JBCochainBoundary0Property (x : JBCochainBoundary0) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact ∀ (i : ℤ) (h : n < i), CategoryTheory.CategoryStruct.comp (X.truncGEXIso n i h).hom (X.truncGEXIso n i h).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex in an abelian category and a cutoff degree -/
abbrev JBCochainBoundary1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ
noncomputable abbrev JBCochainBoundary1Property (x : JBCochainBoundary1) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact ∀ (i : ℤ) (h : i < n), CategoryTheory.CategoryStruct.comp (X.truncLEXIso n i h).hom (X.truncLEXIso n i h).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex in an abelian category and a cutoff degree -/
abbrev JBCochainBoundary2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ
noncomputable abbrev JBCochainBoundary2Property (x : JBCochainBoundary2) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact CategoryTheory.CategoryStruct.comp (X.truncGEXIsoOpcycles n).hom (X.truncGEXIsoOpcycles n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex in an abelian category and a cutoff degree -/
abbrev JBCochainBoundary3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ
noncomputable abbrev JBCochainBoundary3Property (x : JBCochainBoundary3) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact CategoryTheory.CategoryStruct.comp (X.truncLEXIsoCycles n).hom (X.truncLEXIsoCycles n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex, a shift and a degree -/
abbrev JBCochainShifted0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ × ℤ
noncomputable abbrev JBCochainShifted0Property (x : JBCochainShifted0) : Prop := by
  rcases x with ⟨V, v, a, X, n, i⟩
  exact CategoryTheory.CategoryStruct.comp ((CochainComplex.shiftEval V n i (n + i) rfl).app X).hom ((CochainComplex.shiftEval V n i (n + i) rfl).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex, a shift and a degree -/
abbrev JBCochainShifted1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ × ℤ
noncomputable abbrev JBCochainShifted1Property (x : JBCochainShifted1) : Prop := by
  rcases x with ⟨V, v, a, X, n, i⟩
  exact CategoryTheory.CategoryStruct.comp ((CochainComplex.shiftShortComplexFunctorIso V n i (n + i) rfl).app X).hom ((CochainComplex.shiftShortComplexFunctorIso V n i (n + i) rfl).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map over an abelian category -/
abbrev JBConeShift0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeShift0Property (x : JBConeShift0) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ n : ℤ, CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.shiftIso f n).hom (CochainComplex.mappingCone.shiftIso f n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map over an abelian category -/
abbrev JBConeShift1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeShift1Property (x : JBConeShift1) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ n : ℤ, CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.shiftTriangleIso f n).hom (CochainComplex.mappingCone.shiftTriangleIso f n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map over an abelian category -/
abbrev JBConeShift2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeShift2Property (x : JBConeShift2) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ n : ℤ, CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.shiftTrianglehIso f n).hom (CochainComplex.mappingCone.shiftTrianglehIso f n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map over an abelian category -/
abbrev JBConeShift3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeShift3Property (x : JBConeShift3) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.rotateTrianglehIso f).hom (CochainComplex.mappingCone.rotateTrianglehIso f).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map in an abelian category -/
abbrev JBConeDistinguished : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeDistinguishedProperty (x : JBConeDistinguished) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact CochainComplex.mappingCone.triangleh f ∈ HomotopyCategory.Pretriangulated.distinguishedTriangles V
/-- a cochain map in an abelian category -/
abbrev JBConeSquare : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeSquareProperty (x : JBConeSquare) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ (A B : CochainComplex V ℤ) (g : Quiver.Hom A B) (u : Quiver.Hom X A) (w : Quiver.Hom Y B) (p : CategoryTheory.CategoryStruct.comp f w = CategoryTheory.CategoryStruct.comp u g), (CochainComplex.mappingCone.triangleMap f g u w p).hom₃ = CochainComplex.mappingCone.map f g u w p
/-- a cochain map to be transported by additive endofunctors -/
abbrev JBAdditiveCone0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBAdditiveCone0Property (x : JBAdditiveCone0) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive] (n : ℤ), CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.mapHomologicalComplexXIso f F n).hom (CochainComplex.mappingCone.mapHomologicalComplexXIso f F n).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map to be transported by additive endofunctors -/
abbrev JBAdditiveCone1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBAdditiveCone1Property (x : JBAdditiveCone1) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive], CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.mapHomologicalComplexIso f F).hom (CochainComplex.mappingCone.mapHomologicalComplexIso f F).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map to be transported by additive endofunctors -/
abbrev JBAdditiveCone2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBAdditiveCone2Property (x : JBAdditiveCone2) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive], CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.mapTriangleIso f F).hom (CochainComplex.mappingCone.mapTriangleIso f F).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain map to be transported by additive endofunctors -/
abbrev JBAdditiveCone3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBAdditiveCone3Property (x : JBAdditiveCone3) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive], CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.mapTrianglehIso f F).hom (CochainComplex.mappingCone.mapTrianglehIso f F).inv = CategoryTheory.CategoryStruct.id _
/-- a short complex of cochain complexes -/
abbrev JBSplitConnection : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex (CochainComplex V ℤ)
noncomputable abbrev JBSplitConnectionProperty (x : JBSplitConnection) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (b : ∀ i, (S.map (HomologicalComplex.eval V (ComplexShape.up ℤ) i)).Splitting), (CochainComplex.triangleOfDegreewiseSplit S b).mor₃ = CochainComplex.homOfDegreewiseSplit S b
/-- a short complex of cochain complexes -/
abbrev JBSplitRotation : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex (CochainComplex V ℤ)
noncomputable abbrev JBSplitRotationProperty (x : JBSplitRotation) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact ∀ (b : ∀ i, (S.map (HomologicalComplex.eval V (ComplexShape.up ℤ) i)).Splitting), CategoryTheory.CategoryStruct.comp (CochainComplex.trianglehOfDegreewiseSplitRotateRotateIso S b).hom (CochainComplex.trianglehOfDegreewiseSplitRotateRotateIso S b).inv = CategoryTheory.CategoryStruct.id _
/-- a short complex of cochain complexes -/
abbrev JBConeDescShort : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex (CochainComplex V ℤ)
noncomputable abbrev JBConeDescShortProperty (x : JBConeDescShort) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact CategoryTheory.CategoryStruct.comp (CochainComplex.mappingCone.inr S.f) (CochainComplex.mappingCone.descShortComplex S) = S.g
/-- a cochain map and the triangles of its composites -/
abbrev JBConeComp : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeCompProperty (x : JBConeComp) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ (Z : CochainComplex V ℤ) (g : Quiver.Hom Y Z), (CochainComplex.mappingConeCompTriangleh f g).obj₁ = (HomotopyCategory.quotient V (ComplexShape.up ℤ)).obj (CochainComplex.mappingConeCompTriangle f g).obj₁
/-- a cochain map and the rotation of its cone triangle -/
abbrev JBConeRotated : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBConeRotatedProperty (x : JBConeRotated) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact (CochainComplex.mappingCone.triangleRotateShortComplex f).f = (CochainComplex.mappingCone.triangle f).rotate.mor₁
/-- a cochain map with the first projection of its mapping cocone -/
abbrev JBCoconeSplit : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBCoconeSplitProperty (x : JBCoconeSplit) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ p : ℤ, CategoryTheory.CategoryStruct.comp ((CochainComplex.mappingCocone.inl f).v p p (add_zero p)) ((CochainComplex.mappingCocone.fst f).f p) = CategoryTheory.CategoryStruct.id _
/-- a cochain complex over an abelian category -/
abbrev JBCochainShifts0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBCochainShifts0Property (x : JBCochainShifts0) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp ((CochainComplex.shiftFunctorZero' V 0 rfl).app X).hom ((CochainComplex.shiftFunctorZero' V 0 rfl).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex over an abelian category -/
abbrev JBCochainShifts1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBCochainShifts1Property (x : JBCochainShifts1) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ n i : ℤ, CategoryTheory.CategoryStruct.comp ((CochainComplex.shiftFunctorAdd' V n i (n + i) rfl).app X).hom ((CochainComplex.shiftFunctorAdd' V n i (n + i) rfl).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex over an abelian category -/
abbrev JBCochainShifts2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBCochainShifts2Property (x : JBCochainShifts2) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ n i : ℤ, CategoryTheory.CategoryStruct.comp ((CochainComplex.ShiftSequence.shiftIso V n i (n + i) rfl).app X).hom ((CochainComplex.ShiftSequence.shiftIso V n i (n + i) rfl).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex over an abelian category -/
abbrev JBCochainShifts3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBCochainShifts3Property (x : JBCochainShifts3) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive] (n : ℤ), CategoryTheory.CategoryStruct.comp ((CategoryTheory.Functor.mapCochainComplexShiftIso F n).app X).hom ((CategoryTheory.Functor.mapCochainComplexShiftIso F n).app X).inv = CategoryTheory.CategoryStruct.id _
/-- an abelian category with a chosen derived category -/
abbrev JBDerivedComparisons0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, HasDerivedCategory.{0} V
noncomputable abbrev JBDerivedComparisons0Property (x : JBDerivedComparisons0) : Prop := by
  rcases x with ⟨V, v, a, d⟩
  exact CategoryTheory.CategoryStruct.comp (DerivedCategory.quotientCompQhIso V).hom (DerivedCategory.quotientCompQhIso V).inv = CategoryTheory.CategoryStruct.id _
/-- an abelian category with a chosen derived category -/
abbrev JBDerivedComparisons1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, HasDerivedCategory.{0} V
noncomputable abbrev JBDerivedComparisons1Property (x : JBDerivedComparisons1) : Prop := by
  rcases x with ⟨V, v, a, d⟩
  exact CategoryTheory.CategoryStruct.comp (DerivedCategory.Plus.quotientCompQhIso V).hom (DerivedCategory.Plus.quotientCompQhIso V).inv = CategoryTheory.CategoryStruct.id _
/-- an abelian category with a chosen derived category -/
abbrev JBDerivedComparisons2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, HasDerivedCategory.{0} V
noncomputable abbrev JBDerivedComparisons2Property (x : JBDerivedComparisons2) : Prop := by
  rcases x with ⟨V, v, a, d⟩
  exact ∀ (X : CochainComplex V ℤ) (n : ℤ), CategoryTheory.CategoryStruct.comp ((DerivedCategory.homologyFunctorFactors V n).app X).hom ((DerivedCategory.homologyFunctorFactors V n).app X).inv = CategoryTheory.CategoryStruct.id _
/-- an abelian category with a chosen derived category -/
abbrev JBDerivedComparisons3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, HasDerivedCategory.{0} V
noncomputable abbrev JBDerivedComparisons3Property (x : JBDerivedComparisons3) : Prop := by
  rcases x with ⟨V, v, a, d⟩
  exact ∀ (X : V) (n : ℤ), CategoryTheory.CategoryStruct.comp ((DerivedCategory.singleFunctorCompHomologyFunctorIso V n).app X).hom ((DerivedCategory.singleFunctorCompHomologyFunctorIso V n).app X).inv = CategoryTheory.CategoryStruct.id _
/-- an abelian category with a chosen derived category -/
abbrev JBDerivedComparisons4 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, HasDerivedCategory.{0} V
noncomputable abbrev JBDerivedComparisons4Property (x : JBDerivedComparisons4) : Prop := by
  rcases x with ⟨V, v, a, d⟩
  exact ∀ (X : CochainComplex V ℤ) (n : ℤ), CategoryTheory.CategoryStruct.comp ((HomotopyCategory.homologyFunctorFactors V (ComplexShape.up ℤ) n).app X).hom ((HomotopyCategory.homologyFunctorFactors V (ComplexShape.up ℤ) n).app X).inv = CategoryTheory.CategoryStruct.id _
/-- an abelian category with extension groups, three objects and an extension degree -/
abbrev JBExtAdditivity0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _d : PLift (CategoryTheory.HasExt.{0} V), V × V × V × ℕ
noncomputable abbrev JBExtAdditivity0Property (x : JBExtAdditivity0) : Prop := by
  rcases x with ⟨V, v, a, ⟨d⟩, A, B, C, n⟩
  exact let e := CategoryTheory.Abelian.Ext.biprodAddEquiv (X₁ := A) (X₂ := B) (Y := C) (n := n); ∀ x, e.symm (e x) = x
/-- an abelian category with extension groups, three objects and an extension degree -/
abbrev JBExtAdditivity1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _d : PLift (CategoryTheory.HasExt.{0} V), V × V × V × ℕ
noncomputable abbrev JBExtAdditivity1Property (x : JBExtAdditivity1) : Prop := by
  rcases x with ⟨V, v, a, ⟨d⟩, A, B, C, n⟩
  exact let e := CategoryTheory.Abelian.Ext.addEquivBiprod (X := C) (Y₁ := A) (Y₂ := B) (n := n); ∀ x, e.symm (e x) = x
/-- an abelian category with extension groups, an object and an extension degree -/
abbrev JBExtAdditivity2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _d : PLift (CategoryTheory.HasExt.{0} V), V × ℕ
noncomputable abbrev JBExtAdditivity2Property (x : JBExtAdditivity2) : Prop := by
  rcases x with ⟨V, v, a, ⟨d⟩, C, n⟩
  exact ∀ (J : Type) [Fintype J] (Y : J → V) (b : CategoryTheory.Limits.Bicone Y) (h : b.IsBilimit), let e := CategoryTheory.Abelian.Ext.biproductAddEquiv h C n; ∀ x, e.symm (e x) = x
/-- an abelian category with extension groups, an object and an extension degree -/
abbrev JBExtAdditivity3 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _d : PLift (CategoryTheory.HasExt.{0} V), V × ℕ
noncomputable abbrev JBExtAdditivity3Property (x : JBExtAdditivity3) : Prop := by
  rcases x with ⟨V, v, a, ⟨d⟩, C, n⟩
  exact ∀ (J : Type) [Fintype J] (Y : J → V) (b : CategoryTheory.Limits.Bicone Y) (h : b.IsBilimit), let e := CategoryTheory.Abelian.Ext.addEquivBiproduct C h n; ∀ x, e.symm (e x) = x
/-- a degree in a shape covered by two complementary embeddings -/
abbrev JBComplementaryIndex : Type _ := Σ I : Type, Σ J : Type, Σ K : Type, Σ c : ComplexShape I, Σ d : ComplexShape J, Σ b : ComplexShape K, Σ e : ComplexShape.Embedding c b, Σ f : ComplexShape.Embedding d b, PLift (e.AreComplementary f) × K
noncomputable abbrev JBComplementaryIndexProperty (x : JBComplementaryIndex) : Prop := by
  rcases x with ⟨I, J, K, c, d, b, e, f, ⟨h⟩, k⟩
  exact h.equiv (h.equiv.symm k) = k
/-- a degree of the first of two complementary embedded shapes -/
abbrev JBComplementaryFamilies : Type _ := Σ I : Type, Σ J : Type, Σ K : Type, Σ c : ComplexShape I, Σ d : ComplexShape J, Σ b : ComplexShape K, Σ e : ComplexShape.Embedding c b, Σ f : ComplexShape.Embedding d b, PLift (e.AreComplementary f) × I
noncomputable abbrev JBComplementaryFamiliesProperty (x : JBComplementaryFamilies) : Prop := by
  rcases x with ⟨I, J, K, c, d, b, e, f, ⟨h⟩, i⟩
  exact ∀ (X : K → Type) (x : ∀ i, X (e.f i)) (y : ∀ j, X (f.f j)), h.desc' x y (Sum.inl i) = x i
/-- a pair of complexes over shapes related by an embedding reflecting the differential relation -/
abbrev JBExtensionArrow : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ J : Type, Σ d : ComplexShape J, Σ e : ComplexShape.Embedding c d, PLift e.IsRelIff × HomologicalComplex V d × HomologicalComplex V c
noncomputable abbrev JBExtensionArrowProperty (x : JBExtensionArrow) : Prop := by
  rcases x with ⟨V, v, a, I, c, J, d, e, ⟨h⟩, X, Y⟩
  exact ∀ (f : Quiver.Hom (X.restriction e) Y) (p : e.HasLift f) (j : J), (e.liftExtend f p).f j = ComplexShape.Embedding.liftExtend.f f j
/-- a pair of complexes over shapes related by an embedding reflecting the differential relation -/
abbrev JBRestrictionArrow : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ J : Type, Σ d : ComplexShape J, Σ e : ComplexShape.Embedding c d, PLift e.IsRelIff × HomologicalComplex V d × HomologicalComplex V c
noncomputable abbrev JBRestrictionArrowProperty (x : JBRestrictionArrow) : Prop := by
  rcases x with ⟨V, v, a, I, c, J, d, e, ⟨h⟩, X, Y⟩
  exact ∀ (f : Quiver.Hom X (Y.extend e)) (i : I), (e.homRestrict f).f i = ComplexShape.Embedding.homRestrict.f f i
/-- a cochain complex and a cutoff degree -/
abbrev JBTruncationFactor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ
noncomputable abbrev JBTruncationFactorProperty (x : JBTruncationFactor) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact CategoryTheory.CategoryStruct.comp (X.shortComplexTruncLE n).g (X.shortComplexTruncLEX₃ToTruncGE n (n+1) rfl) = X.πTruncGE (n+1)
/-- a cochain complex with two consecutive truncation levels -/
abbrev JBTruncationExtension : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ
noncomputable abbrev JBTruncationExtensionProperty (x : JBTruncationExtension) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact X.shortComplexTruncLEX₃ToTruncGE n (n+1) rfl = HomologicalComplex.shortComplexTruncLEX₃ToTruncGE X (ComplexShape.Embedding.embeddingUpInt_areComplementary n (n+1) rfl)
/-- a degree in a complex over an abelian category -/
abbrev JBExtensionValue : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBExtensionValueProperty (x : JBExtensionValue) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.extend.XIso X (i := some i) (j := i) rfl).hom (HomologicalComplex.extend.XIso X (i := some i) (j := i) rfl).inv = CategoryTheory.CategoryStruct.id _
/-- an isomorphism between cochain complexes -/
abbrev JBResolutionIso0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, CategoryTheory.Iso X Y
noncomputable abbrev JBResolutionIso0Property (x : JBResolutionIso0) : Prop := by
  rcases x with ⟨V, v, a, X, Y, e⟩
  exact CochainComplex.IsKInjective X ↔ CochainComplex.IsKInjective Y
/-- an isomorphism between cochain complexes -/
abbrev JBResolutionIso1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, CategoryTheory.Iso X Y
noncomputable abbrev JBResolutionIso1Property (x : JBResolutionIso1) : Prop := by
  rcases x with ⟨V, v, a, X, Y, e⟩
  exact CochainComplex.IsKProjective X ↔ CochainComplex.IsKProjective Y
/-- a degree in a complex over an abelian category -/
abbrev JBSingleDirection0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBSingleDirection0Property (x : JBSingleDirection0) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  classical
  exact ∀ (A : V) (f : Quiver.Hom (X.X i) A) (h : ∀ j, c.Rel j i → CategoryTheory.CategoryStruct.comp (X.d j i) f = 0), (HomologicalComplex.mkHomToSingle (K := X) (j := i) f h).f i = CategoryTheory.CategoryStruct.comp f (HomologicalComplex.singleObjXSelf c i A).inv
/-- a degree in a complex over an abelian category -/
abbrev JBSingleDirection1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBSingleDirection1Property (x : JBSingleDirection1) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  classical
  exact ∀ (A : V) (f : Quiver.Hom A (X.X i)) (h : ∀ j, c.Rel i j → CategoryTheory.CategoryStruct.comp f (X.d i j) = 0), (HomologicalComplex.mkHomFromSingle (K := X) (j := i) f h).f i = CategoryTheory.CategoryStruct.comp (HomologicalComplex.singleObjXSelf c i A).hom f
/-- a degree in a complex over an abelian category -/
abbrev JBSingleDirection2 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBSingleDirection2Property (x : JBSingleDirection2) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  classical
  exact CategoryTheory.CategoryStruct.comp ((HomologicalComplex.homologyFunctorSingleIso V c i).app (X.X i)).hom ((HomologicalComplex.homologyFunctorSingleIso V c i).app (X.X i)).inv = CategoryTheory.CategoryStruct.id _
/-- a cochain complex in an abelian category -/
abbrev JBShiftedTriple : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBShiftedTripleProperty (x : JBShiftedTriple) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (n i j k : ℤ), CategoryTheory.CategoryStruct.comp ((CochainComplex.shiftShortComplexFunctor' V n i j k (n+i) (n+j) (n+k) rfl rfl rfl).app X).hom ((CochainComplex.shiftShortComplexFunctor' V n i j k (n+i) (n+j) (n+k) rfl rfl rfl).app X).inv = CategoryTheory.CategoryStruct.id _
/-- an object in an abelian category and an integer degree -/
abbrev JBCochainSingleMap : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, V × ℤ
noncomputable abbrev JBCochainSingleMapProperty (x : JBCochainSingleMap) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive], CategoryTheory.CategoryStruct.comp ((CategoryTheory.Functor.mapCochainComplexSingleFunctor F n).app X).hom ((CategoryTheory.Functor.mapCochainComplexSingleFunctor F n).app X).inv = CategoryTheory.CategoryStruct.id _ ∧ (CochainComplex.singleFunctor V n).obj X = (HomologicalComplex.single V (ComplexShape.up ℤ) n).obj X
/-- a cochain complex in an abelian category -/
abbrev JBCompositeComplex : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBCompositeComplexProperty (x : JBCompositeComplex) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (F G H : CategoryTheory.Functor V V) [F.Additive] [G.Additive] [H.Additive] (e : CategoryTheory.Iso (F.comp G) H), CategoryTheory.CategoryStruct.comp ((CategoryTheory.Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app X).hom ((CategoryTheory.Functor.mapHomologicalComplexCompIso e (ComplexShape.up ℤ)).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a nonnegative cochain complex and a target object -/
abbrev JBCochainZeroTarget : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ × V
noncomputable abbrev JBCochainZeroTargetProperty (x : JBCochainZeroTarget) : Prop := by
  rcases x with ⟨V, v, a, X, A⟩
  exact let e := CochainComplex.toSingle₀Equiv X A; ∀ f, e (e.symm f) = f
/-- a nonnegative cochain complex -/
abbrev JBCochainAugmentBack : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℕ
noncomputable abbrev JBCochainAugmentBackProperty (x : JBCochainAugmentBack) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (A : V) (f : Quiver.Hom A (X.X 0)) (p : CategoryTheory.CategoryStruct.comp f (X.d 0 1) = 0), CategoryTheory.CategoryStruct.comp (CochainComplex.truncateAugment X f p).hom (CochainComplex.truncateAugment X f p).inv = CategoryTheory.CategoryStruct.id _
/-- an object of an abelian category -/
abbrev JBAlternatingZero : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, V
noncomputable abbrev JBAlternatingZeroProperty (x : JBAlternatingZero) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp (ChainComplex.alternatingConstHomologyZero X).hom (ChainComplex.alternatingConstHomologyZero X).inv = CategoryTheory.CategoryStruct.id _
/-- a short exact sequence in an abelian category with a chosen derived category -/
abbrev JBSingleTriangleIso : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _d : HasDerivedCategory.{0} V, Σ S : CategoryTheory.ShortComplex V, PLift S.ShortExact
noncomputable abbrev JBSingleTriangleIsoProperty (x : JBSingleTriangleIso) : Prop := by
  rcases x with ⟨V, v, a, d, S, ⟨h⟩⟩
  exact CategoryTheory.CategoryStruct.comp (h.singleTriangleIso).hom (h.singleTriangleIso).inv = CategoryTheory.CategoryStruct.id _
/-- a map of short exact sequences of objects -/
abbrev JBTriangleMorphism0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _d : HasDerivedCategory.{0} V, Σ S : CategoryTheory.ShortComplex V, Σ T : CategoryTheory.ShortComplex V, PLift S.ShortExact × PLift T.ShortExact × Quiver.Hom S T
noncomputable abbrev JBTriangleMorphism0Property (x : JBTriangleMorphism0) : Prop := by
  rcases x with ⟨V, v, a, d, S, T, ⟨h⟩, ⟨k⟩, f⟩
  exact (CategoryTheory.ShortComplex.ShortExact.singleTriangle.map h k f).hom₁ = (DerivedCategory.singleFunctor V 0).map f.τ₁
/-- a map of short exact sequences of cochain complexes -/
abbrev JBTriangleMorphism1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ _d : HasDerivedCategory.{0} V, Σ S : CategoryTheory.ShortComplex (CochainComplex V ℤ), Σ T : CategoryTheory.ShortComplex (CochainComplex V ℤ), PLift S.ShortExact × PLift T.ShortExact × Quiver.Hom S T
noncomputable abbrev JBTriangleMorphism1Property (x : JBTriangleMorphism1) : Prop := by
  rcases x with ⟨V, v, a, d, S, T, ⟨h⟩, ⟨k⟩, f⟩
  exact (DerivedCategory.triangleOfSES.map h k f).hom₁ = DerivedCategory.Q.map f.τ₁
/-- an abelian category with chosen derived category -/
abbrev JBPlusDerivedComparison : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, HasDerivedCategory.{0} V
noncomputable abbrev JBPlusDerivedComparisonProperty (x : JBPlusDerivedComparison) : Prop := by
  rcases x with ⟨V, v, a, d⟩
  exact CategoryTheory.CategoryStruct.comp (DerivedCategory.Plus.QCompιIso V).hom (DerivedCategory.Plus.QCompιIso V).inv = CategoryTheory.CategoryStruct.id _
/-- a morphism and two distinct related degrees of a complex shape -/
abbrev JBTwoTermSource : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ i : I, Σ j : I, Σ X : V, Σ Y : V, PLift (c.Rel i j) × PLift (i ≠ j) × Quiver.Hom X Y
noncomputable abbrev JBTwoTermSourceProperty (x : JBTwoTermSource) : Prop := by
  rcases x with ⟨V, v, a, I, c, i, j, X, Y, ⟨p⟩, ⟨h⟩, f⟩
  exact CategoryTheory.CategoryStruct.comp (HomologicalComplex.doubleXIso₀ f p).hom (HomologicalComplex.doubleXIso₀ f p).inv = CategoryTheory.CategoryStruct.id _ ∧ CategoryTheory.CategoryStruct.comp (HomologicalComplex.doubleXIso₁ f p h).hom (HomologicalComplex.doubleXIso₁ f p h).inv = CategoryTheory.CategoryStruct.id _
/-- a morphism in two consecutive distinct degrees -/
abbrev JBTwoTermArrow : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ i : I, Σ j : I, Σ X : V, Σ Y : V, PLift (c.Rel i j) × PLift (i ≠ j) × Quiver.Hom X Y
noncomputable abbrev JBTwoTermArrowProperty (x : JBTwoTermArrow) : Prop := by
  rcases x with ⟨V, v, a, I, c, i, j, X, Y, ⟨p⟩, ⟨h⟩, f⟩
  exact ∀ (T : HomologicalComplex V c) (u : Quiver.Hom X (T.X i)) (w : Quiver.Hom Y (T.X j)) (b : CategoryTheory.CategoryStruct.comp u (T.d i j) = CategoryTheory.CategoryStruct.comp f w) (g : ∀ k, c.Rel j k → CategoryTheory.CategoryStruct.comp w (T.d j k) = 0), (HomologicalComplex.mkHomFromDouble (f := f) (K := T) p h u w b g).f i = CategoryTheory.CategoryStruct.comp (HomologicalComplex.doubleXIso₀ f p).hom u
/-- an object and a degree of a complex shape -/
abbrev JBShapeCorepresentative : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ _c : ComplexShape I, V × I
noncomputable abbrev JBShapeCorepresentativeProperty (x : JBShapeCorepresentative) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  classical
  exact ∀ [c.HasNoLoop] (h : ∃ j, c.Rel i j), HomologicalComplex.evalCompCoyonedaCorepresentative c X i = HomologicalComplex.double (CategoryTheory.CategoryStruct.id X) h.choose_spec
/-- a map of complexes over an abelian category -/
abbrev JBCofiberArrow : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ X : HomologicalComplex V c, Σ Y : HomologicalComplex V c, Quiver.Hom X Y
noncomputable abbrev JBCofiberArrowProperty (x : JBCofiberArrow) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, Y, f⟩
  classical
  exact ∀ (p : ∀ j, ∃ i, c.Rel i j) (g : Quiver.Hom X Y) (e : CategoryTheory.Iso (CategoryTheory.Arrow.mk f) (CategoryTheory.Arrow.mk g)), (HomologicalComplex.homotopyCofiber.mapArrowIso f g p e).hom = HomologicalComplex.homotopyCofiber.mapArrowHom f g p e.hom
/-- a map of complexes over an abelian category -/
abbrev JBCofiberDescent : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ X : HomologicalComplex V c, Σ Y : HomologicalComplex V c, Quiver.Hom X Y
noncomputable abbrev JBCofiberDescentProperty (x : JBCofiberDescent) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, Y, f⟩
  classical
  exact ∀ (p : ∀ j, ∃ i, c.Rel i j) (Z : HomologicalComplex V c), let e := HomologicalComplex.homotopyCofiber.descEquiv f Z p; ∀ x, e (e.symm x) = x
/-- a map of complexes over an abelian category -/
abbrev JBCofiberComponent : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ X : HomologicalComplex V c, Σ Y : HomologicalComplex V c, Quiver.Hom X Y
noncomputable abbrev JBCofiberComponentProperty (x : JBCofiberComponent) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, Y, f⟩
  classical
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive] (i : I), (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjIso f F).hom.f i = (HomologicalComplex.homotopyCofiber.mapHomologicalComplexObjXIso f F i).hom
/-- a complex in an abelian category -/
abbrev JBCylinderLeft : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBCylinderLeftProperty (x : JBCylinderLeft) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ (i j : I) (h : c.Rel j i), CategoryTheory.CategoryStruct.comp (HomologicalComplex.cylinder.inlX X i j h) ((HomologicalComplex.cylinder.π X).f j) = 0
/-- a complex in an abelian category -/
abbrev JBCylinderRight : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBCylinderRightProperty (x : JBCylinderRight) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ i : I, CategoryTheory.CategoryStruct.comp (HomologicalComplex.cylinder.inrX X i) ((HomologicalComplex.cylinder.π X).f i) = (CategoryTheory.Limits.biprod.desc (CategoryTheory.CategoryStruct.id X) (CategoryTheory.CategoryStruct.id X)).f i
/-- a complex in an abelian category -/
abbrev JBCylinderHomotopy : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBCylinderHomotopyProperty (x : JBCylinderHomotopy) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ (_h : ∀ j, ∃ i, c.Rel i j), HomologicalComplex.cylinder.πCompι₀Homotopy.nullHomotopicMap X = CategoryTheory.CategoryStruct.comp (HomologicalComplex.cylinder.π X) (HomologicalComplex.cylinder.ι₀ X) - CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBCylinderFunctor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBCylinderFunctorProperty (x : JBCylinderFunctor) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  classical
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive] (p : ∀ j, ∃ i, c.Rel i j), CategoryTheory.CategoryStruct.comp (HomologicalComplex.cylinder.mapHomologicalComplexObjIso X F p).hom (HomologicalComplex.cylinder.mapHomologicalComplexObjIso X F p).inv = CategoryTheory.CategoryStruct.id _
/-- a segment of four consecutive terms in an exact sequence -/
abbrev JBExactFour0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ n : ℕ, Σ S : CategoryTheory.ComposableArrows V (n+3), Σ i : ℕ, PLift S.Exact × PLift (i ≤ n)
noncomputable abbrev JBExactFour0Property (x : JBExactFour0) : Prop := by
  rcases x with ⟨V, v, a, n, S, i, ⟨h⟩, ⟨p⟩⟩
  exact (h.cokerIsoKer i p).hom = h.toIsComplex.cokerToKer i p ∧ CategoryTheory.CategoryStruct.comp (h.cokerIsoKer i p).hom (h.cokerIsoKer i p).inv = CategoryTheory.CategoryStruct.id _
/-- a segment of four consecutive terms in an exact sequence -/
abbrev JBExactFour1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ n : ℕ, Σ S : CategoryTheory.ComposableArrows V (n+3), Σ i : ℕ, PLift S.Exact × PLift (i ≤ n)
noncomputable abbrev JBExactFour1Property (x : JBExactFour1) : Prop := by
  rcases x with ⟨V, v, a, n, S, i, ⟨h⟩, ⟨p⟩⟩
  exact (h.opcyclesIsoCycles i p).hom = h.toIsComplex.opcyclesToCycles i p ∧ CategoryTheory.CategoryStruct.comp (h.opcyclesIsoCycles i p).hom (h.opcyclesIsoCycles i p).inv = CategoryTheory.CategoryStruct.id _
/-- a homotopy between parallel maps and a degree -/
abbrev JBHomotopyComponentSum : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ X : HomologicalComplex V c, Σ Y : HomologicalComplex V c, Σ f : Quiver.Hom X Y, Σ g : Quiver.Hom X Y, Homotopy f g × I
noncomputable abbrev JBHomotopyComponentSumProperty (x : JBHomotopyComponentSum) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, Y, f, g, h, i⟩
  exact f - g = Homotopy.nullHomotopicMap h.hom ∧ (Homotopy.nullHomotopicMap h.hom).f i = dNext i h.hom + prevD i h.hom
/-- a complex indexed by the integers -/
abbrev JBCochainDirection0 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, ChainComplex V ℤ
noncomputable abbrev JBCochainDirection0Property (x : JBCochainDirection0) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp ((ChainComplex.cochainComplexEquivalence V).unitIso.app X).hom ((ChainComplex.cochainComplexEquivalence V).unitIso.app X).inv = CategoryTheory.CategoryStruct.id _
/-- a complex indexed by the integers -/
abbrev JBCochainDirection1 : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ
noncomputable abbrev JBCochainDirection1Property (x : JBCochainDirection1) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact CategoryTheory.CategoryStruct.comp ((CochainComplex.opEquivalence V).unitIso.app (Opposite.op X)).hom ((CochainComplex.opEquivalence V).unitIso.app (Opposite.op X)).inv = CategoryTheory.CategoryStruct.id _
/-- a complex of functors, a source object and a degree -/
abbrev JBFunctorComplex : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ T : Type, Σ _t : CategoryTheory.Category.{0} T, HomologicalComplex (CategoryTheory.Functor T V) c × T × I
noncomputable abbrev JBFunctorComplexProperty (x : JBFunctorComplex) : Prop := by
  rcases x with ⟨V, v, a, I, c, T, t, X, Y, i⟩
  exact (HomologicalComplex.complexOfFunctorsToFunctorToComplex.obj X).obj Y = X.asFunctor.obj Y ∧ (X.asFunctor.obj Y).X i = (X.X i).obj Y
/-- a short complex over an abelian category -/
abbrev JBImageKernelMap : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CategoryTheory.ShortComplex V
noncomputable abbrev JBImageKernelMapProperty (x : JBImageKernelMap) : Prop := by
  rcases x with ⟨V, v, a, S⟩
  exact CategoryTheory.CategoryStruct.comp (imageToKernel S.f S.g S.zero) (CategoryTheory.Limits.kernelSubobject S.g).arrow = (CategoryTheory.Limits.imageSubobject S.f).arrow
/-- a map of complexes inducing an isomorphism at a degree -/
abbrev JBQuasiIsoDegree : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ X : HomologicalComplex V c, Σ Y : HomologicalComplex V c, Σ f : Quiver.Hom X Y, Σ i : I, PLift (QuasiIsoAt f i)
noncomputable abbrev JBQuasiIsoDegreeProperty (x : JBQuasiIsoDegree) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, Y, f, i, ⟨p⟩⟩
  exact (isoOfQuasiIsoAt f i).hom = HomologicalComplex.homologyMap f i
/-- a complex and two degrees -/
abbrev JBBoundaryNatural : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I × I
noncomputable abbrev JBBoundaryNaturalProperty (x : JBBoundaryNatural) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i, j⟩
  exact (HomologicalComplex.natTransOpCyclesToCycles V c i j).app X = X.opcyclesToCycles i j
/-- a cochain map over an abelian category -/
abbrev JBInjectiveFactor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ X : CochainComplex V ℤ, Σ Y : CochainComplex V ℤ, Quiver.Hom X Y
noncomputable abbrev JBInjectiveFactorProperty (x : JBInjectiveFactor) : Prop := by
  rcases x with ⟨V, v, a, X, Y, f⟩
  exact ∀ [CategoryTheory.EnoughInjectives V], CategoryTheory.CategoryStruct.comp (CochainComplex.cm5b.i f) (CochainComplex.cm5b.p X Y) = f ∧ CochainComplex.degreewiseEpiWithInjectiveKernel (CochainComplex.cm5b.p X Y)
/-- a cochain complex and an integer degree -/
abbrev JBInjectiveTerms : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex V ℤ × ℤ
noncomputable abbrev JBInjectiveTermsProperty (x : JBInjectiveTerms) : Prop := by
  rcases x with ⟨V, v, a, X, n⟩
  exact ∀ [CategoryTheory.EnoughInjectives V], CategoryTheory.Injective ((CochainComplex.cm5b.I X).X n)
/-- a short exact sequence whose middle homology vanishes at two adjacent degrees -/
abbrev JBConnectingIsomorphism : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ S : CategoryTheory.ShortComplex (HomologicalComplex V c), Σ i : I, Σ j : I, PLift S.ShortExact × PLift (c.Rel i j) × PLift (CategoryTheory.Limits.IsZero (S.X₂.homology i)) × PLift (CategoryTheory.Limits.IsZero (S.X₂.homology j))
noncomputable abbrev JBConnectingIsomorphismProperty (x : JBConnectingIsomorphism) : Prop := by
  rcases x with ⟨V, v, a, I, c, S, i, j, ⟨h⟩, ⟨r⟩, ⟨u⟩, ⟨w⟩⟩
  exact (h.δIso i j r u w).hom = h.δ i j r
/-- a map of short exact sequences and two adjacent degrees -/
abbrev JBSnakeMorphism : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, Σ S : CategoryTheory.ShortComplex (HomologicalComplex V c), Σ T : CategoryTheory.ShortComplex (HomologicalComplex V c), Σ i : I, Σ j : I, PLift S.ShortExact × PLift T.ShortExact × PLift (c.Rel i j) × Quiver.Hom S T
noncomputable abbrev JBSnakeMorphismProperty (x : JBSnakeMorphism) : Prop := by
  rcases x with ⟨V, v, a, I, c, S, T, i, j, ⟨h⟩, ⟨k⟩, ⟨r⟩, f⟩
  exact (HomologicalComplex.HomologySequence.mapSnakeInput f h k i j r).f₀ = (HomologicalComplex.homologyFunctor V c i).mapShortComplex.map f
/-- an ideal and an index for its inverse system of powers -/
abbrev JBIdealPowerDiagram : Type _ := Σ R : CommRingCat.{0}, Ideal R × ℕ
noncomputable abbrev JBIdealPowerDiagramProperty (x : JBIdealPowerDiagram) : Prop := by
  rcases x with ⟨R, J, n⟩
  exact (localCohomology.idealPowersDiagram J).obj (Opposite.op n) = J ^ n
/-- an integral displacement and two bidegrees in the first quadrant -/
abbrev JBSpectralBidegree : Type _ := (ℤ × ℤ) × (ℕ × ℕ) × (ℕ × ℕ)
noncomputable abbrev JBSpectralBidegreeProperty (x : JBSpectralBidegree) : Prop := by
  rcases x with ⟨u, p, q⟩
  exact (ComplexShape.spectralSequenceNat u).Rel p q ↔ (p.1 : ℤ) + u.1 = q.1 ∧ (p.2 : ℤ) + u.2 = q.2
/-- a degree in a complex over an abelian category -/
abbrev JBLocalizationHomology : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c × I
noncomputable abbrev JBLocalizationHomologyProperty (x : JBLocalizationHomology) : Prop := by
  rcases x with ⟨V, v, a, I, c, X, i⟩
  exact ∀ [CategoryTheory.MorphismProperty.HasLocalization.{0} (HomologicalComplex.quasiIso V c)], CategoryTheory.CategoryStruct.comp ((HomologicalComplexUpToQuasiIso.homologyFunctorFactors V c i).app X).hom ((HomologicalComplexUpToQuasiIso.homologyFunctorFactors V c i).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a complex over an abelian category -/
abbrev JBQuotientHomotopy : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBQuotientHomotopyProperty (x : JBQuotientHomotopy) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact ∀ [CategoryTheory.MorphismProperty.HasLocalization.{0} (HomologicalComplex.quasiIso V c)] [c.QFactorsThroughHomotopy V], CategoryTheory.CategoryStruct.comp ((HomologicalComplexUpToQuasiIso.quotientCompQhIso V c).app X).hom ((HomologicalComplexUpToQuasiIso.quotientCompQhIso V c).app X).inv = CategoryTheory.CategoryStruct.id _
/-- a complex in an abelian category -/
abbrev JBLocalizedFunctor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, Σ I : Type, Σ c : ComplexShape I, HomologicalComplex V c
noncomputable abbrev JBLocalizedFunctorProperty (x : JBLocalizedFunctor) : Prop := by
  rcases x with ⟨V, v, a, I, c, X⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.Additive] [F.PreservesHomology], (F.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism c).functor.obj X = (F.mapHomologicalComplex c).obj X
/-- a bounded below cochain complex in an abelian category -/
abbrev JBPlusFunctor : Type _ := Σ V : Type, Σ _v : CategoryTheory.Category.{0} V, Σ _a : CategoryTheory.Abelian V, CochainComplex.Plus V
noncomputable abbrev JBPlusFunctorProperty (x : JBPlusFunctor) : Prop := by
  rcases x with ⟨V, v, a, X⟩
  exact ∀ (F : CategoryTheory.Functor V V) [F.PreservesZeroMorphisms], CategoryTheory.CategoryStruct.comp (F.mapCochainComplexPlusCompι.app X).hom (F.mapCochainComplexPlusCompι.app X).inv = CategoryTheory.CategoryStruct.id _
section DifferentialSquares
open CategoryTheory CategoryTheory.Limits Opposite
abbrev JFSCVSquareOf (C : Type) [Leanify.Types.SmallCategory C] := Σ X Y : Arrow C, X ⟶ Y
open Classical in
noncomputable abbrev JFSCVLeftOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSCVSquareOf C) : S.1.left ⟶ S.2.1.left := S.2.2.left
open Classical in
noncomputable abbrev JFSCVRightOf {C : Type} [Leanify.Types.SmallCategory C] (S : JFSCVSquareOf C) : S.1.right ⟶ S.2.1.right := S.2.2.right
open Classical in
noncomputable abbrev JFSCVFirstOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] {X Y : JEShortComplexOf C} (f : X ⟶ Y) : JFSCVSquareOf C := ⟨_, _, ShortComplex.fFunctor.map f⟩
open Classical in
noncomputable abbrev JFSCVSecondOf {C : Type} [Leanify.Types.SmallCategory C] [Limits.HasZeroMorphisms C] {X Y : JEShortComplexOf C} (f : X ⟶ Y) : JFSCVSquareOf C := ⟨_, _, ShortComplex.gFunctor.map f⟩
end DifferentialSquares
end Leanify.Types
