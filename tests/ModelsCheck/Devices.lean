import Leanify.Library.TypesModel
import Leanify.Denote
import Leanify.Vocab
import Mathlib.Algebra.Group.Invertible.Basic
import Mathlib.Data.Nat.Prime.Defs

/- Checks for ledger entries represented by an existing phrase of the field types. -/
open Leanify.Types

-- A unary constructor can require a class with a fixed scalar argument.
-- Supplying just the underlying normed group does not meet that requirement.
section
open Leanify

private def scalarVocab : Vocab := { tycons := [
  { name := [], lean := [] },
  { name := [], lean := [], args := [.real] },
  { name := [], lean := [], needs := [0, 1] }] }

private def dualTy := Ty.tapp (.tcon 2) (.par 0)
private def groupTy := Ty.tapp (.tcon 0) (.par 0)
private def spaceTy := Ty.tapp (.tapp (.tcon 1) .real) (.par 0)

example : scalarVocab.tyNeedsMissing [.par 0] (· == groupTy) dualTy = [spaceTy] := rfl
example : scalarVocab.tyNeedsMissing [.par 0] (fun t => t == groupTy || t == spaceTy)
    dualTy = [] := rfl
end

-- Each compatible filter basis of GapFamilies33 is recovered from the
-- family of its sets. The extra conditions are proofs.
private theorem basis_eq_of_sets {X : Type} {A B : FilterBasis X} (h : A.sets = B.sets) :
    A = B := by
  cases A
  cases B
  congr

private theorem additive_basis_eq {G : Type} [AddGroup G] {A B : AddGroupFilterBasis G}
    (h : A.sets = B.sets) : A = B := by
  cases A
  cases B
  congr
  exact basis_eq_of_sets h

example {G : Type} [Group G] (C : Set (Set G)) :
    IsGroupFilterBasisOf C ↔ ∃! B : GroupFilterBasis G, B.sets = C := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B, rfl, fun D h => by cases D; cases B; congr; exact basis_eq_of_sets h⟩
  · exact ExistsUnique.exists

example {G : Type} [AddGroup G] (C : Set (Set G)) :
    IsAddGroupFilterBasisOf C ↔ ∃! B : AddGroupFilterBasis G, B.sets = C := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B, rfl, fun _ h => additive_basis_eq h⟩
  · exact ExistsUnique.exists

example {R : Type} [Ring R] (C : Set (Set R)) :
    IsRingFilterBasisOf C ↔ ∃! B : RingFilterBasis R, B.sets = C := by
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨B, rfl, fun D h => by cases D; cases B; congr; exact additive_basis_eq h⟩
  · exact ExistsUnique.exists

-- The two preservation conditions in GapDeviceVA1 are exactly the data
-- needed to bundle a function as a TopHom or BotHom.
example {X Y : Type} [LE X] [OrderTop X] [LE Y] [OrderTop Y] (f : X → Y) :
    VAIsTopHomOf f ↔ ∃ g : TopHom X Y, ⇑g = f := by
  constructor
  · intro h
    exact ⟨⟨f, h⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact map_top g

example {X Y : Type} [LE X] [OrderBot X] [LE Y] [OrderBot Y] (f : X → Y) :
    VAIsBotHomOf f ↔ ∃ g : BotHom X Y, ⇑g = f := by
  constructor
  · intro h
    exact ⟨⟨f, h⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact map_bot g

-- A unit supplies the unique inverse required by Invertible.
example {M : Type} [Monoid M] (a : M) : Nonempty (Invertible a) ↔ IsUnitOf a :=
  nonempty_invertible_iff_isUnit a

-- A Sylow subgroup named without a prime can be given by any prime witnessing it.
example {G : Type} [Group G] {p : ℕ} [hp : Fact p.Prime] (P : Sylow p G) :
    JAIsSylowOf ((P : Subgroup G) : Set G) :=
  ⟨p, hp, P, rfl⟩

-- The canonical one-adjoined copy has the usual inclusion.
example {A : Type} (a : A) :
    letI : QWithOneOver A (WithOne A) := ⟨Equiv.refl _⟩
    QWithOneCoeOf a = (a : WithOne A) := rfl

-- The module of coinvariants in GapSortJF39 has the quotient as its carrier.
example {G V K : Type} [Group G] [CommRing K] [AddCommGroup V] [Module K V]
    (r : G → V → V) :
    ModuleCat.carrier (JFCoinvariantsObjOf (K := K) r) = (QArep K r).Coinvariants := rfl

-- The predicate in Library.Numbers and the carrier of Nat.Primes agree.
example (x : ℝ) :
    (Leanify.Prelude.isInt x ∧ 2 ≤ x ∧ ∀ a b : ℝ,
      (Leanify.Prelude.isNat a ∧ Leanify.Prelude.isNat b) ∧ a * b = x → a = 1 ∨ b = 1) ↔
      ∃ p : Nat.Primes, (p.val : ℝ) = x := by
  constructor
  · rintro ⟨⟨k, rfl⟩, hk, h⟩
    have h2 : (2 : ℤ) ≤ k := by exact_mod_cast hk
    lift k to ℕ using (by omega)
    simp only [Int.cast_natCast] at hk h ⊢
    refine ⟨⟨k, Nat.prime_def.mpr ⟨by exact_mod_cast hk, ?_⟩⟩, rfl⟩
    rintro m ⟨n, he⟩
    have hm := h m n ⟨⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, by exact_mod_cast he.symm⟩
    have : m = 1 ∨ n = 1 := by exact_mod_cast hm
    rcases this with hm | hn
    · exact Or.inl hm
    · exact Or.inr (by simpa [hn] using he.symm)
  · rintro ⟨⟨p, hp⟩, rfl⟩
    change Leanify.Prelude.isInt (p : ℝ) ∧ _
    refine ⟨⟨p, by simp⟩, ?_, ?_⟩
    · change 2 ≤ (p : ℝ)
      exact_mod_cast hp.two_le
    · rintro _ _ ⟨⟨⟨m, rfl⟩, ⟨n, rfl⟩⟩, h⟩
      change (m : ℝ) * n = p at h
      have he : m * n = p := by exact_mod_cast h
      rcases (Nat.prime_def.mp hp).2 m ⟨n, he.symm⟩ with hm | hm
      · left
        exact_mod_cast hm
      · subst m
        right
        have hn : n = 1 := Nat.eq_of_mul_eq_mul_left hp.pos (by simpa using he)
        exact_mod_cast hn

-- An admissible index can carry the proof used by a dependent family.
-- Check the actual binder shapes of a restricted product and transition maps.
section
example (X : Type) (S : Set X) (F : ∀ i, i ∈ S → Type) :
    (∀ i, (h : i ∈ S) → F i h) ≃ (∀ p : S, F p.1 p.2) :=
  RestrictedFamilyData.sectionEquiv ⟨X, (· ∈ S), F⟩

example (I : Type) [Preorder I] (F : I → Type) :
    (∀ i j : I, i ≤ j → F i → F j) ≃
      (∀ p : {p : I × I // p.1 ≤ p.2}, F p.1.1 → F p.1.2) :=
  let B : RestrictedFamilyData :=
    ⟨I × I, fun p => p.1 ≤ p.2, fun p _ => F p.1 → F p.2⟩
  let curryPair : (∀ i j : I, i ≤ j → F i → F j) ≃ B.atProofs :=
    ⟨fun f p => f p.1 p.2, fun f i j => f (i, j), fun _ => rfl, fun _ => rfl⟩
  curryPair.trans B.sectionEquiv

example (I : Type) (P : I → Prop) (F : ∀ i, P i → Type) :
    (∀ i, (h : P i) → F i h) ≃ (∀ p : Subtype P, F p.1 p.2) :=
  RestrictedFamilyData.sectionEquiv ⟨I, P, F⟩
end

-- The two variable aliases expand to the classes bound by the nouns in GapMonoids3.
example (Q : Type) [Semigroup Q] [CompleteLattice Q] [IsQuantale Q] : Quantale Q := ⟨⟩
example (Q : Type) [AddSemigroup Q] [CompleteLattice Q] [IsAddQuantale Q] : AddQuantale Q := ⟨⟩

-- The forward map is the projection in the definition of the equivalence.
example {R G : Type} [Ring R] [LinearOrderedCommGroupWithZero G]
    (v : Valuation R G) (x : WithVal v) : WithVal.equiv v x = WithVal.ofVal x := rfl

-- The two equivalent predicates in a pointed pair agree at the chosen point.
example {α : Type} (e : Leanify.Types.PredicateTransport α) :
    e.1 e.2.2.1.val = e.2.1 e.2.2.1.val := Iff.eq (e.2.2.2 _)
