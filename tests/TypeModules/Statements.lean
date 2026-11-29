import TypeModules.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The definitions and claims of `article.tex` as the translator states them

`#leanify_statements` writes every definition and claim of the article as a Lean statement
(`Leanify.Translate`). Each is compared here with the statement written by hand in Mathlib's
words: the two are the same by definition (`rfl`), so the kernel checks every comparison. A
change of the translator that changes a statement fails this file. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements TypeModules "article.tex"

namespace TypeModules.Stated
open Leanify.Types

/-! ## Scalars and vectors: the vector space is a type with Mathlib's `Module K V`, over the
field that the article bound, and `av` is `a • v` -/

example : claim0 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (a : K) (v w : V),
    a • (v + w) = a • v + a • w) := rfl
example : claim1 = (∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] (r s : R) (m : M),
    (r + s) • m = r • m + s • m) := rfl
-- (a numeral before a vector is a scalar: the `1` of the ring)
example : claim2 = (∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] (m : M), (1 : R) • m = m) := rfl
example : claim3 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (a b : K) (v : V),
    (a * b) • v = a • b • v) := rfl
example : claim4 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (v : V), (0 : K) • v = 0) := rfl
-- (over the real numbers)
example : claim5 = (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (v : V), (2 : ℝ) • v = v + v) := rfl

/-! ## Linear maps between two modules over the same ring: Mathlib's `IsLinearMap` -/

example : claim6 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (W : Type) [AddCommGroup W]
    [Module K W] (T : V → W), IsLinearMap K T → T 0 = 0) := rfl
example : claim7 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (W : Type) [AddCommGroup W]
    [Module K W] (T : V → W), IsLinearMap K T → ∀ (a : K) (v : V), T (a • v) = a • T v) := rfl
example : claim8 = (∀ (R : Type) [Ring R] (M : Type) [AddCommGroup M] [Module R M] (N : Type) [AddCommGroup N]
    [Module R N] (f : M → N), IsLinearMap R f → ∀ m n : M, f (m + n) = f m + f n) := rfl
example : claim9 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (W : Type) [AddCommGroup W]
    [Module K W] (T : V → W), IsLinearMap K T → IsSubspace K {v | T v = 0}) := rfl
example : claim10 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (W : Type) [AddCommGroup W]
    [Module K W] (T : V → W), IsLinearMap K T → (Function.Injective T ↔ ∀ v : V, T v = 0 ↔ v = 0)) := rfl

/-! ## Subspaces, spans and bases: a subspace is a subset that is a `Submodule K V` -/

example : @IsSubspace = fun (V : Type) (K : Type) [Ring K] [AddCommGroup V] [Module K V] (U : Set V) =>
    ∃ p : Submodule K V, (p : Set V) = U := rfl
example : claim11 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (U : Set V),
    IsSubspace K U → ∀ (_ : K), ∀ u ∈ U, ∀ w ∈ U, u + w ∈ U) := rfl
example : claim12 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (U : Set V),
    IsSubspace K U → ∀ (a : K), ∀ u ∈ U, ∀ w ∈ U, a • u ∈ U) := rfl
example : claim13 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (U : Set V),
    IsSubspace K U → ∀ W : Set V, IsSubspace K W → IsSubspace K (U ∩ W)) := rfl
example : claim14 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (S : Set V),
    IsSubspace K (↑(Submodule.span K S) : Set V)) := rfl
example : claim15 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (B : Set V),
    (LinearIndependent K (fun x : B => (x : V)) ∧ Submodule.span K B = ⊤) → LinearIndependent K (fun x : B => (x : V))) := rfl
example : claim16 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (B : Set V),
    IsBasis K B → ∀ v : V, v ∈ Submodule.span K B ↔ True) := rfl
example : claim17 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (S : Set V),
    IsLinearIndep K S → (0 : V) ∉ S) := rfl

/-! ## The dimension: Mathlib's `Module.finrank`, of the span; `finite-dimensional` is the
class `Module.Finite K V` -/

example : claim18 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V] (U : Set V),
    IsSubspace K U → (Module.finrank K (Submodule.span K U) : ℝ) ≤ (Module.finrank K (Submodule.span K (Set.univ : Set V)) : ℝ)) := rfl
example : claim19 = (∀ (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] [Module.Finite K V],
    dimOf K (Set.univ : Set V) = dimOf K (Set.univ : Set V)) := rfl

/-! ## A notion of the article about a vector space over a field, at another vector space
over another field: the field is read from the structure of the space -/

example : @spanning = fun (K : Type) [Field K] (V : Type) [AddCommGroup V] [Module K V] (S : Set V) =>
    ∀ v : V, v ∈ Submodule.span K S ↔ True := rfl
example : claim20 = (∀ (F : Type) [Field F] (W : Type) [AddCommGroup W] [Module F W] (B : Set W),
    IsBasis F B → spanning F B) := rfl

/-! ## Algebras over a commutative ring or a field of the article: a ring with the scalars,
whose scalar multiples are those of the module that the algebra is -/

-- (`$c(ab)$` for `c` in `K`: the scalar multiple of the product)
example : claim21 = (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] (c : K) (a b : A),
    c • (a * b) = c • a * b) := rfl
-- (`a $K$-algebra`)
example : claim22 = (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] (c : K) (a b : A),
    c • (a + b) = c • a + c • b) := rfl
example : claim23 = (∀ (R : Type) [CommRing R] (A : Type) [Ring A] [Algebra R A] (B : Type) [Ring B] [Algebra R B]
    (f : A → B), IsAlgHom (γ := R) f → ∀ a b : A, f (a * b) = f a * f b) := rfl
example : claim24 = (∀ (R : Type) [CommRing R] (A : Type) [Ring A] [Algebra R A] (B : Type) [Ring B] [Algebra R B]
    (f : A → B), IsAlgHom (γ := R) f → ∀ (c : R) (a : A), f (c • a) = c • f a) := rfl
example : claim25 = (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] (B : Set A),
    IsSubalgebra K B → (1 : A) ∈ B) := rfl
-- (`a commutative algebra`)
example : claim26 = (∀ (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A] (a b : A), a * b = b * a) := rfl
-- (`isomorphic` of two algebras: as algebras, the structure that gives their others)
example : claim27 = (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] (B : Type) [Ring B] [Algebra K B],
    AlgIso A B K → AlgIso B A K) := rfl
-- (a subalgebra is a subspace of the module that the algebra is)
example : claim28 = (∀ (K : Type) [Field K] (A : Type) [Ring A] [Algebra K A] (B : Set A),
    IsSubalgebra K B → IsSubspace K B) := rfl

end TypeModules.Stated
