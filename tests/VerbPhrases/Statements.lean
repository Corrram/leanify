import VerbPhrases.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel
import Leanify.Library.ComplexModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements VerbPhrases "article.tex"

namespace VerbPhrases.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (G : Type) [Group G] (a b : G), ¬Commute a b → ¬Commute b a) := rfl
example : claim2 = (∀ f g : ℂ → ℂ, JBZeroAtImInftyOf f ∧ JBZeroAtImInftyOf g → JBBoundedAtImInftyOf f) := rfl
example : claim4 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (K : Precoverage C), JFIsCoverageOf K →
    ∀ L : Precoverage C, JFIsCoverageOf L → ∀ J : GrothendieckTopology C,
    K.Generates J ∧ ¬L.Generates J → ¬K = L) := rfl

/-! ## The fibre functor stays, which the conclusion does not name -/

example : claim8 = (∀ (C : Type) [Leanify.Types.SmallCategory C] [PreGaloisCategory C]
    (E : Type) [TypeFamilyOf C E] [VDFunctorFamilyOf C E] [JDFiberFunctorOf C E], GaloisCategory C) := rfl
example : claim9 = (∀ (V : Type) [SmallQuiver V] (W : Type) [SmallQuiver W] [ThinQuiver W] (F : V ⥤q W),
    F.IsCovering → ThinQuiver V) := rfl
-- (a point of `X`: without it the claim is false, for `X` empty and `Y` with two elements)
example : claim10 = (∀ (X Y : Type) (_ : X) (y z : Y), (∀ (f : X → Y) (t : X), f t = y) → y = z) := rfl

/-! ## The classes of a type that has an element (`Leanify.Compile.classesWithElement`)

A variable of such a type is left out of a claim that does not use it. -/

section
variable (X : Type)
example [Infinite X] : Nonempty X := inferInstance
example [Nontrivial X] : Nonempty X := inferInstance
example [TopologicalSpace X] [ConnectedSpace X] : Nonempty X := inferInstance
example [LE X] [OrderBot X] : Nonempty X := ⟨⊥⟩
example [LE X] [OrderTop X] : Nonempty X := ⟨⊤⟩
example [CompleteLattice X] : Nonempty X := ⟨⊥⟩
example [Category.{0} X] [MonoidalCategory X] : Nonempty X := ⟨MonoidalCategoryStruct.tensorUnit X⟩
example [Category.{0} X] [Limits.HasZeroObject X] : Nonempty X := ⟨(Limits.HasZeroObject.zero (C := X)).choose⟩
example [Category.{0} X] [Limits.HasInitial X] : Nonempty X := ⟨⊥_ X⟩
example [Category.{0} X] [Limits.HasTerminal X] : Nonempty X := ⟨⊤_ X⟩
example [Category.{0} X] [IsFiltered X] : Nonempty X := IsFiltered.nonempty
example [Category.{0} X] [IsCofiltered X] : Nonempty X := IsCofiltered.nonempty
end

/-! ## Equations of morphisms with different ends -/

example : claim11 = (∀ (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C]
    [Limits.HasZeroObject C] [PretriangulatedCat C] (T : JETriangleOf C), T ∈ distTriang C → ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
    (⟨X, Y, f⟩ : ArrowsOf C) = ⟨T.obj₁, T.obj₂, T.mor₁⟩ ∧ (⟨Y, Z, g⟩ : ArrowsOf C) = ⟨T.obj₂, T.obj₃, T.mor₂⟩ →
    f ≫ g = 0) := rfl

/-! ## Exponents after a bracket -/

example : claim12 = (∀ (R : Type) [CommRing R] (x y : R), x * (y + 1) ^ 2 = x * y ^ 2 + 2 * x * y + x) := rfl
example : claim13 = (∀ (R : Type) [CommRing R] (x y : R), (x * (y + 1)) ^ 2 = x ^ 2 * (y + 1) ^ 2) := rfl
example : claim16 = (∀ (G : Type) [Group G] (a b : G), a * (b * a)⁻¹ = b⁻¹) := rfl
example : claim17 = (∀ (G : Type) [Group G] (a b : G), (a * (b * a))⁻¹ = (b * a)⁻¹ * a⁻¹) := rfl
example : claim19 = (∀ (R : Type) [CommRing R] (f : R → R) (x y : R), f x = y →
    f x * (x + y) ^ 2 = y * (x + y) ^ 2) := rfl

end VerbPhrases.Stated
