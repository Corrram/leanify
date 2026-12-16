import BoundObjects.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements BoundObjects "article.tex"

namespace BoundObjects.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (V : Type) [SmallQuiver V] (W : Type) [SmallQuiver W] [ThinQuiver W] (F : V ⥤q W),
    F.IsCovering → ThinQuiver V) := rfl
-- (a point of `X`: without it the claim is false, for `X` empty and `Y` with two elements)
example : claim1 = (∀ (X Y : Type) (_ : X) (y z : Y), (∀ (f : X → Y) (t : X), f t = y) → y = z) := rfl
example : claim2 = (∀ (C : Type) [Leanify.Types.SmallCategory C] [PreGaloisCategory C]
    (E : Type) [TypeFamilyOf C E] [VDFunctorFamilyOf C E] [JDFiberFunctorOf C E], GaloisCategory C) := rfl
example : claim3 = (∀ (C : Type) [Leanify.Types.SmallCategory C] [Preadditive C]
    [Limits.HasZeroObject C] [PretriangulatedCat C] (T : JETriangleOf C), T ∈ distTriang C → ∀ (X Y Z : C) (f : X ⟶ Y) (g : Y ⟶ Z),
    (⟨X, Y, f⟩ : ArrowsOf C) = ⟨T.obj₁, T.obj₂, T.mor₁⟩ ∧ (⟨Y, Z, g⟩ : ArrowsOf C) = ⟨T.obj₂, T.obj₃, T.mor₂⟩ →
    f ≫ g = 0) := rfl
example : claim4 = (∀ (R : Type) [CommRing R] (x y : R), x * (y + 1) ^ 2 = x * y ^ 2 + 2 * x * y + x) := rfl
example : claim5 = (∀ (R : Type) [CommRing R] (x y : R), (x * (y + 1)) ^ 2 = x ^ 2 * (y + 1) ^ 2) := rfl
example : claim8 = (∀ (G : Type) [Group G] (a b : G), a * (b * a)⁻¹ = b⁻¹) := rfl
example : claim9 = (∀ (G : Type) [Group G] (a b : G), (a * (b * a))⁻¹ = (b * a)⁻¹ * a⁻¹) := rfl
example : claim11 = (∀ (R : Type) [CommRing R] (f : R → R) (x y : R), f x = y →
    f x * (x + y) ^ 2 = y * (x + y) ^ 2) := rfl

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

end BoundObjects.Stated
