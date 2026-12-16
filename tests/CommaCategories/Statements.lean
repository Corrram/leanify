import CommaCategories.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements CommaCategories "article.tex"

namespace CommaCategories.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D], Nonempty (Join.inclLeft C D ⋙ 𝟭 (Join C D)).FullyFaithful) := rfl
example : claim1 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D], Nonempty (Join.inclRight C D ⋙ 𝟭 (Join C D)).FullyFaithful) := rfl
example : claim2 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D] (F : C ⥤ D) (X : D),
    (𝟭 _ ⋙ StructuredArrow.proj X F).Faithful ∧ (𝟭 _ ⋙ StructuredArrow.proj X F).ReflectsIsomorphisms) := rfl
example : claim3 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D] (F : C ⥤ D) (X : D),
    (𝟭 _ ⋙ CostructuredArrow.proj F X).Faithful ∧ (𝟭 _ ⋙ CostructuredArrow.proj F X).ReflectsIsomorphisms) := rfl
example : claim4 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D] (F : C ⥤ D) (X : D), F.Final → IsConnected (StructuredArrow X F)) := rfl
example : claim5 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D] (F G : C ⥤ D) (X Y : Comma F G) (f : X ⟶ Y) (P : Comma F G ⥤ C),
    IsIso f → IsIso (P.map f)) := rfl
example : claim6 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D] (F G : C ⥤ D) (X Y : Comma F G), X = Y → X.left = Y.left) := rfl
example : claim7 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D] (F G : C ⥤ D) (X Y : Comma F G), X = Y → X.right = Y.right) := rfl
example : claim8 = (∀ (C : Type) [Leanify.Types.SmallCategory C] [Limits.HasFiniteLimits C] (D : Type)
    [Leanify.Types.SmallCategory D] [Limits.HasFiniteLimits D] (F G : C ⥤ D),
    Limits.PreservesFiniteLimits G → Limits.HasFiniteLimits (Comma F G)) := rfl
example : claim9 = (∀ (C : Type) [Leanify.Types.SmallCategory C],
    Nonempty (Idempotents.toKaroubi C ⋙ 𝟭 _).FullyFaithful) := rfl
example : claim10 = (∀ (C : Type) [Leanify.Types.SmallCategory C],
    (Idempotents.toKaroubi (Idempotents.Karoubi C) ⋙ 𝟭 _).IsEquivalence) := rfl

end CommaCategories.Stated
