import JoinCategories.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements JoinCategories "article.tex"

namespace JoinCategories.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (C : Type) [Leanify.Types.SmallCategory C],
    Nonempty (Idempotents.toKaroubi C ⋙ 𝟭 _).FullyFaithful) := rfl
example : claim1 = (∀ (C : Type) [Leanify.Types.SmallCategory C],
    (Idempotents.toKaroubi (Idempotents.Karoubi C) ⋙ 𝟭 _).IsEquivalence) := rfl
example : claim2 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D]
    (F : Idempotents.Karoubi C ⥤ D), F.IsEquivalence → F.Faithful) := rfl
example : claim3 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D], Nonempty (Join.inclLeft C D ⋙ 𝟭 (Join C D)).FullyFaithful) := rfl
example : claim4 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D], Nonempty (Join.inclRight C D ⋙ 𝟭 (Join C D)).FullyFaithful) := rfl
example : claim5 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (D : Type) [Leanify.Types.SmallCategory D],
    (Idempotents.toKaroubi (Join C D) ⋙ 𝟭 _).Faithful) := rfl

end JoinCategories.Stated
