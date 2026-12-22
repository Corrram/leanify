import ConcreteCategories.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements ConcreteCategories "article.tex"

namespace ConcreteCategories.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : Cᵒᵖ ⥤ JFSetCatOf),
    F.Full ∧ F.Faithful → F.ReflectsIsomorphisms) := rfl
example : claim1 = (∀ (G : GrpCat.{0} ⥤ JFSetCatOf) (C : Type) [Leanify.Types.SmallCategory C] (F : C ⥤ GrpCat.{0}),
    F.Faithful ∧ G.Faithful → (F ⋙ G).Faithful) := rfl
example : claim2 = (∀ (F : GrpCat.{0} ⥤ JFSetCatOf) (X Y : GrpCat.{0}) (f : X ⟶ Y),
    IsIso f → IsIso (F.map f)) := rfl
example : claim3 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (X : C) (F G : C ⥤ GrpCat.{0}) (a : F ⟶ G),
    IsIso a → IsIso (a.app X)) := rfl

end ConcreteCategories.Stated
