import NamedCategories.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements NamedCategories "article.tex"

namespace NamedCategories.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : C ⥤ GrpCat.{0}) (G : GrpCat.{0} ⥤ C),
    Nonempty (F ⊣ G) → Limits.PreservesColimitsOfSize.{0, 0} F) := rfl
example : claim1 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : C ⥤ GrpCat.{0}) (G : GrpCat.{0} ⥤ C),
    Nonempty (F ⊣ G) → Limits.PreservesLimitsOfSize.{0, 0} G) := rfl
example : claim2 = Limits.HasLimits CompHaus.{0} := rfl
example : claim3 = Limits.HasColimits TopCat.{0} := rfl
unseal JFSetCatOf in
example : claim4 = (forget GrpCat.{0}).Faithful := rfl
example : claim5 = Nonempty Profinite.toTopCat.{0}.FullyFaithful := rfl
example : claim6 = (∀ (R : Type) [Ring R] (F : ModuleCat.{0} R ⥤ AddCommGrpCat.{0}),
    F.Additive → F.PreservesZeroMorphisms) := rfl

end NamedCategories.Stated
