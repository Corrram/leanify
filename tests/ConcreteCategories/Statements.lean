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

example : claim0 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : C ⥤ GrpCat.{0}),
    F.Full ∧ F.Faithful → F.ReflectsIsomorphisms) := rfl
example : claim1 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : C ⥤ GrpCat.{0}) (G : GrpCat.{0} ⥤ JFSetCatOf),
    F.Faithful ∧ G.Faithful → (F ⋙ G).Faithful) := rfl
example : claim2 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : C ⥤ CompHaus.{0}) (G : CompHaus.{0} ⥤ C),
    Nonempty (F ⊣ G) → Limits.PreservesColimitsOfSize.{0, 0} F) := rfl
example : claim3 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : C ⥤ CompHaus.{0}) (G : CompHaus.{0} ⥤ C),
    Nonempty (F ⊣ G) → Limits.PreservesLimitsOfSize.{0, 0} G) := rfl
example : claim4 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (F : Cᵒᵖ ⥤ JFSetCatOf),
    F.Full ∧ F.Faithful → F.ReflectsIsomorphisms) := rfl
example : claim5 = (∀ (R : Type) [Ring R] (F : ModuleCat.{0} R ⥤ AddCommGrpCat.{0}),
    F.Additive → F.PreservesZeroMorphisms) := rfl
example : claim6 = (∀ (F : Profinite.{0} ⥤ GrpCat.{0}) (X Y : Profinite.{0}) (f : X ⟶ Y),
    IsIso f → IsIso (F.map f)) := rfl
example : claim7 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (X : C) (F G : C ⥤ RingCat.{0}) (a : F ⟶ G),
    IsIso a → IsIso (a.app X)) := rfl
unseal JFSetCatOf in
example : claim8 = (forget GrpCat.{0}).Faithful := rfl
example : claim9 = Nonempty Profinite.toTopCat.{0}.FullyFaithful := rfl
example : claim10 = (forget₂ CommRingCat.{0} RingCat.{0}).Faithful := rfl
example : claim11 = Limits.HasLimits CompHaus.{0} := rfl
example : claim12 = Limits.HasColimits TopCat.{0} := rfl

end ConcreteCategories.Stated
