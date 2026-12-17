import ObjectPhrases.Compiled
import Leanify.Translate
import Leanify.Library.TypesModel

/-! # The claims of `article.tex` as the translator states them

Each is compared with the statement written by hand: the two are the same by definition
(`rfl`), so the kernel checks every comparison. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

#leanify_statements ObjectPhrases "article.tex"

namespace ObjectPhrases.Stated
open Leanify.Types CategoryTheory

example : claim0 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (X Y : C) (f : X ⟶ Y), IsIso f → Mono f) := rfl
example : claim1 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (X : C) (f : X ⟶ X), IsIso f → Epi f) := rfl
example : claim2 = (∀ (C : Type) [Leanify.Types.SmallCategory C] (X : Idempotents.Karoubi C), IsIso (𝟙 X)) := rfl
example : claim3 = (∀ (X Y : LZGrpCatOf) (f : X ⟶ Y), IsIso f → Epi f) := rfl

end ObjectPhrases.Stated
