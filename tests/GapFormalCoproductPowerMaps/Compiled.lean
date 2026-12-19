import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Action of the power functor on a formal coproduct morphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapFormalCoproductPowerMaps/article.tex --lean tests/GapFormalCoproductPowerMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFormalCoproductPowerMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFormalCoproductPowerMaps "article.tex" "fnv1a64:458ea8b908e58c1d" with GapFormalCoproductPowerMaps.vocabulary
