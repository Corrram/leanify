import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The unit for the presentation of monoid objects by lax monoidal functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonSingletonUnitValues/article.tex --lean tests/GapMonSingletonUnitValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonSingletonUnitValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonSingletonUnitValues "article.tex" "fnv1a64:b068dafb1e924c9a" with GapMonSingletonUnitValues.vocabulary
