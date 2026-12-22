import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Specifying a cochain map by its components.
Regenerate the pin with

    lake exe leanify prepare tests/GapCochainMapConstruction/article.tex --lean tests/GapCochainMapConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCochainMapConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCochainMapConstruction "article.tex" "fnv1a64:0202562260670c5a" with GapCochainMapConstruction.vocabulary
