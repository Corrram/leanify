import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A component of the Gabriel Popescu coproduct map.
Regenerate the pin with

    lake exe leanify prepare tests/GapGabrielPopescuCoproductMaps/article.tex --lean tests/GapGabrielPopescuCoproductMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGabrielPopescuCoproductMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGabrielPopescuCoproductMaps "article.tex" "fnv1a64:4296484778157b83" with GapGabrielPopescuCoproductMaps.vocabulary
