import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Comparing the maps induced by graph isomorphisms.
Regenerate the pin with

    lake exe leanify prepare tests/GapGraphConversionMaps/article.tex --lean tests/GapGraphConversionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGraphConversionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGraphConversionMaps "article.tex" "fnv1a64:152fba381b53c63d" with GapGraphConversionMaps.vocabulary
