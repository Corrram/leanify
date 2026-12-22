import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling models and structure maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledStructureConversions/article.tex --lean tests/GapBundledStructureConversions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledStructureConversions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledStructureConversions "article.tex" "fnv1a64:7a8b8d3c3a9971d7" with GapBundledStructureConversions.vocabulary
