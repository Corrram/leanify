import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bundling maps of topological modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapBundledTopologicalMaps/article.tex --lean tests/GapBundledTopologicalMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBundledTopologicalMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBundledTopologicalMaps "article.tex" "fnv1a64:9243d84c76c4ccce" with GapBundledTopologicalMaps.vocabulary
