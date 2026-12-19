import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Cocycles on the mapping cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappingCoconeCocycles/article.tex --lean tests/GapMappingCoconeCocycles/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappingCoconeCocycles.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappingCoconeCocycles "article.tex" "fnv1a64:8351df105f9da3fc" with GapMappingCoconeCocycles.vocabulary
