import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Collecting module bases.
Regenerate the pin with

    lake exe leanify prepare tests/GapCollectingModuleBases/article.tex --lean tests/GapCollectingModuleBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCollectingModuleBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCollectingModuleBases "article.tex" "fnv1a64:36eefc82c698839e" with GapCollectingModuleBases.vocabulary
