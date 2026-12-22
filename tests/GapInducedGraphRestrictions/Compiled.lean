import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Restrictions to induced subgraphs.
Regenerate the pin with

    lake exe leanify prepare tests/GapInducedGraphRestrictions/article.tex --lean tests/GapInducedGraphRestrictions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapInducedGraphRestrictions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapInducedGraphRestrictions "article.tex" "fnv1a64:58d8c2f8c74dcd1b" with GapInducedGraphRestrictions.vocabulary
