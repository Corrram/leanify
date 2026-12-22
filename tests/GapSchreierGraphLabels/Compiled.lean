import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Labels around a Schreier graph vertex.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchreierGraphLabels/article.tex --lean tests/GapSchreierGraphLabels/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchreierGraphLabels.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchreierGraphLabels "article.tex" "fnv1a64:6fe05b65087399ba" with GapSchreierGraphLabels.vocabulary
