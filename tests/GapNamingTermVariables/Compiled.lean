import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Turning variables into constants.
Regenerate the pin with

    lake exe leanify prepare tests/GapNamingTermVariables/article.tex --lean tests/GapNamingTermVariables/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNamingTermVariables.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNamingTermVariables "article.tex" "fnv1a64:c5d3d446f6dbab8d" with GapNamingTermVariables.vocabulary
