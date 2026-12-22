import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bases for spaces of bounded degree.
Regenerate the pin with

    lake exe leanify prepare tests/GapDegreeBases/article.tex --lean tests/GapDegreeBases/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDegreeBases.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDegreeBases "article.tex" "fnv1a64:f2605e792ee807ee" with GapDegreeBases.vocabulary
