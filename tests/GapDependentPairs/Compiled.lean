import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changes of presentation for dependent pairs.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentPairs/article.tex --lean tests/GapDependentPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentPairs "article.tex" "fnv1a64:76c497a89dd8add2" with GapDependentPairs.vocabulary
