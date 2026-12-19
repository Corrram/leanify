import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Actions factoring through quotient groups.
Regenerate the pin with

    lake exe leanify prepare tests/GapFactoredGroupActions/article.tex --lean tests/GapFactoredGroupActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFactoredGroupActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFactoredGroupActions "article.tex" "fnv1a64:a5293d46172263f5" with GapFactoredGroupActions.vocabulary
