import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about the categories of modules and algebras, changes of variables and projective spectra (agent JF, checkpoint 3): Change of rings (1).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF35/article.tex --lean tests/GapSortJF35/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF35.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF35 "article.tex" "fnv1a64:29a188ef36fe5136" with GapSortJF35.vocabulary
