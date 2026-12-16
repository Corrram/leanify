import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows about the categories of modules and algebras, changes of variables and projective spectra (agent JF, checkpoint 3): Free objects, exterior powers and tensor algebras (1).
Regenerate the pin with

    lake exe leanify prepare tests/GapSortJF37/article.tex --lean tests/GapSortJF37/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortJF37.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortJF37 "article.tex" "fnv1a64:402c62b2ac801bf9" with GapSortJF37.vocabulary
