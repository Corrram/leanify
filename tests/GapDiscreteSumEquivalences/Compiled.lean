import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Objects in sums of discrete categories.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteSumEquivalences/article.tex --lean tests/GapDiscreteSumEquivalences/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteSumEquivalences.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteSumEquivalences "article.tex" "fnv1a64:8d8664e1479cf41a" with GapDiscreteSumEquivalences.vocabulary
