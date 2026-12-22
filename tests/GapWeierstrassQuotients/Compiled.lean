import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Polynomial and series quotients.
Regenerate the pin with

    lake exe leanify prepare tests/GapWeierstrassQuotients/article.tex --lean tests/GapWeierstrassQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWeierstrassQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWeierstrassQuotients "article.tex" "fnv1a64:779a2bd6ea3b6260" with GapWeierstrassQuotients.vocabulary
