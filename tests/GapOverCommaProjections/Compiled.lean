import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering the over arrow of a comma object.
Regenerate the pin with

    lake exe leanify prepare tests/GapOverCommaProjections/article.tex --lean tests/GapOverCommaProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOverCommaProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOverCommaProjections "article.tex" "fnv1a64:7697d56af8c1685c" with GapOverCommaProjections.vocabulary
