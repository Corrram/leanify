import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The norm and the Tate complex.
Regenerate the pin with

    lake exe leanify prepare tests/GapTateConstruction/article.tex --lean tests/GapTateConstruction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTateConstruction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTateConstruction "article.tex" "fnv1a64:5271dd59eb95074d" with GapTateConstruction.vocabulary
