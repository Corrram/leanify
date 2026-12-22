import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Linear parts and underlying functions.
Regenerate the pin with

    lake exe leanify prepare tests/GapAffineProjections/article.tex --lean tests/GapAffineProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapAffineProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapAffineProjections "article.tex" "fnv1a64:6c75e10b794dc372" with GapAffineProjections.vocabulary
