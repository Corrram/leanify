import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Stalks under restriction and gluing of schemes.
Regenerate the pin with

    lake exe leanify prepare tests/GapStalkAndGluing/article.tex --lean tests/GapStalkAndGluing/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapStalkAndGluing.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapStalkAndGluing "article.tex" "fnv1a64:d32c2805748b1742" with GapStalkAndGluing.vocabulary
