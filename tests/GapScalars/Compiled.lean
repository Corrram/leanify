import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A module over an algebra and over its ring, read with both scalar multiplications; scalar towers and commuting scalars from Mathlib.
Regenerate the pin with

    lake exe leanify prepare tests/GapScalars/article.tex --lean tests/GapScalars/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapScalars.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapScalars "article.tex" "fnv1a64:80e439ad12aeef28" with GapScalars.vocabulary
