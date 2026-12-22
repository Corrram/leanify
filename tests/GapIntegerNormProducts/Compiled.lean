import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Norms on rings of integers.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegerNormProducts/article.tex --lean tests/GapIntegerNormProducts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegerNormProducts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegerNormProducts "article.tex" "fnv1a64:8cd2d894501b8070" with GapIntegerNormProducts.vocabulary
