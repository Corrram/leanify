import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Boolean adjacency and tableau entries.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteArrayEncodings/article.tex --lean tests/GapDiscreteArrayEncodings/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteArrayEncodings.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteArrayEncodings "article.tex" "fnv1a64:3c38760b74e9c5d6" with GapDiscreteArrayEncodings.vocabulary
