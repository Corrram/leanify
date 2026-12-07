import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Primcodable types and primitive recursive and computable maps, maps of two arguments as families of maps, two maps one after the other, truncations, covering indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapComputable/article.tex --lean tests/GapComputable/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComputable.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComputable "article.tex" "fnv1a64:79a67c6b8c0e77df" with GapComputable.vocabulary
