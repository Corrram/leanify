import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of lower truncations.
Regenerate the pin with

    lake exe leanify prepare tests/GapGETruncationComponents/article.tex --lean tests/GapGETruncationComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGETruncationComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGETruncationComponents "article.tex" "fnv1a64:5fc88162f80fdfa7" with GapGETruncationComponents.vocabulary
