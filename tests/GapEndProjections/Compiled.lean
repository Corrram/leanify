import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Determining maps at ends and coends.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndProjections/article.tex --lean tests/GapEndProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndProjections "article.tex" "fnv1a64:ae62add15fab0480" with GapEndProjections.vocabulary
