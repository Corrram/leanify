import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Compatible operations on a direct limit.
Regenerate the pin with

    lake exe leanify prepare tests/GapDirectLimitRepresentatives/article.tex --lean tests/GapDirectLimitRepresentatives/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDirectLimitRepresentatives.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDirectLimitRepresentatives "article.tex" "fnv1a64:1310fed8233723a6" with GapDirectLimitRepresentatives.vocabulary
