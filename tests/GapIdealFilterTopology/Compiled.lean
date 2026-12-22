import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ideal filters and neighborhoods.
Regenerate the pin with

    lake exe leanify prepare tests/GapIdealFilterTopology/article.tex --lean tests/GapIdealFilterTopology/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIdealFilterTopology.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIdealFilterTopology "article.tex" "fnv1a64:54a9aac4f81ee2c0" with GapIdealFilterTopology.vocabulary
