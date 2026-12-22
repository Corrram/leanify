import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Components of maps on ends and coends.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndMapComponents/article.tex --lean tests/GapEndMapComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndMapComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndMapComponents "article.tex" "fnv1a64:e0bc2c3e4f34207a" with GapEndMapComponents.vocabulary
