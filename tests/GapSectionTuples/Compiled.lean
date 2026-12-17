import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections and their products.
Regenerate the pin with

    lake exe leanify prepare tests/GapSectionTuples/article.tex --lean tests/GapSectionTuples/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSectionTuples.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSectionTuples "article.tex" "fnv1a64:522efc2aa2608abc" with GapSectionTuples.vocabulary
