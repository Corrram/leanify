import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Complementary summands.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductComplements/article.tex --lean tests/GapBiproductComplements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductComplements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductComplements "article.tex" "fnv1a64:42ad453d20f55661" with GapBiproductComplements.vocabulary
