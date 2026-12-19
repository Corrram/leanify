import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Removing a summand from a biproduct.
Regenerate the pin with

    lake exe leanify prepare tests/GapBiproductIndexComplements/article.tex --lean tests/GapBiproductIndexComplements/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBiproductIndexComplements.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBiproductIndexComplements "article.tex" "fnv1a64:ab0d21d3f818162b" with GapBiproductIndexComplements.vocabulary
