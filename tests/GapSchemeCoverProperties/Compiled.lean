import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Covering families and pullback projections.
Regenerate the pin with

    lake exe leanify prepare tests/GapSchemeCoverProperties/article.tex --lean tests/GapSchemeCoverProperties/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSchemeCoverProperties.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSchemeCoverProperties "article.tex" "fnv1a64:cefe6eb73043727d" with GapSchemeCoverProperties.vocabulary
