import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commuting factors of an action of a product.
Regenerate the pin with

    lake exe leanify prepare tests/GapProductActionFactors/article.tex --lean tests/GapProductActionFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapProductActionFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapProductActionFactors "article.tex" "fnv1a64:66983267d92113d2" with GapProductActionFactors.vocabulary
