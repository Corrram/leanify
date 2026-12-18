import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Numerators and common denominators.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionComponents/article.tex --lean tests/GapFractionComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionComponents "article.tex" "fnv1a64:25d105a98d0687d5" with GapFractionComponents.vocabulary
