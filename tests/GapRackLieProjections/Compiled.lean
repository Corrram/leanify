import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Formal derivations and Lie generators.
Regenerate the pin with

    lake exe leanify prepare tests/GapRackLieProjections/article.tex --lean tests/GapRackLieProjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRackLieProjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRackLieProjections "article.tex" "fnv1a64:7e2c5937a4a75d4e" with GapRackLieProjections.vocabulary
