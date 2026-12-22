import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Prenex implications.
Regenerate the pin with

    lake exe leanify prepare tests/GapPrenexImplications/article.tex --lean tests/GapPrenexImplications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPrenexImplications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPrenexImplications "article.tex" "fnv1a64:9fdf7c0f989f2d7e" with GapPrenexImplications.vocabulary
