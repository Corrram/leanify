import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Congruence classes, words and quandles.
Regenerate the pin with

    lake exe leanify prepare tests/GapBlockClasses/article.tex --lean tests/GapBlockClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBlockClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBlockClasses "article.tex" "fnv1a64:3bbbb62844ff5442" with GapBlockClasses.vocabulary
