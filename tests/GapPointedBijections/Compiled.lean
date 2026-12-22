import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Bijections preserving a specified point.
Regenerate the pin with

    lake exe leanify prepare tests/GapPointedBijections/article.tex --lean tests/GapPointedBijections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPointedBijections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPointedBijections "article.tex" "fnv1a64:88c92b01637c56aa" with GapPointedBijections.vocabulary
