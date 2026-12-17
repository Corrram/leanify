import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifts of universal cones and cocones.
Regenerate the pin with

    lake exe leanify prepare tests/GapLiftedCones/article.tex --lean tests/GapLiftedCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLiftedCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLiftedCones "article.tex" "fnv1a64:1b9651a87f1330c0" with GapLiftedCones.vocabulary
