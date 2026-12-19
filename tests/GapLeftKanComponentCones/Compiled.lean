import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A leg of the left Kan comparison cocone.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftKanComponentCones/article.tex --lean tests/GapLeftKanComponentCones/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftKanComponentCones.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftKanComponentCones "article.tex" "fnv1a64:5f34f60eda887ebb" with GapLeftKanComponentCones.vocabulary
