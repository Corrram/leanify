import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Multiplicative structures on a set.
Regenerate the pin with

    lake exe leanify prepare tests/GapMonoidChoices/article.tex --lean tests/GapMonoidChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMonoidChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMonoidChoices "article.tex" "fnv1a64:5d7fed7cd93eae3a" with GapMonoidChoices.vocabulary
