import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Nonunital structures on a set.
Regenerate the pin with

    lake exe leanify prepare tests/GapNonunitalChoices/article.tex --lean tests/GapNonunitalChoices/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapNonunitalChoices.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapNonunitalChoices "article.tex" "fnv1a64:0f63965cf622a69c" with GapNonunitalChoices.vocabulary
