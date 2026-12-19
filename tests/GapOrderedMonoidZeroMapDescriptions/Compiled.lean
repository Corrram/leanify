import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Ordered monoid maps preserving zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapOrderedMonoidZeroMapDescriptions/article.tex --lean tests/GapOrderedMonoidZeroMapDescriptions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapOrderedMonoidZeroMapDescriptions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapOrderedMonoidZeroMapDescriptions "article.tex" "fnv1a64:47fed80a579f6748" with GapOrderedMonoidZeroMapDescriptions.vocabulary
