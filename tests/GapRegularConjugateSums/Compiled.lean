import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Conjugation on the group algebra.
Regenerate the pin with

    lake exe leanify prepare tests/GapRegularConjugateSums/article.tex --lean tests/GapRegularConjugateSums/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRegularConjugateSums.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRegularConjugateSums "article.tex" "fnv1a64:a5dd47bd829df238" with GapRegularConjugateSums.vocabulary
