import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The two legs of a composite span.
Regenerate the pin with

    lake exe leanify prepare tests/GapCompositeSpanLegs/article.tex --lean tests/GapCompositeSpanLegs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCompositeSpanLegs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCompositeSpanLegs "article.tex" "fnv1a64:9beae215ce7c0732" with GapCompositeSpanLegs.vocabulary
