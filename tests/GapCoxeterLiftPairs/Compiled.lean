import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lifting Coxeter generators to a monoid.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoxeterLiftPairs/article.tex --lean tests/GapCoxeterLiftPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoxeterLiftPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoxeterLiftPairs "article.tex" "fnv1a64:92ce70fbe2b9b8a2" with GapCoxeterLiftPairs.vocabulary
