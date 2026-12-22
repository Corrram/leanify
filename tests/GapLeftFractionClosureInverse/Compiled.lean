import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Inversion of a composite of two generators in the left multiplicative closure.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftFractionClosureInverse/article.tex --lean tests/GapLeftFractionClosureInverse/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftFractionClosureInverse.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftFractionClosureInverse "article.tex" "fnv1a64:e41e2c4bb5ad08f9" with GapLeftFractionClosureInverse.vocabulary
