import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Families of coproducts.
Regenerate the pin with

    lake exe leanify prepare tests/GapDependentCoproductFactors/article.tex --lean tests/GapDependentCoproductFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDependentCoproductFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDependentCoproductFactors "article.tex" "fnv1a64:7f326fb4b29fddba" with GapDependentCoproductFactors.vocabulary
