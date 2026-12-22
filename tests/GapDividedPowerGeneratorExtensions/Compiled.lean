import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a map into a divided power ideal.
Regenerate the pin with

    lake exe leanify prepare tests/GapDividedPowerGeneratorExtensions/article.tex --lean tests/GapDividedPowerGeneratorExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDividedPowerGeneratorExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDividedPowerGeneratorExtensions "article.tex" "fnv1a64:4a06e277e4ec9444" with GapDividedPowerGeneratorExtensions.vocabulary
