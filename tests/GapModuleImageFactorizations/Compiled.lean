import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images and left exact functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleImageFactorizations/article.tex --lean tests/GapModuleImageFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleImageFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleImageFactorizations "article.tex" "fnv1a64:a0fe585380b38016" with GapModuleImageFactorizations.vocabulary
