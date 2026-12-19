import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): First isomorphism for modules.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleCongruenceQuotients/article.tex --lean tests/GapModuleCongruenceQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleCongruenceQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleCongruenceQuotients "article.tex" "fnv1a64:9b76064f155a0fa8" with GapModuleCongruenceQuotients.vocabulary
