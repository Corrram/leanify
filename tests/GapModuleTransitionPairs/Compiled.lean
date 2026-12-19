import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relations in a direct sum.
Regenerate the pin with

    lake exe leanify prepare tests/GapModuleTransitionPairs/article.tex --lean tests/GapModuleTransitionPairs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapModuleTransitionPairs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapModuleTransitionPairs "article.tex" "fnv1a64:8f149bacea4b6351" with GapModuleTransitionPairs.vocabulary
