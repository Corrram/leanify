import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Lengths and upper bounds of chains.
Regenerate the pin with

    lake exe leanify prepare tests/GapChainSupremaAndFactors/article.tex --lean tests/GapChainSupremaAndFactors/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChainSupremaAndFactors.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChainSupremaAndFactors "article.tex" "fnv1a64:db3eb8fbf14e4cea" with GapChainSupremaAndFactors.vocabulary
