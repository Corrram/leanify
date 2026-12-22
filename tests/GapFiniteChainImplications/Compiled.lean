import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Implication on a finite chain.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiniteChainImplications/article.tex --lean tests/GapFiniteChainImplications/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiniteChainImplications.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiniteChainImplications "article.tex" "fnv1a64:695c11ee73b952df" with GapFiniteChainImplications.vocabulary
