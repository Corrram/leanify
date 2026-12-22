import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Suprema of ascending sequences.
Regenerate the pin with

    lake exe leanify prepare tests/GapLatticeChainSuprema/article.tex --lean tests/GapLatticeChainSuprema/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLatticeChainSuprema.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLatticeChainSuprema "article.tex" "fnv1a64:adeacbd150b9ad2b" with GapLatticeChainSuprema.vocabulary
