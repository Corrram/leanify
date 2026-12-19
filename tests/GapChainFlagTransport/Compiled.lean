import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Flags and principal lower sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapChainFlagTransport/article.tex --lean tests/GapChainFlagTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChainFlagTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChainFlagTransport "article.tex" "fnv1a64:486822362c8140d3" with GapChainFlagTransport.vocabulary
