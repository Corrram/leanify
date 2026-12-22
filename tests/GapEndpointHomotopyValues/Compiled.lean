import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering endpoints from cochain homotopies.
Regenerate the pin with

    lake exe leanify prepare tests/GapEndpointHomotopyValues/article.tex --lean tests/GapEndpointHomotopyValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEndpointHomotopyValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEndpointHomotopyValues "article.tex" "fnv1a64:9cca06704ac4c92a" with GapEndpointHomotopyValues.vocabulary
