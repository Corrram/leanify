import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Coinduction on topological representations.
Regenerate the pin with

    lake exe leanify prepare tests/GapTopologicalRepresentationCoinduction/article.tex --lean tests/GapTopologicalRepresentationCoinduction/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTopologicalRepresentationCoinduction.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTopologicalRepresentationCoinduction "article.tex" "fnv1a64:7e42e6a81102de9f" with GapTopologicalRepresentationCoinduction.vocabulary
