import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Relabelling a unit distance embedding.
Regenerate the pin with

    lake exe leanify prepare tests/GapUnitDistanceTransport/article.tex --lean tests/GapUnitDistanceTransport/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapUnitDistanceTransport.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapUnitDistanceTransport "article.tex" "fnv1a64:865090d72c781189" with GapUnitDistanceTransport.vocabulary
