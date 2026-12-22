import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Carriers of first order substructures.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubstructurePresentations/article.tex --lean tests/GapSubstructurePresentations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubstructurePresentations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubstructurePresentations "article.tex" "fnv1a64:87fc6e40dc08069b" with GapSubstructurePresentations.vocabulary
