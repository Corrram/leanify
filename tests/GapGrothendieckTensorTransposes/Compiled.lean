import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of a tensor map by transposition.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckTensorTransposes/article.tex --lean tests/GapGrothendieckTensorTransposes/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckTensorTransposes.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckTensorTransposes "article.tex" "fnv1a64:e069715f82f24c39" with GapGrothendieckTensorTransposes.vocabulary
