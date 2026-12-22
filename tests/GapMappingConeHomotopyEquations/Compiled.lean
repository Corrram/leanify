import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Mapping cone identities up to homotopy.
Regenerate the pin with

    lake exe leanify prepare tests/GapMappingConeHomotopyEquations/article.tex --lean tests/GapMappingConeHomotopyEquations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapMappingConeHomotopyEquations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapMappingConeHomotopyEquations "article.tex" "fnv1a64:b6c4d97798346293" with GapMappingConeHomotopyEquations.vocabulary
