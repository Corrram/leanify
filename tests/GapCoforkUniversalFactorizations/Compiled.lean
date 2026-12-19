import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Factorization through a coequalizer.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoforkUniversalFactorizations/article.tex --lean tests/GapCoforkUniversalFactorizations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoforkUniversalFactorizations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoforkUniversalFactorizations "article.tex" "fnv1a64:320dc97d273cded6" with GapCoforkUniversalFactorizations.vocabulary
