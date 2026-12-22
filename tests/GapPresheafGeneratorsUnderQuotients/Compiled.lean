import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of presheaf generators under an epimorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresheafGeneratorsUnderQuotients/article.tex --lean tests/GapPresheafGeneratorsUnderQuotients/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresheafGeneratorsUnderQuotients.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresheafGeneratorsUnderQuotients "article.tex" "fnv1a64:59c1fabed1e663d9" with GapPresheafGeneratorsUnderQuotients.vocabulary
