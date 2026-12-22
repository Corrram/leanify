import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Images of a standard étale generator.
Regenerate the pin with

    lake exe leanify prepare tests/GapEtaleGeneratorImages/article.tex --lean tests/GapEtaleGeneratorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEtaleGeneratorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEtaleGeneratorImages "article.tex" "fnv1a64:68aae3b618dd18e2" with GapEtaleGeneratorImages.vocabulary
