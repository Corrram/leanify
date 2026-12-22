import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Generators under a map of presheaves.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubpresheafGeneratorImages/article.tex --lean tests/GapSubpresheafGeneratorImages/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubpresheafGeneratorImages.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubpresheafGeneratorImages "article.tex" "fnv1a64:ea8637f3b5fdbfcc" with GapSubpresheafGeneratorImages.vocabulary
