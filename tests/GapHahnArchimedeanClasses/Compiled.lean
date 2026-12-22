import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Archimedean classes of ordered Hahn series.
Regenerate the pin with

    lake exe leanify prepare tests/GapHahnArchimedeanClasses/article.tex --lean tests/GapHahnArchimedeanClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapHahnArchimedeanClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapHahnArchimedeanClasses "article.tex" "fnv1a64:0e4805a5c50afdad" with GapHahnArchimedeanClasses.vocabulary
