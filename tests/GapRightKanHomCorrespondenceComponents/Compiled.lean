import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The forward hom correspondence of a right Kan extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapRightKanHomCorrespondenceComponents/article.tex --lean tests/GapRightKanHomCorrespondenceComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRightKanHomCorrespondenceComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRightKanHomCorrespondenceComponents "article.tex" "fnv1a64:f2fed4ed416a638a" with GapRightKanHomCorrespondenceComponents.vocabulary
