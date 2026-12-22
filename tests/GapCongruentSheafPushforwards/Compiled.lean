import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections over equal ring maps.
Regenerate the pin with

    lake exe leanify prepare tests/GapCongruentSheafPushforwards/article.tex --lean tests/GapCongruentSheafPushforwards/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCongruentSheafPushforwards.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCongruentSheafPushforwards "article.tex" "fnv1a64:f7ae86e25bd62404" with GapCongruentSheafPushforwards.vocabulary
