import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Changing the tensor base of a subbimodule.
Regenerate the pin with

    lake exe leanify prepare tests/GapSubbimoduleScalars/article.tex --lean tests/GapSubbimoduleScalars/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSubbimoduleScalars.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSubbimoduleScalars "article.tex" "fnv1a64:a1bde2c499b7c6b0" with GapSubbimoduleScalars.vocabulary
