import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The enveloping group of a rack.
Regenerate the pin with

    lake exe leanify prepare tests/GapRackGeneratorActions/article.tex --lean tests/GapRackGeneratorActions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRackGeneratorActions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRackGeneratorActions "article.tex" "fnv1a64:bde99f647f3d5cc5" with GapRackGeneratorActions.vocabulary
