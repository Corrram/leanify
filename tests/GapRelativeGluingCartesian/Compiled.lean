import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The structure transformation in relative gluing is equifibered.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeGluingCartesian/article.tex --lean tests/GapRelativeGluingCartesian/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeGluingCartesian.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeGluingCartesian "article.tex" "fnv1a64:9507a54e9f1feaed" with GapRelativeGluingCartesian.vocabulary
