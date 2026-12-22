import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Functoriality on a chosen colimit in the strict closure of an object class.
Regenerate the pin with

    lake exe leanify prepare tests/GapColimitClosureImage/article.tex --lean tests/GapColimitClosureImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapColimitClosureImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapColimitClosureImage "article.tex" "fnv1a64:51e8122f93a13b9b" with GapColimitClosureImage.vocabulary
