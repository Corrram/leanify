import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps from discrete light condensed sets.
Regenerate the pin with

    lake exe leanify prepare tests/GapDiscreteLightAdjunctions/article.tex --lean tests/GapDiscreteLightAdjunctions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDiscreteLightAdjunctions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDiscreteLightAdjunctions "article.tex" "fnv1a64:1166a93b385bbe97" with GapDiscreteLightAdjunctions.vocabulary
