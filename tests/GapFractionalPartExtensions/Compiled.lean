import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending a function from the unit interval.
Regenerate the pin with

    lake exe leanify prepare tests/GapFractionalPartExtensions/article.tex --lean tests/GapFractionalPartExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFractionalPartExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFractionalPartExtensions "article.tex" "fnv1a64:731860514c527c52" with GapFractionalPartExtensions.vocabulary
