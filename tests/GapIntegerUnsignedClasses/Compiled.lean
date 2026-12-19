import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associated integers and their representatives.
Regenerate the pin with

    lake exe leanify prepare tests/GapIntegerUnsignedClasses/article.tex --lean tests/GapIntegerUnsignedClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapIntegerUnsignedClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapIntegerUnsignedClasses "article.tex" "fnv1a64:80df4000807047c3" with GapIntegerUnsignedClasses.vocabulary
