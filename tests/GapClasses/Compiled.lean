import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): structures with a zero, rings without a unit or without associativity, bounded orders, and seminormed structures: classes of Mathlib as nouns of types.
Regenerate the pin with

    lake exe leanify prepare tests/GapClasses/article.tex --lean tests/GapClasses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapClasses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapClasses "article.tex" "fnv1a64:dd7e47d68cab6dd1" with GapClasses.vocabulary
