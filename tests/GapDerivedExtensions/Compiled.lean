import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Derived functors as Kan extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapDerivedExtensions/article.tex --lean tests/GapDerivedExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapDerivedExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapDerivedExtensions "article.tex" "fnv1a64:16d4d1c85b0e9bf0" with GapDerivedExtensions.vocabulary
