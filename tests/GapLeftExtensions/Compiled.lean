import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Uniqueness of left Kan extensions.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensions/article.tex --lean tests/GapLeftExtensions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensions "article.tex" "fnv1a64:f4592c6466ea6a43" with GapLeftExtensions.vocabulary
