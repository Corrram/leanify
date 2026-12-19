import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The triangle identity for restriction to the localization functor.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationWhiskeringTriangleValues/article.tex --lean tests/GapLocalizationWhiskeringTriangleValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationWhiskeringTriangleValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationWhiskeringTriangleValues "article.tex" "fnv1a64:37cb4c1d1eced07c" with GapLocalizationWhiskeringTriangleValues.vocabulary
