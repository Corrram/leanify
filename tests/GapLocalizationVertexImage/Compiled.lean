import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The image of a vertex in the path quotient defining a localization.
Regenerate the pin with

    lake exe leanify prepare tests/GapLocalizationVertexImage/article.tex --lean tests/GapLocalizationVertexImage/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLocalizationVertexImage.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLocalizationVertexImage "article.tex" "fnv1a64:8ff51a7d1f147208" with GapLocalizationVertexImage.vocabulary
