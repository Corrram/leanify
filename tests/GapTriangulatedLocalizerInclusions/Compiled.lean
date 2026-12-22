import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The triangulated localizer morphism is induced by inclusion.
Regenerate the pin with

    lake exe leanify prepare tests/GapTriangulatedLocalizerInclusions/article.tex --lean tests/GapTriangulatedLocalizerInclusions/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTriangulatedLocalizerInclusions.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTriangulatedLocalizerInclusions "article.tex" "fnv1a64:9af4ab70dbaae813" with GapTriangulatedLocalizerInclusions.vocabulary
