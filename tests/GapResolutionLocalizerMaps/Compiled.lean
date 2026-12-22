import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The reverse morphism of localizers.
Regenerate the pin with

    lake exe leanify prepare tests/GapResolutionLocalizerMaps/article.tex --lean tests/GapResolutionLocalizerMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapResolutionLocalizerMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapResolutionLocalizerMaps "article.tex" "fnv1a64:93ac9175ca45dc81" with GapResolutionLocalizerMaps.vocabulary
