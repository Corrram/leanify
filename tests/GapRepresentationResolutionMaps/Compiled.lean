import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Maps in the standard and bar resolutions.
Regenerate the pin with

    lake exe leanify prepare tests/GapRepresentationResolutionMaps/article.tex --lean tests/GapRepresentationResolutionMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRepresentationResolutionMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRepresentationResolutionMaps "article.tex" "fnv1a64:88e44e802c690f72" with GapRepresentationResolutionMaps.vocabulary
