import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering a sheaf morphism from the corresponding section.
Regenerate the pin with

    lake exe leanify prepare tests/GapSheafHomSectionRoundTrips/article.tex --lean tests/GapSheafHomSectionRoundTrips/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSheafHomSectionRoundTrips.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSheafHomSectionRoundTrips "article.tex" "fnv1a64:9a85d5c498d4e06c" with GapSheafHomSectionRoundTrips.vocabulary
