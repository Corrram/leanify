import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sections and factorizations of set-valued functors.
Regenerate the pin with

    lake exe leanify prepare tests/GapEventuallyRestrictedSections/article.tex --lean tests/GapEventuallyRestrictedSections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEventuallyRestrictedSections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEventuallyRestrictedSections "article.tex" "fnv1a64:a849807f6788af97" with GapEventuallyRestrictedSections.vocabulary
