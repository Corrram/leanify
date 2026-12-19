import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovery of an arrow in the underlying category.
Regenerate the pin with

    lake exe leanify prepare tests/GapEnrichmentArrowRecovery/article.tex --lean tests/GapEnrichmentArrowRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapEnrichmentArrowRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapEnrichmentArrowRecovery "article.tex" "fnv1a64:4e3f20cf889c079a" with GapEnrichmentArrowRecovery.vocabulary
