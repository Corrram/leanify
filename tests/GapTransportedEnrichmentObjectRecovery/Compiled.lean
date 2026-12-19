import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Recovering an object after transporting enrichment.
Regenerate the pin with

    lake exe leanify prepare tests/GapTransportedEnrichmentObjectRecovery/article.tex --lean tests/GapTransportedEnrichmentObjectRecovery/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapTransportedEnrichmentObjectRecovery.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapTransportedEnrichmentObjectRecovery "article.tex" "fnv1a64:50519599ce524d24" with GapTransportedEnrichmentObjectRecovery.vocabulary
