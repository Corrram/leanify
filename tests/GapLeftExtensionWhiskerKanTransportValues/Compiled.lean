import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Transport of universality for a whiskered left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionWhiskerKanTransportValues/article.tex --lean tests/GapLeftExtensionWhiskerKanTransportValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionWhiskerKanTransportValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionWhiskerKanTransportValues "article.tex" "fnv1a64:38db87c4cac1d6e6" with GapLeftExtensionWhiskerKanTransportValues.vocabulary
