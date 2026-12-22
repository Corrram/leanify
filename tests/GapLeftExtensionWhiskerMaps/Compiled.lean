import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Whiskering a left extension.
Regenerate the pin with

    lake exe leanify prepare tests/GapLeftExtensionWhiskerMaps/article.tex --lean tests/GapLeftExtensionWhiskerMaps/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapLeftExtensionWhiskerMaps.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapLeftExtensionWhiskerMaps "article.tex" "fnv1a64:35b78baa2aeb47e4" with GapLeftExtensionWhiskerMaps.vocabulary
