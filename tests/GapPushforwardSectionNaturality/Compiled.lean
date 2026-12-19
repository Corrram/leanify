import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Natural transformations and pushforward of sections.
Regenerate the pin with

    lake exe leanify prepare tests/GapPushforwardSectionNaturality/article.tex --lean tests/GapPushforwardSectionNaturality/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPushforwardSectionNaturality.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPushforwardSectionNaturality "article.tex" "fnv1a64:459a713bfe17b2b6" with GapPushforwardSectionNaturality.vocabulary
