import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Legs of spans.
Regenerate the pin with

    lake exe leanify prepare tests/GapRestrictedSpans/article.tex --lean tests/GapRestrictedSpans/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRestrictedSpans.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRestrictedSpans "article.tex" "fnv1a64:4aa709de156cd6ec" with GapRestrictedSpans.vocabulary
