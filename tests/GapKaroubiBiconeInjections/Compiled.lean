import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Injections in a bicone over the Karoubi envelope.
Regenerate the pin with

    lake exe leanify prepare tests/GapKaroubiBiconeInjections/article.tex --lean tests/GapKaroubiBiconeInjections/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapKaroubiBiconeInjections.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapKaroubiBiconeInjections "article.tex" "fnv1a64:2bc3a61edc4a9d25" with GapKaroubiBiconeInjections.vocabulary
