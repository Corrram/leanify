import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The Beck equalizer lift of its own fork.
Regenerate the pin with

    lake exe leanify prepare tests/GapBeckEqualizerIdentityLifts/article.tex --lean tests/GapBeckEqualizerIdentityLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapBeckEqualizerIdentityLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapBeckEqualizerIdentityLifts "article.tex" "fnv1a64:06886dad8c6bd59b" with GapBeckEqualizerIdentityLifts.vocabulary
