import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Shortening walks and detecting chords.
Regenerate the pin with

    lake exe leanify prepare tests/GapWalkShortening/article.tex --lean tests/GapWalkShortening/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapWalkShortening.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapWalkShortening "article.tex" "fnv1a64:f7c42805a8f625aa" with GapWalkShortening.vocabulary
