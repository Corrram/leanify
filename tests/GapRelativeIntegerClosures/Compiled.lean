import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Integral closures over a ring of integers.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelativeIntegerClosures/article.tex --lean tests/GapRelativeIntegerClosures/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelativeIntegerClosures.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelativeIntegerClosures "article.tex" "fnv1a64:1262c2f1f4cbab76" with GapRelativeIntegerClosures.vocabulary
