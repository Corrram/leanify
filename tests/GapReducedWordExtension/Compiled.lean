import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Normalization of a generator appends it to the given normal form.
Regenerate the pin with

    lake exe leanify prepare tests/GapReducedWordExtension/article.tex --lean tests/GapReducedWordExtension/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapReducedWordExtension.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapReducedWordExtension "article.tex" "fnv1a64:6cd10791baf6c8c1" with GapReducedWordExtension.vocabulary
