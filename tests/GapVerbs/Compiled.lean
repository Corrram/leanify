import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Commutes with, divides, maps into: verbs read through modifiers and methods of the vocabulary.
Regenerate the pin with

    lake exe leanify prepare tests/GapVerbs/article.tex --lean tests/GapVerbs/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapVerbs.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapVerbs "article.tex" "fnv1a64:00880150d2963b88" with GapVerbs.vocabulary
