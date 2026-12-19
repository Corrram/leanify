import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Letters in free products of copies.
Regenerate the pin with

    lake exe leanify prepare tests/GapCoproductLetters/article.tex --lean tests/GapCoproductLetters/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCoproductLetters.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCoproductLetters "article.tex" "fnv1a64:338316f05e39beb3" with GapCoproductLetters.vocabulary
