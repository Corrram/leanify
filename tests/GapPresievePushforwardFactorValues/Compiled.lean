import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): A factorization in the pushforward of a presieve.
Regenerate the pin with

    lake exe leanify prepare tests/GapPresievePushforwardFactorValues/article.tex --lean tests/GapPresievePushforwardFactorValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapPresievePushforwardFactorValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapPresievePushforwardFactorValues "article.tex" "fnv1a64:dbfdf2c35a35eb0c" with GapPresievePushforwardFactorValues.vocabulary
