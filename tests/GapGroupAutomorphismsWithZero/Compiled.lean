import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Extending group automorphisms by zero.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupAutomorphismsWithZero/article.tex --lean tests/GapGroupAutomorphismsWithZero/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupAutomorphismsWithZero.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupAutomorphismsWithZero "article.tex" "fnv1a64:9f36c7764d959d7f" with GapGroupAutomorphismsWithZero.vocabulary
