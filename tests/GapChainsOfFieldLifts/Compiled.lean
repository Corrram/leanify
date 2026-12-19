import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Unions of chains of partial field embeddings.
Regenerate the pin with

    lake exe leanify prepare tests/GapChainsOfFieldLifts/article.tex --lean tests/GapChainsOfFieldLifts/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapChainsOfFieldLifts.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapChainsOfFieldLifts "article.tex" "fnv1a64:3b48b4bf8756b18f" with GapChainsOfFieldLifts.vocabulary
