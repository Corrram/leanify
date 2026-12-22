import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (stage curated of full Mathlib support, batch QC): formal languages, automata, context-free grammars, regular expressions.
Regenerate the pin with

    lake exe leanify prepare tests/GapSortQC18/article.tex --lean tests/GapSortQC18/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapSortQC18.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapSortQC18 "article.tex" "fnv1a64:0dfcd82f09617cdc" with GapSortQC18.vocabulary
