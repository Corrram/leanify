import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, the tail, batch JC3): Boolean subalgebras, Dedekind cuts, formal concepts of a relation.
Regenerate the pin with

    lake exe leanify prepare tests/GapCutsJC1/article.tex --lean tests/GapCutsJC1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCutsJC1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCutsJC1 "article.tex" "fnv1a64:9cf3e318976113c3" with GapCutsJC1.vocabulary
