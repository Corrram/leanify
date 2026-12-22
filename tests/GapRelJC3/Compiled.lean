import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Rows of the ledger (full Mathlib support, round 1, batch JC1): relations as sets of pairs, covers and separated sets up to a relation, dynamical covering numbers and entropies.
Regenerate the pin with

    lake exe leanify prepare tests/GapRelJC3/article.tex --lean tests/GapRelJC3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRelJC3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRelJC3 "article.tex" "fnv1a64:2277293d36b6b71e" with GapRelJC3.vocabulary
