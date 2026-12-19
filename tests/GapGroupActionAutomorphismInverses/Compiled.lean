import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse automorphism of a group action.
Regenerate the pin with

    lake exe leanify prepare tests/GapGroupActionAutomorphismInverses/article.tex --lean tests/GapGroupActionAutomorphismInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGroupActionAutomorphismInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGroupActionAutomorphismInverses "article.tex" "fnv1a64:86ba0c3cc25ed919" with GapGroupActionAutomorphismInverses.vocabulary
