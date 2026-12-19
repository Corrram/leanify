import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The inverse of the Grothendieck base equivalence unit comparison.
Regenerate the pin with

    lake exe leanify prepare tests/GapGrothendieckBaseUnitComparisonInverses/article.tex --lean tests/GapGrothendieckBaseUnitComparisonInverses/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapGrothendieckBaseUnitComparisonInverses.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapGrothendieckBaseUnitComparisonInverses "article.tex" "fnv1a64:b49238083feb90df" with GapGrothendieckBaseUnitComparisonInverses.vocabulary
