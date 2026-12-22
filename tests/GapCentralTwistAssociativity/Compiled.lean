import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Associativity of the central factors twisting a shift action.
Regenerate the pin with

    lake exe leanify prepare tests/GapCentralTwistAssociativity/article.tex --lean tests/GapCentralTwistAssociativity/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapCentralTwistAssociativity.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapCentralTwistAssociativity "article.tex" "fnv1a64:aa535e39e2af2ab0" with GapCentralTwistAssociativity.vocabulary
