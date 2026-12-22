import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The isomorphism from a fiber representative lies over the identity.
Regenerate the pin with

    lake exe leanify prepare tests/GapFiberRepresentativeIsomorphismValues/article.tex --lean tests/GapFiberRepresentativeIsomorphismValues/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFiberRepresentativeIsomorphismValues.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFiberRepresentativeIsomorphismValues "article.tex" "fnv1a64:087f96a778dd6c07" with GapFiberRepresentativeIsomorphismValues.vocabulary
