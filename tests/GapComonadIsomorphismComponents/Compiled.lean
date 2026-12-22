import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The underlying component of a comonad isomorphism.
Regenerate the pin with

    lake exe leanify prepare tests/GapComonadIsomorphismComponents/article.tex --lean tests/GapComonadIsomorphismComponents/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapComonadIsomorphismComponents.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapComonadIsomorphismComponents "article.tex" "fnv1a64:1bacd0fbac150ddb" with GapComonadIsomorphismComponents.vocabulary
