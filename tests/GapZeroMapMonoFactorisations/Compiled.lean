import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): The factorization of a zero map through a zero object.
Regenerate the pin with

    lake exe leanify prepare tests/GapZeroMapMonoFactorisations/article.tex --lean tests/GapZeroMapMonoFactorisations/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapZeroMapMonoFactorisations.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapZeroMapMonoFactorisations "article.tex" "fnv1a64:545eb57dd49a4ca0" with GapZeroMapMonoFactorisations.vocabulary
