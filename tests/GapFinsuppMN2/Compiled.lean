import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Sums and products over the nonzero values of a finitely supported map into a family, maps finitely supported in a set, and the components of an element in a decomposition into a direct sum (batch MN, 2026-12-10).
Regenerate the pin with

    lake exe leanify prepare tests/GapFinsuppMN2/article.tex --lean tests/GapFinsuppMN2/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinsuppMN2.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinsuppMN2 "article.tex" "fnv1a64:23d271e947f2ef8f" with GapFinsuppMN2.vocabulary
