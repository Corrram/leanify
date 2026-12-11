import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): Finitely supported maps and finitely supported sections of families (batch MN, 2026-12-10): a finitely supported map, the single map at a point, its finite support, update, erasure, filtering, the set where two maps differ, the sum and the product of its values, its pushforward along a map, linear combinations; a finitely supported map into a family of additive commutative monoids (an element of the direct sum), the single section, the inclusion into the direct sum, and the portion of a set of a family over a set of indices.
Regenerate the pin with

    lake exe leanify prepare tests/GapFinsuppMN1/article.tex --lean tests/GapFinsuppMN1/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapFinsuppMN1.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapFinsuppMN1 "article.tex" "fnv1a64:b9d0e976a7463d08" with GapFinsuppMN1.vocabulary
