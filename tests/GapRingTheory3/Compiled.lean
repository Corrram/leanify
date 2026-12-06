import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the field `types` added from the ledger of what Mathlib has
(`mathlib-gap/ledger.tsv`): segment D, round 3: valuative relations on a commutative ring and their properties, binomial coefficients in a binomial ring, the discriminant of a quadratic algebra, Lagrange basis divisors, roots of unity, the resolvent, the rank-nullity theorem, integrally closed rings, strongly transcendental, primitive and algebraically independent elements.
Regenerate the pin with

    lake exe leanify prepare tests/GapRingTheory3/article.tex --lean tests/GapRingTheory3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the field `types`. -/
def GapRingTheory3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["types"]

#leanify_article GapRingTheory3 "article.tex" "fnv1a64:12dfcb534d610e84" with GapRingTheory3.vocabulary
