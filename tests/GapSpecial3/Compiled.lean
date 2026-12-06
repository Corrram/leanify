import Leanify.Meta
import Leanify.Library.Fields

/-! # `article.tex`, compiled

A test of entries of the fields `complex` and `special` added from the ledger of what Mathlib has (`mathlib-gap/ledger.tsv`): the conjugate of the golden ratio, the positive part of the logarithm, the Bernoulli polynomials, the smooth transition function, Hölder conjugates, Liouville numbers with an exponent, Stirling's sequence, Wallis' product, the signum; the complex cotangent, arctangent and principal square root, the completed Riemann zeta function and Jacobi's theta function.
Regenerate the pin with

    lake exe leanify prepare tests/GapSpecial3/article.tex --lean tests/GapSpecial3/Compiled.lean

and then `lake build`. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The vocabulary of the article: the core and the fields `complex` and `special`. (The fields are listed here, not in the article:
`lake exe leanify prepare` changes the pin only.) -/
def GapSpecial3.vocabulary : Leanify.Vocab :=
  Leanify.Fields.select ["complex", "special"]

#leanify_article GapSpecial3 "article.tex" "fnv1a64:78a338475f53a402" with GapSpecial3.vocabulary
