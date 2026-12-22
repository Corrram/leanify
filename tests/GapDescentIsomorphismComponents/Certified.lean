import GapDescentIsomorphismComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDescentIsomorphismComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDescentIsomorphismComponents "article.tex" using GapDescentIsomorphismComponents.Proofs
