import GapTripleLeftFractionMiddle.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTripleLeftFractionMiddle.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTripleLeftFractionMiddle "article.tex" using GapTripleLeftFractionMiddle.Proofs
