import GapCardinalDirectedUnderlyingValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCardinalDirectedUnderlyingValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCardinalDirectedUnderlyingValues "article.tex" using GapCardinalDirectedUnderlyingValues.Proofs
