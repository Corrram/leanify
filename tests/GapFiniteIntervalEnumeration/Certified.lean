import GapFiniteIntervalEnumeration.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapFiniteIntervalEnumeration.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapFiniteIntervalEnumeration "article.tex" using GapFiniteIntervalEnumeration.Proofs
