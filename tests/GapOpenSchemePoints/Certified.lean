import GapOpenSchemePoints.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapOpenSchemePoints.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapOpenSchemePoints "article.tex" using GapOpenSchemePoints.Proofs
