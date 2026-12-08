import GapCoveredTypes4.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredTypes4.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredTypes4 "article.tex" using GapCoveredTypes4.Proofs
