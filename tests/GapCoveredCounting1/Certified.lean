import GapCoveredCounting1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredCounting1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredCounting1 "article.tex" using GapCoveredCounting1.Proofs
