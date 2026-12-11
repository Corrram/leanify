import GapCoveredRealfunctions1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredRealfunctions1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredRealfunctions1 "article.tex" using GapCoveredRealfunctions1.Proofs
