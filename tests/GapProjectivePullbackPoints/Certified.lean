import GapProjectivePullbackPoints.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapProjectivePullbackPoints.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapProjectivePullbackPoints "article.tex" using GapProjectivePullbackPoints.Proofs
