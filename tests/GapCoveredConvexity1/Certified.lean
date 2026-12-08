import GapCoveredConvexity1.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCoveredConvexity1.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCoveredConvexity1 "article.tex" using GapCoveredConvexity1.Proofs
