import GapGradingBoundPreservation.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGradingBoundPreservation.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGradingBoundPreservation "article.tex" using GapGradingBoundPreservation.Proofs
