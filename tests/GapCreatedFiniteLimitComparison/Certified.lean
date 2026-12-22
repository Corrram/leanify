import GapCreatedFiniteLimitComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapCreatedFiniteLimitComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapCreatedFiniteLimitComparison "article.tex" using GapCreatedFiniteLimitComparison.Proofs
