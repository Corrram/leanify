import GapRestrictedSpanComparison.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapRestrictedSpanComparison.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapRestrictedSpanComparison "article.tex" using GapRestrictedSpanComparison.Proofs
