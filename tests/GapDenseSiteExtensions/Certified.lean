import GapDenseSiteExtensions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDenseSiteExtensions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDenseSiteExtensions "article.tex" using GapDenseSiteExtensions.Proofs
