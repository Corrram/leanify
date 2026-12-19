import GapPreradicalUniversalForks.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapPreradicalUniversalForks.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapPreradicalUniversalForks "article.tex" using GapPreradicalUniversalForks.Proofs
