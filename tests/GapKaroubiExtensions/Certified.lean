import GapKaroubiExtensions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapKaroubiExtensions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapKaroubiExtensions "article.tex" using GapKaroubiExtensions.Proofs
