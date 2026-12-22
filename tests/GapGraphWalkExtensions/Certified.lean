import GapGraphWalkExtensions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapGraphWalkExtensions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapGraphWalkExtensions "article.tex" using GapGraphWalkExtensions.Proofs
