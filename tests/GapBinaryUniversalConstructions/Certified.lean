import GapBinaryUniversalConstructions.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBinaryUniversalConstructions.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBinaryUniversalConstructions "article.tex" using GapBinaryUniversalConstructions.Proofs
