import GapNormalFixedPointStability.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapNormalFixedPointStability.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapNormalFixedPointStability "article.tex" using GapNormalFixedPointStability.Proofs
