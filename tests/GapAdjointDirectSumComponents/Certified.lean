import GapAdjointDirectSumComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAdjointDirectSumComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAdjointDirectSumComponents "article.tex" using GapAdjointDirectSumComponents.Proofs
