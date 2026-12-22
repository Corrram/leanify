import GapBundledLaxMonoidalValues.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBundledLaxMonoidalValues.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBundledLaxMonoidalValues "article.tex" using GapBundledLaxMonoidalValues.Proofs
