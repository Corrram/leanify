import GapAlgebraMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAlgebraMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAlgebraMaps "article.tex" using GapAlgebraMaps.Proofs
