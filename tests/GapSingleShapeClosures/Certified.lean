import GapSingleShapeClosures.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSingleShapeClosures.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSingleShapeClosures "article.tex" using GapSingleShapeClosures.Proofs
