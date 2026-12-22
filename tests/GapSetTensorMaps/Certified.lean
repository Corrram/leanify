import GapSetTensorMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSetTensorMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSetTensorMaps "article.tex" using GapSetTensorMaps.Proofs
