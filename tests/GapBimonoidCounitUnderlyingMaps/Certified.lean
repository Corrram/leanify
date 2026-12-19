import GapBimonoidCounitUnderlyingMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapBimonoidCounitUnderlyingMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapBimonoidCounitUnderlyingMaps "article.tex" using GapBimonoidCounitUnderlyingMaps.Proofs
