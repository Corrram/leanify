import GapInvariantRepresentationMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapInvariantRepresentationMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapInvariantRepresentationMaps "article.tex" using GapInvariantRepresentationMaps.Proofs
