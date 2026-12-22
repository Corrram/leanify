import GapTermwisePropertyMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapTermwisePropertyMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapTermwisePropertyMaps "article.tex" using GapTermwisePropertyMaps.Proofs
