import GapResolutionMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapResolutionMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapResolutionMaps "article.tex" using GapResolutionMaps.Proofs
