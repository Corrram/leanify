import GapAffineSheafComparisonMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapAffineSheafComparisonMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapAffineSheafComparisonMaps "article.tex" using GapAffineSheafComparisonMaps.Proofs
