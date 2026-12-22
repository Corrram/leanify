import GapIntegralFieldMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapIntegralFieldMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapIntegralFieldMaps "article.tex" using GapIntegralFieldMaps.Proofs
