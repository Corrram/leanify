import GapSubobjectRepresentativeMaps.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapSubobjectRepresentativeMaps.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapSubobjectRepresentativeMaps "article.tex" using GapSubobjectRepresentativeMaps.Proofs
