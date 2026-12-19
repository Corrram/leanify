import GapDayInternalMappingComponents.Proofs
import Leanify.Certify

/-! # The certified article

The kernel checks `GapDayInternalMappingComponents.certificate`: every verified claim of `article.tex` holds. The
command also writes `article.leanify.json`, `article.leanify.tex` and `article.leanify.md`. -/

#leanify_certify GapDayInternalMappingComponents "article.tex" using GapDayInternalMappingComponents.Proofs
